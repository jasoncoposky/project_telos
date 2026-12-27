#include "telos/codec.hpp"
#include "telos/ir.hpp"

#include <nlohmann/json.hpp>

#include <algorithm>
#include <cerrno>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <optional>
#include <poll.h>
#include <signal.h>
#include <string>
#include <string_view>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#include <vector>

#ifndef TELOS_CLI_PATH
#error "TELOS_CLI_PATH must be defined by CMake"
#endif

namespace {

int g_passed = 0;
int g_failed = 0;

void check(bool cond, std::string_view expr, const char* file, int line) {
    if (cond) {
        ++g_passed;
    } else {
        ++g_failed;
        std::cerr << "[FAIL] " << file << ":" << line << ": " << expr << "\n";
    }
}

#define CHECK(expr) check(static_cast<bool>(expr), #expr, __FILE__, __LINE__)

struct TempDirGuard {
    std::filesystem::path dir;

    explicit TempDirGuard(std::string prefix) {
        dir = std::filesystem::path("/tmp") /
              (prefix + "_" + std::to_string(static_cast<long>(getpid())));
        std::error_code ec;
        std::filesystem::remove_all(dir, ec);
        std::filesystem::create_directories(dir, ec);
    }

    ~TempDirGuard() {
        std::error_code ec;
        std::filesystem::remove_all(dir, ec);
    }

    TempDirGuard(const TempDirGuard&) = delete;
    TempDirGuard& operator=(const TempDirGuard&) = delete;
};

bool write_text_file(const std::filesystem::path& path, std::string_view text) {
    std::ofstream ofs(path, std::ios::binary | std::ios::trunc);
    if (!ofs) {
        return false;
    }
    ofs.write(text.data(), static_cast<std::streamsize>(text.size()));
    return static_cast<bool>(ofs);
}

std::string read_text_file(const std::filesystem::path& path) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) {
        return {};
    }
    return std::string(std::istreambuf_iterator<char>(ifs), std::istreambuf_iterator<char>());
}

bool write_all_fd(int fd, std::string_view data) {
    size_t offset = 0;
    while (offset < data.size()) {
        const ssize_t n = write(fd, data.data() + offset, data.size() - offset);
        if (n > 0) {
            offset += static_cast<size_t>(n);
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else {
            return false;
        }
    }
    return true;
}

struct ProcResult {
    bool spawned = false;
    int exit_code = -1;
    std::string stdout_data;
    std::string stderr_data;
};

ProcResult run_exec(const std::vector<std::string>& args,
                    std::string_view stdin_payload = {},
                    bool clear_hmac_env = true,
                    const std::vector<std::pair<std::string, std::string>>& extra_env = {}) {
    ProcResult res;
    if (args.empty()) {
        return res;
    }

    int in_pipe[2] = {-1, -1};
    int out_pipe[2] = {-1, -1};
    int err_pipe[2] = {-1, -1};

    if (pipe(in_pipe) != 0) {
        return res;
    }
    if (pipe(out_pipe) != 0) {
        close(in_pipe[0]);
        close(in_pipe[1]);
        return res;
    }
    if (pipe(err_pipe) != 0) {
        close(in_pipe[0]);
        close(in_pipe[1]);
        close(out_pipe[0]);
        close(out_pipe[1]);
        return res;
    }

    const pid_t pid = fork();
    if (pid < 0) {
        close(in_pipe[0]);
        close(in_pipe[1]);
        close(out_pipe[0]);
        close(out_pipe[1]);
        close(err_pipe[0]);
        close(err_pipe[1]);
        return res;
    }

    if (pid == 0) {
        close(in_pipe[1]);
        close(out_pipe[0]);
        close(err_pipe[0]);

        dup2(in_pipe[0], STDIN_FILENO);
        dup2(out_pipe[1], STDOUT_FILENO);
        dup2(err_pipe[1], STDERR_FILENO);

        close(in_pipe[0]);
        close(out_pipe[1]);
        close(err_pipe[1]);

        if (clear_hmac_env) {
            unsetenv("TELOS_HMAC_KEY");
            unsetenv("TELOS_HMAC_KEY_ID");
        }
        for (const auto& kv : extra_env) {
            setenv(kv.first.c_str(), kv.second.c_str(), 1);
        }

        std::vector<char*> argv;
        argv.reserve(args.size() + 1);
        for (const auto& a : args) {
            argv.push_back(const_cast<char*>(a.c_str()));
        }
        argv.push_back(nullptr);

        execv(argv[0], argv.data());
        _exit(127);
    }

    res.spawned = true;
    close(in_pipe[0]);
    close(out_pipe[1]);
    close(err_pipe[1]);

    if (!stdin_payload.empty()) {
        (void)write_all_fd(in_pipe[1], stdin_payload);
    }
    close(in_pipe[1]);

    // Safe concurrent draining of stdout and stderr via poll()
    bool out_open = true;
    bool err_open = true;
    char buf[4096];

    while (out_open || err_open) {
        struct pollfd fds[2];
        nfds_t nfds = 0;
        int out_idx = -1;
        int err_idx = -1;

        if (out_open) {
            out_idx = static_cast<int>(nfds);
            fds[nfds].fd = out_pipe[0];
            fds[nfds].events = POLLIN;
            fds[nfds].revents = 0;
            ++nfds;
        }
        if (err_open) {
            err_idx = static_cast<int>(nfds);
            fds[nfds].fd = err_pipe[0];
            fds[nfds].events = POLLIN;
            fds[nfds].revents = 0;
            ++nfds;
        }

        const int pr = poll(fds, nfds, 30000);
        if (pr < 0) {
            if (errno == EINTR) {
                continue;
            }
            break;
        }
        if (pr == 0) {
            break;
        }

        if (out_idx >= 0 && (fds[out_idx].revents & (POLLIN | POLLHUP | POLLERR))) {
            const ssize_t n = read(out_pipe[0], buf, sizeof(buf));
            if (n > 0) {
                res.stdout_data.append(buf, static_cast<size_t>(n));
            } else if (n == 0 || (n < 0 && errno != EINTR)) {
                out_open = false;
            }
        }
        if (err_idx >= 0 && (fds[err_idx].revents & (POLLIN | POLLHUP | POLLERR))) {
            const ssize_t n = read(err_pipe[0], buf, sizeof(buf));
            if (n > 0) {
                res.stderr_data.append(buf, static_cast<size_t>(n));
            } else if (n == 0 || (n < 0 && errno != EINTR)) {
                err_open = false;
            }
        }
    }

    close(out_pipe[0]);
    close(err_pipe[0]);

    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            break;
        }
    }
    if (WIFEXITED(status)) {
        res.exit_code = WEXITSTATUS(status);
    } else if (WIFSIGNALED(status)) {
        res.exit_code = 128 + WTERMSIG(status);
    }
    return res;
}

ProcResult run_telos(const std::vector<std::string>& subargs,
                     std::string_view stdin_payload = {},
                     bool clear_hmac_env = true,
                     const std::vector<std::pair<std::string, std::string>>& extra_env = {}) {
    std::vector<std::string> args;
    args.reserve(subargs.size() + 1);
    args.emplace_back(TELOS_CLI_PATH);
    for (const auto& a : subargs) {
        args.push_back(a);
    }
    return run_exec(args, stdin_payload, clear_hmac_env, extra_env);
}

class McpSession {
public:
    ~McpSession() { close_session(); }

    bool start(const std::vector<std::string>& extra_args, bool use_mcp_subcommand = false) {
        int in_pipe[2] = {-1, -1};
        int out_pipe[2] = {-1, -1};
        int err_pipe[2] = {-1, -1};
        if (pipe(in_pipe) != 0) {
            return false;
        }
        if (pipe(out_pipe) != 0) {
            close(in_pipe[0]);
            close(in_pipe[1]);
            return false;
        }
        if (pipe(err_pipe) != 0) {
            close(in_pipe[0]);
            close(in_pipe[1]);
            close(out_pipe[0]);
            close(out_pipe[1]);
            return false;
        }

        pid_ = fork();
        if (pid_ < 0) {
            close(in_pipe[0]);
            close(in_pipe[1]);
            close(out_pipe[0]);
            close(out_pipe[1]);
            close(err_pipe[0]);
            close(err_pipe[1]);
            return false;
        }

        if (pid_ == 0) {
            close(in_pipe[1]);
            close(out_pipe[0]);
            close(err_pipe[0]);

            dup2(in_pipe[0], STDIN_FILENO);
            dup2(out_pipe[1], STDOUT_FILENO);
            dup2(err_pipe[1], STDERR_FILENO);

            close(in_pipe[0]);
            close(out_pipe[1]);
            close(err_pipe[1]);

            unsetenv("TELOS_HMAC_KEY");
            unsetenv("TELOS_HMAC_KEY_ID");

            std::vector<std::string> args;
            args.emplace_back(TELOS_CLI_PATH);
            if (use_mcp_subcommand) {
                args.emplace_back("mcp");
            }
            args.emplace_back("--stdio");
            for (const auto& a : extra_args) {
                args.push_back(a);
            }
            std::vector<char*> argv;
            argv.reserve(args.size() + 1);
            for (const auto& a : args) {
                argv.push_back(const_cast<char*>(a.c_str()));
            }
            argv.push_back(nullptr);
            execv(argv[0], argv.data());
            _exit(127);
        }

        close(in_pipe[0]);
        close(out_pipe[1]);
        close(err_pipe[1]);
        in_fd_ = in_pipe[1];
        out_fd_ = out_pipe[0];
        err_fd_ = err_pipe[0];
        return true;
    }

    bool send_raw(std::string_view line_with_nl) {
        return in_fd_ >= 0 && write_all_fd(in_fd_, line_with_nl);
    }

    bool send_json(const nlohmann::json& msg) {
        std::string line = msg.dump();
        line.push_back('\n');
        return send_raw(line);
    }

    std::optional<std::string> read_line(int timeout_ms = 15000) {
        for (;;) {
            const size_t nl = out_buf_.find('\n');
            if (nl != std::string::npos) {
                std::string line = out_buf_.substr(0, nl);
                if (!line.empty() && line.back() == '\r') {
                    line.pop_back();
                }
                out_buf_.erase(0, nl + 1);
                return line;
            }

            struct pollfd fds[2];
            fds[0].fd = out_fd_;
            fds[0].events = POLLIN;
            fds[0].revents = 0;
            fds[1].fd = err_fd_;
            fds[1].events = POLLIN;
            fds[1].revents = 0;

            const int pr = poll(fds, err_fd_ >= 0 ? 2 : 1, timeout_ms);
            if (pr < 0) {
                if (errno == EINTR) {
                    continue;
                }
                return std::nullopt;
            }
            if (pr == 0) {
                return std::nullopt;
            }

            char buf[4096];
            if (err_fd_ >= 0 && (fds[1].revents & (POLLIN | POLLHUP | POLLERR))) {
                const ssize_t en = read(err_fd_, buf, sizeof(buf));
                if (en > 0) {
                    stderr_data_.append(buf, static_cast<size_t>(en));
                } else if (en == 0) {
                    close(err_fd_);
                    err_fd_ = -1;
                }
            }
            if (fds[0].revents & (POLLIN | POLLHUP | POLLERR)) {
                const ssize_t n = read(out_fd_, buf, sizeof(buf));
                if (n > 0) {
                    out_buf_.append(buf, static_cast<size_t>(n));
                } else if (n == 0) {
                    return std::nullopt;
                } else if (errno != EINTR) {
                    return std::nullopt;
                }
            }
        }
    }

    std::optional<nlohmann::json> rpc_call(const nlohmann::json& req) {
        if (!send_json(req)) {
            return std::nullopt;
        }
        auto line = read_line();
        if (!line.has_value()) {
            return std::nullopt;
        }
        auto parsed = nlohmann::json::parse(*line, nullptr, false);
        if (parsed.is_discarded()) {
            std::cerr << "[MCP PARSE FAIL] raw line: " << *line << "\n";
            return std::nullopt;
        }
        return parsed;
    }

    int close_session() {
        if (in_fd_ >= 0) {
            close(in_fd_);
            in_fd_ = -1;
        }
        if (out_fd_ >= 0) {
            close(out_fd_);
            out_fd_ = -1;
        }
        if (err_fd_ >= 0) {
            close(err_fd_);
            err_fd_ = -1;
        }
        int exit_code = -1;
        if (pid_ > 0) {
            int status = 0;
            while (waitpid(pid_, &status, 0) < 0) {
                if (errno != EINTR) {
                    break;
                }
            }
            if (WIFEXITED(status)) {
                exit_code = WEXITSTATUS(status);
            }
            pid_ = -1;
        }
        return exit_code;
    }

    const std::string& stderr_data() const { return stderr_data_; }

private:
    pid_t pid_ = -1;
    int in_fd_ = -1;
    int out_fd_ = -1;
    int err_fd_ = -1;
    std::string out_buf_;
    std::string stderr_data_;
};

const std::string kHelloSexpr = R"sexpr((module "hello"
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:main" (name "main") (export_c true) (params) (ret i32) (effects ffi io)
    (body
      (expr (call "extern:puts" (str_z "Hello, World!")))
      (ret (i32 0)))))
)sexpr";

// Broken module: calls "extern:put" (typo -> candidate "extern:puts") AND "extern:puts"
// from a pure function (EffectViolation)!
const std::string kBrokenSexpr = R"sexpr((module "hello_broken"
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:main" (name "main") (export_c true) (params) (ret i32) (effects pure)
    (body
      (expr (call "extern:put" (str_z "Hello, World!")))
      (expr (call "extern:puts" (str_z "Hello, World!")))
      (ret (i32 0)))))
)sexpr";

// ============================================================================
// Test 1: telos schema & telos fmt
// ============================================================================

void test_cli_schema_and_fmt() {
    TempDirGuard tmp("telos_e2e_schema_fmt");

    // 1a. telos schema --format json-schema
    {
        const ProcResult r = run_telos({"schema", "--format", "json-schema"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j.is_object());
        CHECK(j.contains("properties"));
        CHECK(j["properties"].contains("ir_version"));
    }

    // 1b. telos schema --format sexpr-spec
    {
        const ProcResult r = run_telos({"schema", "--format", "sexpr-spec"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        CHECK(r.stdout_data.find("(module") != std::string::npos);
        CHECK(r.stdout_data.find("Hello, World!") != std::string::npos);
    }

    // 1c. Unknown schema format fails with exit 1
    {
        const ProcResult r = run_telos({"schema", "--format", "yaml"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 1);
    }

    // 1d. telos fmt: S-expr -> JSON -> Lite3 -> S-expr round-trip
    const auto sexpr_path = tmp.dir / "hello.telos";
    const auto json_path = tmp.dir / "hello.json";
    const auto lite3_path = tmp.dir / "hello.l3";
    const auto roundtrip_sexpr_path = tmp.dir / "hello_rt.telos";
    CHECK(write_text_file(sexpr_path, kHelloSexpr));

    {
        const ProcResult r = run_telos(
            {"fmt", "--input", sexpr_path.string(), "--to", "json", "--out", json_path.string()});
        CHECK(r.spawned && r.exit_code == 0);
        const auto j = nlohmann::json::parse(read_text_file(json_path), nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["module_name"] == "hello");
    }
    {
        const ProcResult r = run_telos(
            {"fmt", "--input", json_path.string(), "--to", "lite3", "--out", lite3_path.string()});
        CHECK(r.spawned && r.exit_code == 0);
        CHECK(std::filesystem::exists(lite3_path));
        CHECK(std::filesystem::file_size(lite3_path) > 0);
    }
    {
        const ProcResult r = run_telos({"fmt", "--input", lite3_path.string(), "--to", "sexpr",
                                        "--out", roundtrip_sexpr_path.string()});
        CHECK(r.spawned && r.exit_code == 0);
        const auto dec = telos::decode_sexpr(read_text_file(roundtrip_sexpr_path));
        CHECK(dec.ok);
        CHECK(dec.value == telos::make_hello_world_module());
    }
    // Stdin ("-") formatting
    {
        const ProcResult r = run_telos({"fmt", "--input", "-", "--to", "json"}, kHelloSexpr);
        CHECK(r.spawned && r.exit_code == 0);
        const auto dec = telos::decode_json(r.stdout_data);
        CHECK(dec.ok);
        CHECK(dec.value == telos::make_hello_world_module());
    }
}

// ============================================================================
// Test 2: telos verify — Repair Diagnostics & Fail-Closed Key Policy
// ============================================================================

void test_cli_verify_repair_and_key_policy() {
    TempDirGuard tmp("telos_e2e_verify");

    const auto broken_path = tmp.dir / "broken.telos";
    const auto hello_path = tmp.dir / "hello.telos";
    const auto key_path = tmp.dir / "key.txt";
    const auto unkeyed_bundle = tmp.dir / "hello_unkeyed.l3b";
    const auto keyed_bundle = tmp.dir / "hello_keyed.l3b";

    CHECK(write_text_file(broken_path, kBrokenSexpr));
    CHECK(write_text_file(hello_path, kHelloSexpr));
    CHECK(write_text_file(key_path, "telos-e2e-super-secret-hmac-key-2026\n"));

    // 2a. Broken module with --allow-unkeyed exits 2 with RepairDiagnostics
    {
        const ProcResult r = run_telos(
            {"verify", "--input", broken_path.string(), "--author", "agent:e2e", "--allow-unkeyed"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 2);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j.contains("ok") && j["ok"] == false);
        CHECK(j.contains("diagnostics") && j["diagnostics"].is_array());

        bool found_puts_candidate = false;
        bool found_effect_violation = false;
        for (const auto& d : j["diagnostics"]) {
            if (d.contains("code") && d["code"] == "EffectViolation") {
                found_effect_violation = true;
            }
            if (d.contains("candidates") && d["candidates"].is_array()) {
                for (const auto& c : d["candidates"]) {
                    if (c == "extern:puts") {
                        found_puts_candidate = true;
                    }
                }
            }
        }
        CHECK(found_puts_candidate);
        CHECK(found_effect_violation);
    }

    // 2b. Valid Hello, World! WITHOUT key and WITHOUT --allow-unkeyed FAILS CLOSED (exit 1)
    {
        const ProcResult r =
            run_telos({"verify", "--input", hello_path.string(), "--author", "agent:e2e"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 1);
        CHECK(!r.stderr_data.empty());
    }

    // 2c. Passing BOTH --key-file and --allow-unkeyed fails with exit 1
    {
        const ProcResult r = run_telos({"verify", "--input", hello_path.string(), "--author",
                                        "agent:e2e", "--key-file", key_path.string(),
                                        "--allow-unkeyed"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 1);
    }

    // 2d. Valid Hello, World! with --allow-unkeyed exits 0, keyed == false
    {
        const ProcResult r = run_telos({"verify", "--input", hello_path.string(), "--author",
                                        "agent:e2e", "--allow-unkeyed", "--out",
                                        unkeyed_bundle.string()});
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        CHECK(std::filesystem::exists(unkeyed_bundle));
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == true);
        CHECK(j["keyed"] == false);
        CHECK(j["status"] == "VERIFIED");
        CHECK(!j["bundle_id"].get<std::string>().empty());
        CHECK(j["report"]["uninit_warnings"] == 0);
        CHECK(j["report"]["dead_branches"] == 0);
        CHECK(j["report"]["unreferenced_internal_symbols"] == 0);
        CHECK(j["report"]["graph_nodes"].get<size_t>() > 0);
        CHECK(j["report"]["graph_edges"].get<size_t>() > 0);
    }

    // 2e. Valid Hello, World! with --key-file exits 0, keyed == true
    {
        const ProcResult r = run_telos({"verify", "--input", hello_path.string(), "--author",
                                        "agent:e2e", "--key-file", key_path.string(), "--out",
                                        keyed_bundle.string()});
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        CHECK(std::filesystem::exists(keyed_bundle));
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == true);
        CHECK(j["keyed"] == true);
        CHECK(j["certificate"]["validated"] == true);
        CHECK(j["certificate"]["z3_status"] == "Proven");
    }

    // 2f. Valid Hello, World! with TELOS_HMAC_KEY env var exits 0, keyed == true
    {
        const ProcResult r = run_telos(
            {"verify", "--input", hello_path.string(), "--author", "agent:env"},
            {},
            true,
            {{"TELOS_HMAC_KEY", "telos-env-secret-key-2026"}, {"TELOS_HMAC_KEY_ID", "env-e2e"}});
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == true);
        CHECK(j["keyed"] == true);
        CHECK(!j["bundle_id"].get<std::string>().empty());
        CHECK(j["report"]["graph_nodes"].get<size_t>() > 0);
    }
}

// ============================================================================
// Test 3: telos patch, telos run, and telos build (from keyed .l3b bundle)
// ============================================================================

void test_cli_patch_run_and_build() {
    TempDirGuard tmp("telos_e2e_patch_run_build");

    const auto hello_path = tmp.dir / "hello.telos";
    const auto patch_path = tmp.dir / "add_fn.json";
    const auto patched_path = tmp.dir / "patched.telos";
    const auto key_path = tmp.dir / "key.txt";
    const auto keyed_bundle = tmp.dir / "hello_keyed.l3b";
    const auto hello_bin = tmp.dir / "hello_bin";
    const auto hello_ir = tmp.dir / "hello.ll";
    const auto hello_obj = tmp.dir / "hello.o";
    const auto hello_hdr = tmp.dir / "hello.h";

    CHECK(write_text_file(hello_path, kHelloSexpr));
    CHECK(write_text_file(key_path, "telos-e2e-build-key-secret-0123456789\n"));

    // Build a patch JSON adding export_c telos_add(a: i32, b: i32) -> i32
    telos::TelosPatch add_patch;
    {
        telos::FuncDecl add_fn;
        add_fn.id = "fn:telos_add";
        add_fn.name = "telos_add";
        add_fn.export_c = true;
        add_fn.params = {
            telos::ParamDecl{"a", telos::TelosType{telos::TypeKind::I32}},
            telos::ParamDecl{"b", telos::TelosType{telos::TypeKind::I32}},
        };
        add_fn.ret_type = telos::TelosType{telos::TypeKind::I32};
        add_fn.body.push_back(telos::Stmt::Return{telos::Expr::make_binary(
            telos::BinaryOp::Add, telos::Expr::make_var("a"), telos::Expr::make_var("b"))});
        add_patch.upsert_functions.push_back(std::move(add_fn));
    }
    CHECK(write_text_file(patch_path, telos::encode_patch_json(add_patch)));

    // 3a. telos patch
    {
        const ProcResult r = run_telos({"patch", "--base", hello_path.string(), "--patch",
                                        patch_path.string(), "--out", patched_path.string()});
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        CHECK(std::filesystem::exists(patched_path));
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == true);
        CHECK(j.contains("blast_radius"));
        const auto& added = j["blast_radius"]["added_symbols"];
        CHECK(added.is_array() && added.size() == 1 && added[0] == "fn:telos_add");
    }

    // 3b. telos run on hello.telos
    {
        const ProcResult r = run_telos({"run", "--input", hello_path.string()});
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        CHECK(r.stdout_data == "Hello, World!\n");
    }

    // 3b-2. .telos file with byte-0 typo ("broken(") MUST return exit 2 + RepairDiagnostic
    //       in telos run & telos build (never misclassified as unkeyed .l3b bundle!)
    {
        const auto typo_path = tmp.dir / "typo.telos";
        CHECK(write_text_file(typo_path, "broken("));

        const ProcResult run_typo = run_telos({"run", "--input", typo_path.string()});
        CHECK(run_typo.spawned);
        CHECK(run_typo.exit_code == 2);
        const auto rj = nlohmann::json::parse(run_typo.stdout_data, nullptr, false);
        CHECK(!rj.is_discarded());
        CHECK(rj["ok"] == false);
        CHECK(rj["diagnostics"].is_array() && !rj["diagnostics"].empty());

        const ProcResult build_typo = run_telos(
            {"build", "--input", typo_path.string(), "--out", (tmp.dir / "typo_bin").string()});
        CHECK(build_typo.spawned);
        CHECK(build_typo.exit_code == 2);
        const auto bj = nlohmann::json::parse(build_typo.stdout_data, nullptr, false);
        CHECK(!bj.is_discarded());
        CHECK(bj["ok"] == false);
        CHECK(bj["diagnostics"].is_array() && !bj["diagnostics"].empty());
    }

    // 3c. Seal hello.telos with --key-file, verify build fails closed without key,
    //     then build native executable + IR + obj + header with --key-file and execute it!
    {
        const ProcResult v = run_telos({"verify", "--input", hello_path.string(), "--author",
                                        "agent:e2e", "--key-file", key_path.string(), "--out",
                                        keyed_bundle.string()});
        CHECK(v.spawned && v.exit_code == 0);
    }
    {
        // Fail closed when unpacking keyed bundle without key
        const ProcResult b_fail = run_telos(
            {"build", "--input", keyed_bundle.string(), "--out", hello_bin.string()});
        CHECK(b_fail.spawned);
        CHECK(b_fail.exit_code == 1);
    }
    {
        const ProcResult b = run_telos({
            "build",
            "--input",
            keyed_bundle.string(),
            "--key-file",
            key_path.string(),
            "-O2",
            "--out",
            hello_bin.string(),
            "--emit-ir",
            hello_ir.string(),
            "--emit-obj",
            hello_obj.string(),
            "--emit-header",
            hello_hdr.string(),
        });
        if (b.exit_code != 0) {
            std::cerr << "telos build stderr: " << b.stderr_data << "\n";
        }
        CHECK(b.spawned);
        CHECK(b.exit_code == 0);
        CHECK(std::filesystem::exists(hello_bin));
        CHECK(std::filesystem::exists(hello_ir));
        CHECK(std::filesystem::exists(hello_obj));
        CHECK(std::filesystem::exists(hello_hdr));

        const ProcResult run_bin = run_exec({hello_bin.string()});
        CHECK(run_bin.spawned);
        CHECK(run_bin.exit_code == 0);
        CHECK(run_bin.stdout_data == "Hello, World!\n");
    }
}

// ============================================================================
// Test 4: Persistent MCP --stdio JSON-RPC 2.0 Agent Self-Repair Loop
// ============================================================================

void test_mcp_stdio_agent_self_repair_loop() {
    TempDirGuard tmp("telos_e2e_mcp");

    McpSession mcp;
    CHECK(mcp.start({"--allow-unkeyed"}));

    // 4a. initialize
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 1},
            {"method", "initialize"},
            {"params", {{"protocolVersion", "2024-11-05"}, {"clientInfo", {{"name", "e2e"}}}}},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["jsonrpc"] == "2.0");
            CHECK((*resp)["id"] == 1);
            CHECK((*resp)["result"]["protocolVersion"] == "2024-11-05");
            CHECK((*resp)["result"]["serverInfo"]["name"] == "telos");
            CHECK((*resp)["result"]["serverInfo"]["version"] == "1.0.0");
            CHECK((*resp)["result"]["capabilities"].contains("tools"));
            CHECK((*resp)["result"]["capabilities"].contains("resources"));
        }
    }

    // 4b. notifications/initialized (no response expected!)
    CHECK(mcp.send_json({
        {"jsonrpc", "2.0"},
        {"method", "notifications/initialized"},
        {"params", nlohmann::json::object()},
    }));

    // 4c. resources/list & resources/read
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 2},
            {"method", "resources/list"},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["id"] == 2);
            const auto& resources = (*resp)["result"]["resources"];
            CHECK(resources.is_array() && resources.size() == 2);
        }
    }
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 3},
            {"method", "resources/read"},
            {"params", {{"uri", "telos://schema"}}},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            const std::string text = (*resp)["result"]["contents"][0]["text"];
            const auto schema_j = nlohmann::json::parse(text, nullptr, false);
            CHECK(!schema_j.is_discarded());
            CHECK(schema_j["properties"].contains("ir_version"));
        }
    }
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 4},
            {"method", "resources/read"},
            {"params", {{"uri", "telos://sexpr-grammar"}}},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            const std::string text = (*resp)["result"]["contents"][0]["text"];
            CHECK(text.find("(module") != std::string::npos);
        }
    }
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 401},
            {"method", "resources/read"},
            {"params", {{"uri", "telos://does-not-exist"}}},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp).contains("error"));
            CHECK((*resp)["error"]["code"] == -32602);
        }
    }

    // 4d. tools/list — assert all 19 tools present (including baseline 10)
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 5},
            {"method", "tools/list"},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            const auto& tools = (*resp)["result"]["tools"];
            CHECK(tools.is_array() && tools.size() == 19);
            std::vector<std::string> names;
            for (const auto& t : tools) {
                names.push_back(t["name"].get<std::string>());
            }
            for (const char* expected : {
                     "telos_get_schema",
                     "telos_convert_format",
                     "telos_verify",
                     "telos_patch_and_verify",
                     "telos_run_jit",
                     "telos_build_native",
                     "telos_inspect_graph",
                     "telos_run_tests",
                     "telos_synth_tests",
                     "telos_mutate_audit",
                 }) {
                CHECK(std::find(names.begin(), names.end(), expected) != names.end());
            }
        }
    }

    // 4d-2. tools/call telos_get_schema & telos_convert_format (sexpr -> lite3_base64 -> json)
    {
        const auto sresp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 501},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_get_schema"},
                 {"arguments", {{"format", "sexpr-spec"}}},
             }},
        });
        CHECK(sresp.has_value());
        if (sresp.has_value()) {
            CHECK((*sresp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*sresp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == true);
            CHECK(inner["spec"].get<std::string>().find("(module") != std::string::npos);
        }

        const auto c1 = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 502},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_convert_format"},
                 {"arguments", {{"input", kHelloSexpr}, {"to", "lite3_base64"}}},
             }},
        });
        CHECK(c1.has_value());
        std::string b64;
        if (c1.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*c1)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == true);
            b64 = inner["output"].get<std::string>();
            CHECK(!b64.empty());
        }

        const auto c2 = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 503},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_convert_format"},
                 {"arguments", {{"input", b64}, {"to", "json"}}},
             }},
        });
        CHECK(c2.has_value());
        if (c2.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*c2)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == true);
            const auto dec = telos::decode_json(inner["output"].get<std::string>());
            CHECK(dec.ok && dec.value == telos::make_hello_world_module());
        }
    }

    // 4e. tools/call telos_verify on broken S-expr -> self-repair diagnostic
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 6},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_verify"},
                 {"arguments", {{"input", kBrokenSexpr}, {"author", "mcp-e2e"}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const std::string text = (*resp)["result"]["content"][0]["text"];
            const auto inner = nlohmann::json::parse(text, nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == false);
            bool found_puts = false;
            for (const auto& d : inner["diagnostics"]) {
                for (const auto& c : d["candidates"]) {
                    if (c == "extern:puts") {
                        found_puts = true;
                    }
                }
            }
            CHECK(found_puts);
        }
    }

    // 4f. tools/call telos_verify on repaired Hello, World! S-expr
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 7},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_verify"},
                 {"arguments", {{"input", kHelloSexpr}, {"author", "mcp-e2e"}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            CHECK(!inner["bundle_id"].get<std::string>().empty());
            CHECK(!inner["bundle_base64"].get<std::string>().empty());
            CHECK(inner["report"]["uninit_warnings"] == 0);
            CHECK(inner["report"]["dead_branches"] == 0);
        }
    }

    // 4g. tools/call telos_inspect_graph
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 8},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_inspect_graph"},
                 {"arguments", {{"input", kHelloSexpr}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            CHECK(inner["nodes_count"].get<size_t>() > 0);
            CHECK(inner["edges_count"].get<size_t>() > 0);
            CHECK(inner["symbols"].is_array() && inner["symbols"].size() == 2);
        }
    }

    // 4h. tools/call telos_patch_and_verify adding export_c telos_add
    {
        telos::TelosPatch add_patch;
        telos::FuncDecl add_fn;
        add_fn.id = "fn:telos_add";
        add_fn.name = "telos_add";
        add_fn.export_c = true;
        add_fn.params = {
            telos::ParamDecl{"a", telos::TelosType{telos::TypeKind::I32}},
            telos::ParamDecl{"b", telos::TelosType{telos::TypeKind::I32}},
        };
        add_fn.ret_type = telos::TelosType{telos::TypeKind::I32};
        add_fn.body.push_back(telos::Stmt::Return{telos::Expr::make_binary(
            telos::BinaryOp::Add, telos::Expr::make_var("a"), telos::Expr::make_var("b"))});
        add_patch.upsert_functions.push_back(std::move(add_fn));

        const auto patch_obj = nlohmann::json::parse(telos::encode_patch_json(add_patch));

        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 9},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_patch_and_verify"},
                 {"arguments",
                  {{"base", kHelloSexpr}, {"patch", patch_obj}, {"output_format", "sexpr"}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            const auto& added = inner["blast_radius"]["added_symbols"];
            CHECK(added.is_array() && added.size() == 1 && added[0] == "fn:telos_add");
        }
    }

    // 4i. tools/call telos_run_jit — MUST capture "Hello, World!\n" cleanly without corrupting JSON-RPC!
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 10},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_run_jit"},
                 {"arguments", {{"input", kHelloSexpr}, {"fn", "main"}, {"opt_level", "O2"}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["id"] == 10);
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            CHECK(inner["exit_value"] == 0);
            CHECK(inner["stdout"] == "Hello, World!\n");
        }
    }

    // 4j. tools/call telos_build_native -> execute built ELF binary
    {
        const auto out_bin = tmp.dir / "mcp_hello_bin";
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 11},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_build_native"},
                 {"arguments",
                  {{"input", kHelloSexpr}, {"out_path", out_bin.string()}, {"opt_level", "O2"}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["id"] == 11);
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            CHECK(std::filesystem::exists(out_bin));

            const ProcResult exec_res = run_exec({out_bin.string()});
            CHECK(exec_res.spawned);
            CHECK(exec_res.exit_code == 0);
            CHECK(exec_res.stdout_data == "Hello, World!\n");
        }
    }

    // 4k. Oversized (> 1 MiB) line -> JSON-RPC -32600 error, THEN ping proves session survived!
    {
        std::string huge_line(1048576 + 1024, 'x');
        huge_line.push_back('\n');
        CHECK(mcp.send_raw(huge_line));

        const auto err_line = mcp.read_line();
        CHECK(err_line.has_value());
        if (err_line.has_value()) {
            const auto err_j = nlohmann::json::parse(*err_line, nullptr, false);
            CHECK(!err_j.is_discarded());
            CHECK(err_j["jsonrpc"] == "2.0");
            CHECK(err_j.contains("error"));
            CHECK(err_j["error"]["code"] == -32600);
        }

        const auto ping_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 12},
            {"method", "ping"},
        });
        CHECK(ping_resp.has_value());
        if (ping_resp.has_value()) {
            CHECK((*ping_resp)["id"] == 12);
            CHECK((*ping_resp).contains("result"));
        }
    }

    // 4l. Deeply nested JSON (1,000 nested '[' / ']') -> JSON-RPC -32600 pre-parse guard,
    //     THEN ping (including a string containing 1,000 '[' + escaped quotes) proves session
    //     stays alive and the scanner is properly quote-aware!
    {
        std::string deep_line;
        deep_line.reserve(2001);
        deep_line.append(1000, '[');
        deep_line.append(1000, ']');
        deep_line.push_back('\n');
        CHECK(mcp.send_raw(deep_line));

        const auto err_line = mcp.read_line();
        CHECK(err_line.has_value());
        if (err_line.has_value()) {
            const auto err_j = nlohmann::json::parse(*err_line, nullptr, false);
            CHECK(!err_j.is_discarded());
            CHECK(err_j["jsonrpc"] == "2.0");
            CHECK(err_j.contains("error"));
            CHECK(err_j["error"]["code"] == -32600);
        }

        const std::string brackets_in_string =
            std::string(500, '[') + "\"escaped\\\"" + std::string(500, '[');
        const auto ping_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 13},
            {"method", "ping"},
            {"params", {{"payload", brackets_in_string}}},
        });
        CHECK(ping_resp.has_value());
        if (ping_resp.has_value()) {
            CHECK((*ping_resp)["id"] == 13);
            CHECK((*ping_resp).contains("result"));
        }
    }

    const int exit_code = mcp.close_session();
    CHECK(exit_code == 0);
}

// ============================================================================
// Test 5: MCP Fail-Closed Sealing Policy, Keyed Sealing & Arg Validation
// ============================================================================

void test_mcp_sealing_policy_and_validation() {
    TempDirGuard tmp("telos_e2e_mcp_sealing");
    const auto key_path = tmp.dir / "mcp_key.txt";
    CHECK(write_text_file(key_path, "telos-mcp-super-secret-hmac-key-2026\n"));

    // 5a. telos --stdio with NO key and NO --allow-unkeyed:
    //     read-only tools succeed, telos_verify fails closed, bad boolean arg rejected
    {
        McpSession mcp;
        CHECK(mcp.start({}));

        const auto schema_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 1},
            {"method", "tools/call"},
            {"params", {{"name", "telos_get_schema"}, {"arguments", nlohmann::json::object()}}},
        });
        CHECK(schema_resp.has_value());
        if (schema_resp.has_value()) {
            CHECK((*schema_resp)["result"]["isError"] == false);
        }

        const auto verify_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 2},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_verify"},
              {"arguments", {{"input", kHelloSexpr}, {"author", "mcp-nokey"}}}}},
        });
        CHECK(verify_resp.has_value());
        if (verify_resp.has_value()) {
            CHECK((*verify_resp)["result"]["isError"] == true);
        }

        const auto bad_bool_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 3},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_patch_and_verify"},
              {"arguments",
               {{"base", kHelloSexpr},
                {"patch", nlohmann::json::object()},
                {"strict_dead_branches", "not-a-bool"}}}}},
        });
        CHECK(bad_bool_resp.has_value());
        if (bad_bool_resp.has_value()) {
            CHECK((*bad_bool_resp)["result"]["isError"] == true);
        }

        CHECK(mcp.close_session() == 0);
    }

    // 5b. telos --stdio --key-file <path>: telos_verify succeeds with keyed == true
    {
        McpSession mcp;
        CHECK(mcp.start({"--key-file", key_path.string()}));

        const auto verify_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 10},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_verify"},
              {"arguments", {{"input", kHelloSexpr}, {"author", "mcp-keyed"}}}}},
        });
        CHECK(verify_resp.has_value());
        if (verify_resp.has_value()) {
            CHECK((*verify_resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*verify_resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            CHECK(inner["keyed"] == true);
            CHECK(!inner["bundle_id"].get<std::string>().empty());
            CHECK(inner["report"]["graph_nodes"].get<size_t>() > 0);
            CHECK(inner["report"]["uninit_warnings"] == 0);
            CHECK(inner["report"]["dead_branches"] == 0);
        }

        CHECK(mcp.close_session() == 0);
    }
}

// ============================================================================
// Test 6: CLI Milestone 2 — Contracts, Loops, telos synth-tests & telos test
// ============================================================================

const std::string kBuggyAbsSexpr = R"sexpr((module "buggy_abs"
  (ir_version 2)
  (fn "fn:abs_i32" (name "abs_i32") (export_c true) (params (x i32)) (ret i32) (effects pure)
    (ensures (gte (var result) (i32 0)))
    (body
      (if (lt (var x) (i32 0))
        (then
          (ret (neg (var x))))
        (else
          (ret (var x)))))))
)sexpr";

const std::string kSumToSexpr = R"sexpr((module "sum_to_mod"
  (ir_version 2)
  (fn "fn:sum_to" (name "sum_to") (export_c true) (params (n i32)) (ret i32) (effects pure)
    (requires (and (lte (i32 0) (var n)) (lte (var n) (i32 1000))))
    (ensures
      (and
        (eq (mul (i32 2) (var result)) (mul (var n) (add (var n) (i32 1))))
        (gte (var result) (i32 0))))
    (body
      (let i i32 (i32 0))
      (let acc i32 (i32 0))
      (while (lt (var i) (var n))
        (invariant
          (and
            (and (lte (i32 0) (var i)) (lte (var i) (var n)))
            (and
              (lte (i32 0) (var acc))
              (eq (mul (i32 2) (var acc)) (mul (var i) (add (var i) (i32 1)))))))
        (decreases (sub (var n) (var i)))
        (body
          (set i (add (var i) (i32 1)))
          (set acc (add (var acc) (var i)))))
      (ret (var acc)))))
)sexpr";

void test_cli_m2_contracts_loops_test_and_synth() {
    TempDirGuard tmp("telos_e2e_m2_cli");

    const auto buggy_abs_path = tmp.dir / "buggy_abs.telos";
    const auto sum_to_path = tmp.dir / "sum_to.telos";
    const auto sum_to_tested_path = tmp.dir / "sum_to_tested.telos";
    const auto key_path = tmp.dir / "m2_key.txt";
    const auto sum_to_bundle = tmp.dir / "sum_to.l3b";

    CHECK(write_text_file(buggy_abs_path, kBuggyAbsSexpr));
    CHECK(write_text_file(sum_to_path, kSumToSexpr));
    CHECK(write_text_file(key_path, "telos-m2-e2e-secret-hmac-key-2026\n"));

    // 6a. telos verify on buggy_abs.telos -> exit 2, SignedOverflow witness with -2147483648
    {
        const ProcResult r =
            run_telos({"verify", "--input", buggy_abs_path.string(), "--allow-unkeyed"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 2);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == false);
        CHECK(j["diagnostics"].is_array());

        bool found_overflow_witness = false;
        for (const auto& d : j["diagnostics"]) {
            if (d.contains("code") && d["code"] == "SignedOverflow" &&
                d.contains("witness_json") && d["witness_json"].is_string()) {
                const std::string w = d["witness_json"].get<std::string>();
                if (w.find("-2147483648") != std::string::npos) {
                    found_overflow_witness = true;
                }
            }
        }
        CHECK(found_overflow_witness);
    }

    // 6a-2. telos verify --require-path-complete on untested sum_to.telos -> exit 2
    {
        const ProcResult r = run_telos({"verify", "--input", sum_to_path.string(),
                                        "--require-path-complete", "--allow-unkeyed"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 2);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == false);
    }

    // 6b. telos synth-tests on sum_to.telos -> exit 0, synthesized_count >= 2, 100% coverage
    {
        const ProcResult r = run_telos({"synth-tests", "--input", sum_to_path.string(), "--out",
                                        sum_to_tested_path.string(), "--to", "sexpr"});
        if (r.exit_code != 0) {
            std::cerr << "synth-tests stderr: " << r.stderr_data << "\nstdout: " << r.stdout_data
                      << "\n";
        }
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        CHECK(std::filesystem::exists(sum_to_tested_path));

        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == true);
        CHECK(j["synthesized_count"].get<size_t>() >= 2);
        CHECK(std::fabs(j["coverage"]["coverage_pct"].get<double>() - 100.0) < 1e-9);
        CHECK(std::fabs(j["after_coverage"]["coverage_pct"].get<double>() - 100.0) < 1e-9);
        CHECK(j["tests"].is_array() && j["tests"].size() >= 2);

        const auto dec = telos::decode_sexpr(read_text_file(sum_to_tested_path));
        CHECK(dec.ok);
        CHECK(dec.value.tests.size() >= 2);
    }

    // 6c. telos test on sum_to_tested.telos --require-path-complete -> exit 0, 100% coverage
    {
        const ProcResult r = run_telos(
            {"test", "--input", sum_to_tested_path.string(), "--require-path-complete"});
        if (r.exit_code != 0) {
            std::cerr << "telos test stderr: " << r.stderr_data << "\nstdout: " << r.stdout_data
                      << "\n";
        }
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == true);
        CHECK(j["passed_tests"].get<size_t>() >= 2);
        CHECK(j["failed_tests"] == 0);
        CHECK(j["total_tests"].get<size_t>() >= 2);
        CHECK(std::fabs(j["coverage"]["coverage_pct"].get<double>() - 100.0) < 1e-9);
        CHECK(j["report"]["loops_proved"] == 1);
        CHECK(j["report"]["tests_audited"].get<size_t>() >= 2);
        CHECK(j["report"]["vc_checks_passed"].get<size_t>() > 0);
        CHECK(j["report"]["vc_checks_failed"] == 0);
    }

    // 6d. Seal sum_to_tested.telos -> telos test passes with --key-file (exit 0) and fails closed
    //     without key (exit 1)
    {
        const ProcResult v = run_telos({"verify", "--input", sum_to_tested_path.string(),
                                        "--require-path-complete", "--key-file", key_path.string(),
                                        "--out", sum_to_bundle.string()});
        CHECK(v.spawned);
        CHECK(v.exit_code == 0);
        CHECK(std::filesystem::exists(sum_to_bundle));

        const ProcResult t_fail = run_telos({"test", "--input", sum_to_bundle.string()});
        CHECK(t_fail.spawned);
        CHECK(t_fail.exit_code == 1);

        const ProcResult t_ok = run_telos({"test", "--input", sum_to_bundle.string(), "--key-file",
                                           key_path.string(), "--require-path-complete"});
        CHECK(t_ok.spawned);
        CHECK(t_ok.exit_code == 0);
        const auto j = nlohmann::json::parse(t_ok.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == true);
        CHECK(j["passed_tests"].get<size_t>() >= 2);
        CHECK(j["failed_tests"] == 0);
        CHECK(std::fabs(j["coverage"]["coverage_pct"].get<double>() - 100.0) < 1e-9);
        CHECK(j.contains("stdout") && j["stdout"].is_string());
    }

    // 6e. Runtime-failing test case (contract-consistent wrong expected_ret) -> exit 2, failed_tests == 1
    {
        const std::string wrong_expected_sexpr = R"sexpr((module "wrong_expected"
  (ir_version 2)
  (fn "fn:abs_i32" (name "abs_i32") (export_c true) (params (x i32)) (ret i32) (effects pure)
    (requires (gt (var x) (i32 -2147483648)))
    (ensures (gte (var result) (i32 0)))
    (body
      (if (lt (var x) (i32 0))
        (then (ret (neg (var x))))
        (else (ret (var x))))))
  (test "test:wrong_abs" (target "fn:abs_i32") (args (i32 -5)) (expect (i32 99))))
)sexpr";
        const auto wrong_path = tmp.dir / "wrong_expected.telos";
        CHECK(write_text_file(wrong_path, wrong_expected_sexpr));

        const ProcResult r = run_telos({"test", "--input", wrong_path.string()});
        CHECK(r.spawned);
        CHECK(r.exit_code == 2);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == false);
        CHECK(j["failed_tests"] == 1);
        CHECK(j["passed_tests"] == 0);
        CHECK(j.contains("stdout") && j["stdout"].is_string());
    }

    // 6f. telos synth-tests --fn filter: valid filter succeeds (and emits stdout/diagnostics),
    //     unknown filter fails closed with exit 1!
    {
        const ProcResult ok_f = run_telos({"synth-tests", "--input", sum_to_path.string(),
                                           "--fn", "fn:sum_to", "--to", "sexpr"});
        CHECK(ok_f.spawned);
        CHECK(ok_f.exit_code == 0);
        const auto j = nlohmann::json::parse(ok_f.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == true);
        CHECK(j["synthesized_count"].get<size_t>() >= 2);
        CHECK(j.contains("stdout") && j["stdout"].is_string());
        CHECK(j.contains("diagnostics") && j["diagnostics"].is_array());

        const ProcResult bad_f = run_telos({"synth-tests", "--input", sum_to_path.string(),
                                            "--fn", "fn:does_not_exist"});
        CHECK(bad_f.spawned);
        CHECK(bad_f.exit_code == 1);
        CHECK(bad_f.stderr_data.find("fn:does_not_exist") != std::string::npos);
    }

    // 6g. --strict-overflow-all & --no-strict-tautological-ensures on CLI telos verify
    {
        const std::string uncontracted_inc_sexpr = R"sexpr((module "inc_mod"
  (ir_version 2)
  (fn "fn:inc" (name "inc") (export_c true) (params (x i32)) (ret i32) (effects pure)
    (body
      (ret (add (var x) (i32 1))))))
)sexpr";
        const auto inc_path = tmp.dir / "inc.telos";
        CHECK(write_text_file(inc_path, uncontracted_inc_sexpr));

        const ProcResult r_default =
            run_telos({"verify", "--input", inc_path.string(), "--allow-unkeyed"});
        CHECK(r_default.spawned);
        CHECK(r_default.exit_code == 0);

        const ProcResult r_strict = run_telos({"verify", "--input", inc_path.string(),
                                               "--strict-overflow-all", "--allow-unkeyed"});
        CHECK(r_strict.spawned);
        CHECK(r_strict.exit_code == 2);
        const auto sj = nlohmann::json::parse(r_strict.stdout_data, nullptr, false);
        CHECK(!sj.is_discarded());
        CHECK(sj["ok"] == false);
        bool saw_overflow = false;
        for (const auto& d : sj["diagnostics"]) {
            if (d.contains("code") && d["code"] == "SignedOverflow") {
                saw_overflow = true;
            }
        }
        CHECK(saw_overflow);

        const std::string taut_sexpr = R"sexpr((module "taut_mod"
  (ir_version 2)
  (fn "fn:id" (name "id") (export_c true) (params (x i32)) (ret i32) (effects pure)
    (ensures (bool true))
    (body
      (ret (var x)))))
)sexpr";
        const auto taut_path = tmp.dir / "taut.telos";
        CHECK(write_text_file(taut_path, taut_sexpr));

        const ProcResult r_taut_fail =
            run_telos({"verify", "--input", taut_path.string(), "--allow-unkeyed"});
        CHECK(r_taut_fail.spawned);
        CHECK(r_taut_fail.exit_code == 2);

        const ProcResult r_taut_ok = run_telos({"verify", "--input", taut_path.string(),
                                                "--no-strict-tautological-ensures",
                                                "--allow-unkeyed"});
        CHECK(r_taut_ok.spawned);
        CHECK(r_taut_ok.exit_code == 0);
    }
}

// ============================================================================
// Test 7: MCP Milestone 2 — Agent Proof-Repair & Test-Synthesis Loop
// ============================================================================

void test_mcp_m2_agent_proof_repair_and_test_synthesis_loop() {
    McpSession mcp;
    CHECK(mcp.start({"--allow-unkeyed"}));

    // 7a. Agent calls telos_verify on buggy abs_i32 -> ok == false, SignedOverflow witness -2147483648
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 1},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_verify"},
                 {"arguments", {{"input", kBuggyAbsSexpr}, {"author", "mcp-m2"}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == false);

            bool found_witness = false;
            for (const auto& d : inner["diagnostics"]) {
                if (d["code"] == "SignedOverflow" && d["witness_json"].is_string()) {
                    const auto w = nlohmann::json::parse(
                        d["witness_json"].get<std::string>(), nullptr, false);
                    if (!w.is_discarded() && w.contains("x") &&
                        w["x"].get<int64_t>() == std::numeric_limits<int32_t>::min()) {
                        found_witness = true;
                    }
                }
            }
            CHECK(found_witness);
        }
    }

    // 7b. Agent repairs abs_i32 via telos_patch_and_verify adding requires (gt (var x) (i32 -2147483648))
    std::string repaired_module;
    {
        telos::TelosPatch repair_patch;
        telos::FuncDecl fn;
        fn.id = "fn:abs_i32";
        fn.name = "abs_i32";
        fn.export_c = true;
        fn.params = {telos::ParamDecl{"x", telos::TelosType{telos::TypeKind::I32}}};
        fn.ret_type = telos::TelosType{telos::TypeKind::I32};
        fn.requires_exprs.push_back(telos::Expr::make_binary(
            telos::BinaryOp::Gt,
            telos::Expr::make_var("x"),
            telos::Expr::make_i32(std::numeric_limits<int32_t>::min())));
        fn.ensures_exprs.push_back(telos::Expr::make_binary(
            telos::BinaryOp::Gte, telos::Expr::make_var("result"), telos::Expr::make_i32(0)));
        telos::Stmt::If if_neg;
        if_neg.cond = telos::Expr::make_binary(
            telos::BinaryOp::Lt, telos::Expr::make_var("x"), telos::Expr::make_i32(0));
        if_neg.then_body.push_back(
            telos::Stmt::Return{telos::Expr::make_unary(telos::UnaryOp::Neg, telos::Expr::make_var("x"))});
        if_neg.else_body.push_back(telos::Stmt::Return{telos::Expr::make_var("x")});
        fn.body.push_back(std::move(if_neg));
        repair_patch.upsert_functions.push_back(std::move(fn));

        const auto patch_obj = nlohmann::json::parse(telos::encode_patch_json(repair_patch));
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 2},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_patch_and_verify"},
                 {"arguments",
                  {{"base", kBuggyAbsSexpr}, {"patch", patch_obj}, {"output_format", "sexpr"}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            repaired_module = inner["module"].get<std::string>();
            CHECK(!repaired_module.empty());
        }
    }

    // 7c. Agent calls telos_synth_tests on repaired abs_i32 -> ok == true, synthesized_count >= 2, 100% coverage
    std::string tested_module;
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 3},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_synth_tests"},
                 {"arguments", {{"input", repaired_module}, {"output_format", "sexpr"}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            CHECK(inner["synthesized_count"].get<size_t>() >= 2);
            CHECK(std::fabs(inner["after_coverage"]["coverage_pct"].get<double>() - 100.0) < 1e-9);
            CHECK(inner["tests"].is_array() && inner["tests"].size() >= 2);
            tested_module = inner["module"].get<std::string>();
            CHECK(!tested_module.empty());
        }
    }

    // 7d. Agent calls telos_run_tests with require_path_complete: true -> ok == true, 100% coverage
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 4},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_run_tests"},
                 {"arguments",
                  {{"input", tested_module}, {"require_path_complete", true}, {"opt_level", "O2"}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["id"] == 4);
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            CHECK(inner["passed_tests"].get<size_t>() >= 2);
            CHECK(inner["failed_tests"] == 0);
            CHECK(std::fabs(inner["coverage"]["coverage_pct"].get<double>() - 100.0) < 1e-9);
            CHECK(inner["report"]["vc_checks_passed"].get<size_t>() > 0);
        }
    }

    // 7e. Stdout isolation during telos_run_tests when tested function calls puts() + arg validation
    {
        const std::string noisy_test_sexpr = R"sexpr((module "noisy_test"
  (ir_version 2)
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:noisy" (name "noisy") (export_c true) (params (x i32)) (ret i32) (effects ffi io)
    (body
      (expr (call "extern:puts" (str_z "NOISY_STDOUT_LINE")))
      (ret (var x))))
  (test "test:noisy_1" (target "fn:noisy") (args (i32 7)) (expect (i32 7))))
)sexpr";

        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 5},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_run_tests"},
                 {"arguments", {{"input", noisy_test_sexpr}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["id"] == 5);
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            CHECK(inner["passed_tests"] == 1);
            CHECK(inner["stdout"] == "NOISY_STDOUT_LINE\n");
        }

        // Reject non-boolean require_path_complete in telos_verify cleanly
        const auto bad_verify = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 6},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_verify"},
                 {"arguments", {{"input", kHelloSexpr}, {"require_path_complete", "yes"}}},
             }},
        });
        CHECK(bad_verify.has_value());
        if (bad_verify.has_value()) {
            CHECK((*bad_verify)["result"]["isError"] == true);
        }

        // Verify JSON-RPC framing stayed 100% intact with ping
        const auto ping_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 7},
            {"method", "ping"},
        });
        CHECK(ping_resp.has_value());
        if (ping_resp.has_value()) {
            CHECK((*ping_resp)["id"] == 7);
            CHECK((*ping_resp).contains("result"));
        }
    }

    // 7f. Runtime-failing test case (contract-consistent wrong expected_ret) via MCP telos_run_tests
    {
        const std::string wrong_expected_sexpr = R"sexpr((module "wrong_expected_mcp"
  (ir_version 2)
  (fn "fn:abs_i32" (name "abs_i32") (export_c true) (params (x i32)) (ret i32) (effects pure)
    (requires (gt (var x) (i32 -2147483648)))
    (ensures (gte (var result) (i32 0)))
    (body
      (if (lt (var x) (i32 0))
        (then (ret (neg (var x))))
        (else (ret (var x))))))
  (test "test:wrong_abs" (target "fn:abs_i32") (args (i32 -5)) (expect (i32 99))))
)sexpr";

        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 8},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_run_tests"},
                 {"arguments", {{"input", wrong_expected_sexpr}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == false);
            CHECK(inner["failed_tests"] == 1);
            CHECK(inner["passed_tests"] == 0);
        }
    }

    // 7g. MCP telos_synth_tests fn_id filter: valid filter succeeds, unknown filter fails closed
    {
        const auto ok_f = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 9},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_synth_tests"},
                 {"arguments", {{"input", repaired_module}, {"fn_id", "abs_i32"}}},
             }},
        });
        CHECK(ok_f.has_value());
        if (ok_f.has_value()) {
            CHECK((*ok_f)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*ok_f)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            CHECK(inner["synthesized_count"].get<size_t>() >= 2);
        }

        const auto bad_f = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 10},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_synth_tests"},
                 {"arguments", {{"input", repaired_module}, {"fn_id", "fn:does_not_exist"}}},
             }},
        });
        CHECK(bad_f.has_value());
        if (bad_f.has_value()) {
            CHECK((*bad_f)["result"]["isError"] == true);
        }
    }

    // 7h. MCP telos_verify strict_overflow_all: true rejects uncontracted overflowing function
    {
        const std::string uncontracted_inc_sexpr = R"sexpr((module "inc_mod_mcp"
  (ir_version 2)
  (fn "fn:inc" (name "inc") (export_c true) (params (x i32)) (ret i32) (effects pure)
    (body
      (ret (add (var x) (i32 1))))))
)sexpr";

        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 11},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_verify"},
                 {"arguments",
                  {{"input", uncontracted_inc_sexpr}, {"strict_overflow_all", true}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == false);
            bool saw_overflow = false;
            for (const auto& d : inner["diagnostics"]) {
                if (d.contains("code") && d["code"] == "SignedOverflow") {
                    saw_overflow = true;
                }
            }
            CHECK(saw_overflow);
        }
    }

    CHECK(mcp.close_session() == 0);
}

// ============================================================================
// Test 8: CLI Milestone 3 — telos mutate & telos verify --require-zero-spec-ambiguity
// ============================================================================

const std::string kWeakAbsM3Sexpr = R"sexpr((module "weak_abs_m3"
  (ir_version 2)
  (fn "fn:abs_i32" (name "abs_i32") (export_c true) (params (x i32)) (ret i32) (effects pure)
    (requires (gt (var x) (i32 -2147483648)))
    (ensures (gte (var result) (i32 0)))
    (body
      (if (lt (var x) (i32 0))
        (then (ret (neg (var x))))
        (else (ret (var x))))))
  (test "test:pos" (target "fn:abs_i32") (args (i32 5)) (expect (i32 5))))
)sexpr";

const std::string kStrongAbsM3Sexpr = R"sexpr((module "strong_abs_m3"
  (ir_version 2)
  (fn "fn:abs_i32" (name "abs_i32") (export_c true) (params (x i32)) (ret i32) (effects pure)
    (requires (gt (var x) (i32 -2147483648)))
    (ensures
      (or
        (and (lt (var x) (i32 0)) (eq (var result) (neg (var x))))
        (and (gte (var x) (i32 0)) (eq (var result) (var x)))))
    (body
      (if (lt (var x) (i32 0))
        (then (ret (neg (var x))))
        (else (ret (var x)))))))
)sexpr";

void test_cli_mutate_and_verify_ambiguity_gate() {
    TempDirGuard tmp("telos_e2e_m3_mutate");

    // 8a. telos --version reports 1.0.0
    {
        const ProcResult r = run_telos({"--version"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        CHECK(r.stdout_data == "telos 1.0.0\n");
    }

    const auto weak_path = tmp.dir / "weak_abs.telos";
    const auto strong_path = tmp.dir / "strong_abs.telos";
    const auto rejected_bundle = tmp.dir / "rejected.l3b";
    CHECK(write_text_file(weak_path, kWeakAbsM3Sexpr));
    CHECK(write_text_file(strong_path, kStrongAbsM3Sexpr));

    // 8b. Weak abs_i32 with --fail-on-ambiguity -> exit 2, survived_ambiguities >= 1,
    //     distinguishing_args has negative x and orig_output != mutant_output
    {
        const ProcResult r =
            run_telos({"mutate", "--input", weak_path.string(), "--fail-on-ambiguity"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 2);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        if (!j.is_discarded()) {
            CHECK(j["ok"] == false);
            CHECK(j["survived_ambiguities"].get<size_t>() >= 1);
            CHECK(j["spec_ambiguities"].is_array() && !j["spec_ambiguities"].empty());
            CHECK(j.contains("stdout") && j["stdout"].is_string());

            bool found_neg_distinguishing = false;
            for (const auto& amb : j["spec_ambiguities"]) {
                if (amb.contains("distinguishing_args") && amb["distinguishing_args"].is_object() &&
                    amb["distinguishing_args"].contains("x") &&
                    amb["distinguishing_args"]["x"].is_number_integer()) {
                    const int64_t x_val = amb["distinguishing_args"]["x"].get<int64_t>();
                    if (x_val < 0 && amb["orig_output"].is_string() &&
                        amb["mutant_output"].is_string() &&
                        !amb["orig_output"].get<std::string>().empty() &&
                        !amb["mutant_output"].get<std::string>().empty() &&
                        amb["orig_output"] != amb["mutant_output"]) {
                        found_neg_distinguishing = true;
                    }
                }
            }
            CHECK(found_neg_distinguishing);
        }
    }

    // 8c. telos verify --require-zero-spec-ambiguity on weak abs_i32 -> exit 2,
    //     SpecAmbiguity diagnostic + mutation_audit object, and NO bundle written!
    {
        const ProcResult r = run_telos({"verify", "--input", weak_path.string(),
                                        "--require-zero-spec-ambiguity", "--allow-unkeyed",
                                        "--out", rejected_bundle.string()});
        CHECK(r.spawned);
        CHECK(r.exit_code == 2);
        CHECK(!std::filesystem::exists(rejected_bundle));
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == false);
        CHECK(j.contains("mutation_audit") && j["mutation_audit"].is_object());
        CHECK(j["mutation_audit"]["survived_ambiguities"].get<size_t>() >= 1);
        bool saw_spec_ambiguity = false;
        for (const auto& d : j["diagnostics"]) {
            if (d.contains("code") && d["code"] == "SpecAmbiguity") {
                saw_spec_ambiguity = true;
            }
        }
        CHECK(saw_spec_ambiguity);
    }

    // 8d. Strong-contract abs_i32 -> exit 0, survived_ambiguities == 0, 100.0% score
    {
        const ProcResult r = run_telos({"mutate", "--input", strong_path.string(),
                                        "--fail-on-ambiguity", "-O3", "--cpu", "x86-64"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == true);
        CHECK(j["survived_ambiguities"] == 0);
        CHECK(j["killed_by_contract"].get<size_t>() >= 1);
        CHECK(std::fabs(j["mutation_score_pct"].get<double>() - 100.0) < 1e-9);
    }

    // 8e. telos verify --require-zero-spec-ambiguity on strong abs_i32 -> exit 0
    {
        const ProcResult r = run_telos({"verify", "--input", strong_path.string(),
                                        "--require-zero-spec-ambiguity", "--allow-unkeyed"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        CHECK(j["ok"] == true);
        CHECK(j.contains("mutation_audit") && j["mutation_audit"].is_object());
        CHECK(j["mutation_audit"]["survived_ambiguities"] == 0);
        CHECK(std::fabs(j["mutation_audit"]["mutation_score_pct"].get<double>() - 100.0) < 1e-9);
    }

    // 8f. Fail-closed CLI arg validation for mutate: unknown --fn, empty --fn "", bad --max-mutants, bad --cpu
    {
        const ProcResult bad_fn =
            run_telos({"mutate", "--input", strong_path.string(), "--fn", "nonexistent"});
        CHECK(bad_fn.spawned && bad_fn.exit_code == 1);

        const ProcResult empty_fn =
            run_telos({"mutate", "--input", strong_path.string(), "--fn", ""});
        CHECK(empty_fn.spawned && empty_fn.exit_code == 1);

        const ProcResult empty_synth_fn =
            run_telos({"synth-tests", "--input", strong_path.string(), "--fn", ""});
        CHECK(empty_synth_fn.spawned && empty_synth_fn.exit_code == 1);

        const ProcResult zero_mut =
            run_telos({"mutate", "--input", strong_path.string(), "--max-mutants", "0"});
        CHECK(zero_mut.spawned && zero_mut.exit_code == 1);

        const ProcResult huge_mut =
            run_telos({"mutate", "--input", strong_path.string(), "--max-mutants", "129"});
        CHECK(huge_mut.spawned && huge_mut.exit_code == 1);

        const ProcResult neg_mut =
            run_telos({"mutate", "--input", strong_path.string(), "--max-mutants", "-1"});
        CHECK(neg_mut.spawned && neg_mut.exit_code == 1);

        const ProcResult bad_cpu =
            run_telos({"mutate", "--input", strong_path.string(), "--cpu", "-bad"});
        CHECK(bad_cpu.spawned && bad_cpu.exit_code == 1);

        const ProcResult bad_cpu_punct =
            run_telos({"mutate", "--input", strong_path.string(), "--cpu", "x86;rm"});
        CHECK(bad_cpu_punct.spawned && bad_cpu_punct.exit_code == 1);
    }

    // 8g. Positive --fn <valid_id>, --max-mutants 1 cap, and sealed .l3b bundle fail-closed policy
    {
        const ProcResult fn_ok = run_telos({"mutate", "--input", strong_path.string(),
                                            "--fn", "fn:abs_i32", "--fail-on-ambiguity"});
        CHECK(fn_ok.spawned && fn_ok.exit_code == 0);
        const auto fj = nlohmann::json::parse(fn_ok.stdout_data, nullptr, false);
        CHECK(!fj.is_discarded());
        if (!fj.is_discarded()) {
            CHECK(fj["ok"] == true);
            CHECK(fj["survived_ambiguities"] == 0);
        }

        const ProcResult cap1 =
            run_telos({"mutate", "--input", strong_path.string(), "--max-mutants", "1"});
        CHECK(cap1.spawned && cap1.exit_code == 0);
        const auto cj = nlohmann::json::parse(cap1.stdout_data, nullptr, false);
        CHECK(!cj.is_discarded());
        if (!cj.is_discarded()) {
            CHECK(cj["ok"] == true);
            CHECK(cj["total_mutants"].get<size_t>() == 1);
        }

        const auto key_path = tmp.dir / "mut_key.txt";
        const auto bundle_path = tmp.dir / "strong_abs.l3b";
        CHECK(write_text_file(key_path, "telos-m3-mutate-bundle-key-2026\n"));

        const ProcResult seal_r = run_telos({"verify", "--input", strong_path.string(),
                                             "--key-file", key_path.string(), "--out",
                                             bundle_path.string()});
        CHECK(seal_r.spawned && seal_r.exit_code == 0);
        CHECK(std::filesystem::exists(bundle_path));

        // Fail-closed without --key-file -> exit 1
        const ProcResult no_key_r = run_telos({"mutate", "--input", bundle_path.string()});
        CHECK(no_key_r.spawned && no_key_r.exit_code == 1);

        // Succeeds with --key-file -> exit 0
        const ProcResult keyed_r = run_telos({"mutate", "--input", bundle_path.string(),
                                              "--key-file", key_path.string(),
                                              "--fail-on-ambiguity"});
        CHECK(keyed_r.spawned && keyed_r.exit_code == 0);
        const auto kj = nlohmann::json::parse(keyed_r.stdout_data, nullptr, false);
        CHECK(!kj.is_discarded());
        if (!kj.is_discarded()) {
            CHECK(kj["ok"] == true);
            CHECK(kj["survived_ambiguities"] == 0);
            CHECK(std::fabs(kj["mutation_score_pct"].get<double>() - 100.0) < 1e-9);
        }
    }
}

// ============================================================================
// Test 9: CLI Milestone 3 — IFDS Taint, IDE Typestate, Slice OOB & -O3 Build
// ============================================================================

void test_cli_verify_v3_security_and_slice_build() {
    TempDirGuard tmp("telos_e2e_m3_security");

    // 9a. IFDS Taint: read_untrusted -> exec_sql fails with TaintViolation; --no-strict-taint passes
    {
        const std::string taint_sexpr = R"sexpr((module "taint_cli_e2e"
  (ir_version 3)
  (extern "extern:read_untrusted" (c_name "read_untrusted") (params) (ret str_z) (effects ffi io) (taint source))
  (extern "extern:exec_sql" (c_name "exec_sql") (params (q str_z)) (ret i32) (effects ffi io) (taint sink))
  (fn "fn:bad_sql" (name "bad_sql") (export_c true) (params) (ret i32) (effects ffi io)
    (body
      (let raw str_z (call "extern:read_untrusted"))
      (ret (call "extern:exec_sql" (var raw))))))
)sexpr";
        const auto p = tmp.dir / "taint.telos";
        CHECK(write_text_file(p, taint_sexpr));

        const ProcResult fail_r = run_telos({"verify", "--input", p.string(), "--allow-unkeyed"});
        CHECK(fail_r.spawned);
        CHECK(fail_r.exit_code == 2);
        const auto fj = nlohmann::json::parse(fail_r.stdout_data, nullptr, false);
        CHECK(!fj.is_discarded() && fj["ok"] == false);
        bool saw_taint = false;
        for (const auto& d : fj["diagnostics"]) {
            if (d.contains("code") && d["code"] == "TaintViolation") {
                saw_taint = true;
            }
        }
        CHECK(saw_taint);

        const ProcResult ok_r =
            run_telos({"verify", "--input", p.string(), "--no-strict-taint", "--allow-unkeyed"});
        CHECK(ok_r.spawned);
        CHECK(ok_r.exit_code == 0);
        const auto oj = nlohmann::json::parse(ok_r.stdout_data, nullptr, false);
        CHECK(!oj.is_discarded() && oj["ok"] == true);
        CHECK(oj["report"]["taint_violations"].get<size_t>() >= 1);
    }

    // 9b. IDE Typestate: leaked open_file fails with TypestateViolation; --no-strict-typestate passes
    {
        const std::string leak_sexpr = R"sexpr((module "typestate_cli_e2e"
  (ir_version 3)
  (extern "extern:open_file" (c_name "open_file") (params) (ret (handle "File")) (effects ffi io) (typestate open))
  (extern "extern:close_file" (c_name "close_file") (params (f (handle "File"))) (ret i32) (effects ffi io) (typestate close))
  (fn "fn:leak_file" (name "leak_file") (export_c true) (params) (ret i32) (effects ffi io)
    (body
      (let f (handle "File") (call "extern:open_file"))
      (ret (i32 0)))))
)sexpr";
        const auto p = tmp.dir / "leak.telos";
        CHECK(write_text_file(p, leak_sexpr));

        const ProcResult fail_r = run_telos({"verify", "--input", p.string(), "--allow-unkeyed"});
        CHECK(fail_r.spawned);
        CHECK(fail_r.exit_code == 2);
        const auto fj = nlohmann::json::parse(fail_r.stdout_data, nullptr, false);
        CHECK(!fj.is_discarded() && fj["ok"] == false);
        bool saw_typestate = false;
        for (const auto& d : fj["diagnostics"]) {
            if (d.contains("code") && d["code"] == "TypestateViolation") {
                saw_typestate = true;
            }
        }
        CHECK(saw_typestate);

        const ProcResult ok_r = run_telos(
            {"verify", "--input", p.string(), "--no-strict-typestate", "--allow-unkeyed"});
        CHECK(ok_r.spawned);
        CHECK(ok_r.exit_code == 0);
        const auto oj = nlohmann::json::parse(ok_r.stdout_data, nullptr, false);
        CHECK(!oj.is_discarded() && oj["ok"] == true);
        CHECK(oj["report"]["typestate_violations"].get<size_t>() >= 1);
    }

    // 9c. Slice bounds off-by-one -> exit 2 with SliceOutOfBounds + witness_json
    {
        const std::string oob_sexpr = R"sexpr((module "slice_oob_cli_e2e"
  (ir_version 3)
  (fn "fn:sum_oob" (name "sum_oob") (export_c true) (params (s (slice i32))) (ret i64) (effects pure)
    (body
      (let i i64 (i64 0))
      (let acc i64 (i64 0))
      (while (lte (var i) (slice_len (var s)))
        (invariant (and (lte (i64 0) (var i)) (lte (var i) (add (slice_len (var s)) (i64 1)))))
        (decreases (sub (add (slice_len (var s)) (i64 1)) (var i)))
        (body
          (let elem i32 (slice_index (var s) (var i)))
          (if (gt (var elem) (i32 0))
            (then (set acc (add (var acc) (i64 1)))))
          (set i (add (var i) (i64 1)))))
      (ret (var acc)))))
)sexpr";
        const auto p = tmp.dir / "slice_oob.telos";
        CHECK(write_text_file(p, oob_sexpr));

        const ProcResult r = run_telos({"verify", "--input", p.string(), "--allow-unkeyed"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 2);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded() && j["ok"] == false);
        bool saw_oob_witness = false;
        for (const auto& d : j["diagnostics"]) {
            if (d.contains("code") && d["code"] == "SliceOutOfBounds" &&
                d.contains("witness_json") && d["witness_json"].is_string() &&
                !d["witness_json"].get<std::string>().empty()) {
                saw_oob_witness = true;
            }
        }
        CHECK(saw_oob_witness);
    }

    // 9d. Valid sum_slice.telos -> telos build --emit-obj ... --header ... -O3 --cpu x86-64
    {
        const std::string sum_slice_sexpr = R"sexpr((module "sum_slice_cli_e2e"
  (ir_version 3)
  (fn "fn:sum_slice" (name "sum_slice") (export_c true) (params (s (slice i32))) (ret i64) (effects pure)
    (ensures (and (gte (var result) (i64 0)) (lte (var result) (slice_len (var s)))))
    (body
      (let i i64 (i64 0))
      (let acc i64 (i64 0))
      (while (lt (var i) (slice_len (var s)))
        (invariant
          (and
            (and (lte (i64 0) (var i)) (lte (var i) (slice_len (var s))))
            (and (lte (i64 0) (var acc)) (lte (var acc) (var i)))))
        (decreases (sub (slice_len (var s)) (var i)))
        (body
          (let elem i32 (slice_index (var s) (var i)))
          (if (gt (var elem) (i32 0))
            (then (set acc (add (var acc) (i64 1)))))
          (set i (add (var i) (i64 1)))))
      (ret (var acc)))))
)sexpr";
        const auto src_path = tmp.dir / "sum_slice.telos";
        const auto obj_path = tmp.dir / "sum_slice.o";
        const auto hdr_path = tmp.dir / "sum_slice.h";
        CHECK(write_text_file(src_path, sum_slice_sexpr));

        const ProcResult r = run_telos({
            "build",
            "--input",
            src_path.string(),
            "--emit-obj",
            obj_path.string(),
            "--header",
            hdr_path.string(),
            "-O3",
            "--cpu",
            "x86-64",
        });
        if (r.exit_code != 0) {
            std::cerr << "slice build stderr: " << r.stderr_data << "\nstdout: " << r.stdout_data
                      << "\n";
        }
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        CHECK(std::filesystem::exists(obj_path) && std::filesystem::file_size(obj_path) > 0);
        CHECK(std::filesystem::exists(hdr_path));
        const std::string hdr = read_text_file(hdr_path);
        CHECK(hdr.find("telos_slice_i32") != std::string::npos);
        CHECK(hdr.find("sum_slice") != std::string::npos);
    }
}

// ============================================================================
// Test 10: MCP Milestone 3 — 17 Tools & telos_mutate_audit Resolution Loop
// ============================================================================

void test_mcp_ten_tools_and_mutate_audit_loop() {
    McpSession mcp;
    CHECK(mcp.start({"--allow-unkeyed"}, /*use_mcp_subcommand=*/true));

    // 10a. initialize -> version 0.5.3
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 1},
            {"method", "initialize"},
            {"params", {{"protocolVersion", "2024-11-05"}, {"clientInfo", {{"name", "m3-e2e"}}}}},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["serverInfo"]["version"] == "1.0.0");
        }
    }

    // 10b. tools/list -> 19 tools including telos_mutate_audit
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 2},
            {"method", "tools/list"},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            const auto& tools = (*resp)["result"]["tools"];
            CHECK(tools.is_array() && tools.size() == 19);
            bool found_mutate = false;
            for (const auto& t : tools) {
                if (t["name"] == "telos_mutate_audit") {
                    found_mutate = true;
                }
            }
            CHECK(found_mutate);
        }
    }

    // 10c. telos_mutate_audit on weak abs_i32 with fail_on_ambiguity: true -> isError: true
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 3},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_mutate_audit"},
                 {"arguments", {{"input", kWeakAbsM3Sexpr}, {"fail_on_ambiguity", true}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == true);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == false);
            CHECK(inner["survived_ambiguities"].get<size_t>() >= 1);
            bool found_neg = false;
            for (const auto& amb : inner["spec_ambiguities"]) {
                if (amb.contains("distinguishing_args") && amb["distinguishing_args"].is_object() &&
                    amb["distinguishing_args"].contains("x") &&
                    amb["distinguishing_args"]["x"].is_number_integer() &&
                    amb["distinguishing_args"]["x"].get<int64_t>() < 0 &&
                    amb["orig_output"] != amb["mutant_output"]) {
                    found_neg = true;
                }
            }
            CHECK(found_neg);
        }
    }

    // 10d. telos_verify with require_zero_spec_ambiguity: true on weak abs_i32 -> isError: true,
    //      SpecAmbiguity diagnostic!
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 4},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_verify"},
                 {"arguments",
                  {{"input", kWeakAbsM3Sexpr}, {"require_zero_spec_ambiguity", true}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == true);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == false);
            CHECK(inner.contains("mutation_audit") && inner["mutation_audit"].is_object());
            bool saw_spec_ambiguity = false;
            for (const auto& d : inner["diagnostics"]) {
                if (d.contains("code") && d["code"] == "SpecAmbiguity") {
                    saw_spec_ambiguity = true;
                }
            }
            CHECK(saw_spec_ambiguity);
        }
    }

    // 10e. telos_patch_and_verify patching strengthened ensures onto abs_i32 -> ok: true
    std::string patched_strong_sexpr;
    {
        telos::TelosPatch patch;
        telos::FuncDecl fn;
        fn.id = "fn:abs_i32";
        fn.name = "abs_i32";
        fn.export_c = true;
        fn.params = {telos::ParamDecl{"x", telos::TelosType{telos::TypeKind::I32}}};
        fn.ret_type = telos::TelosType{telos::TypeKind::I32};
        fn.requires_exprs.push_back(telos::Expr::make_binary(
            telos::BinaryOp::Gt,
            telos::Expr::make_var("x"),
            telos::Expr::make_i32(std::numeric_limits<int32_t>::min())));
        fn.ensures_exprs.push_back(telos::Expr::make_binary(
            telos::BinaryOp::Or,
            telos::Expr::make_binary(
                telos::BinaryOp::And,
                telos::Expr::make_binary(
                    telos::BinaryOp::Lt, telos::Expr::make_var("x"), telos::Expr::make_i32(0)),
                telos::Expr::make_binary(
                    telos::BinaryOp::Eq,
                    telos::Expr::make_var("result"),
                    telos::Expr::make_unary(telos::UnaryOp::Neg, telos::Expr::make_var("x")))),
            telos::Expr::make_binary(
                telos::BinaryOp::And,
                telos::Expr::make_binary(
                    telos::BinaryOp::Gte, telos::Expr::make_var("x"), telos::Expr::make_i32(0)),
                telos::Expr::make_binary(
                    telos::BinaryOp::Eq, telos::Expr::make_var("result"), telos::Expr::make_var("x")))));
        telos::Stmt::If if_neg;
        if_neg.cond = telos::Expr::make_binary(
            telos::BinaryOp::Lt, telos::Expr::make_var("x"), telos::Expr::make_i32(0));
        if_neg.then_body.push_back(telos::Stmt::Return{
            telos::Expr::make_unary(telos::UnaryOp::Neg, telos::Expr::make_var("x"))});
        if_neg.else_body.push_back(telos::Stmt::Return{telos::Expr::make_var("x")});
        fn.body.push_back(std::move(if_neg));
        patch.upsert_functions.push_back(std::move(fn));

        const auto patch_obj = nlohmann::json::parse(telos::encode_patch_json(patch));
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 5},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_patch_and_verify"},
                 {"arguments",
                  {{"base", kWeakAbsM3Sexpr}, {"patch", patch_obj}, {"output_format", "sexpr"}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            patched_strong_sexpr = inner["module"].get<std::string>();
            CHECK(!patched_strong_sexpr.empty());
        }
    }

    // 10f. telos_mutate_audit on patched strong abs_i32 with fail_on_ambiguity: true, O3, x86-64
    //      -> isError: false, ok: true, survived_ambiguities == 0, mutation_score_pct == 100.0!
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 6},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_mutate_audit"},
                 {"arguments",
                  {{"input", patched_strong_sexpr},
                   {"fail_on_ambiguity", true},
                   {"opt_level", "O3"},
                   {"cpu", "x86-64"}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
            CHECK(inner["survived_ambiguities"] == 0);
            CHECK(std::fabs(inner["mutation_score_pct"].get<double>() - 100.0) < 1e-9);
        }
    }

    // 10g. Fail-closed validation: unknown/empty fn_id, out-of-range/non-int max_mutants,
    //      bad opt_level/cpu, nonexistent file path, and '-' stdin deadlock guard -> isError: true
    {
        auto expect_tool_error = [&](int id, nlohmann::json args_obj) {
            const auto resp = mcp.rpc_call({
                {"jsonrpc", "2.0"},
                {"id", id},
                {"method", "tools/call"},
                {"params", {{"name", "telos_mutate_audit"}, {"arguments", std::move(args_obj)}}},
            });
            CHECK(resp.has_value());
            if (resp.has_value()) {
                CHECK((*resp)["result"]["isError"] == true);
            }
            return resp;
        };

        (void)expect_tool_error(7, {{"input", patched_strong_sexpr}, {"fn_id", "fn:missing"}});
        (void)expect_tool_error(70, {{"input", patched_strong_sexpr}, {"fn_id", ""}});
        (void)expect_tool_error(71, {{"input", patched_strong_sexpr}, {"fn_id", nullptr}});
        (void)expect_tool_error(8, {{"input", patched_strong_sexpr}, {"max_mutants", 0}});
        (void)expect_tool_error(80, {{"input", patched_strong_sexpr}, {"max_mutants", 129}});
        (void)expect_tool_error(81, {{"input", patched_strong_sexpr}, {"max_mutants", 3.5}});
        (void)expect_tool_error(82, {{"input", patched_strong_sexpr}, {"max_mutants", true}});
        (void)expect_tool_error(83, {{"input", patched_strong_sexpr}, {"max_mutants", nullptr}});
        (void)expect_tool_error(84, {{"input", patched_strong_sexpr}, {"opt_level", "O4"}});
        (void)expect_tool_error(85, {{"input", patched_strong_sexpr}, {"opt_level", nullptr}});
        (void)expect_tool_error(86, {{"input", patched_strong_sexpr}, {"cpu", ""}});
        (void)expect_tool_error(87, {{"input", patched_strong_sexpr}, {"cpu", nullptr}});

        // Nonexistent file path returns clean file-not-found error (not decode diagnostics)
        const auto missing_resp =
            expect_tool_error(88, {{"input", "/tmp/does_not_exist_telos_e2e.telos"}});
        if (missing_resp.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*missing_resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            if (!inner.is_discarded()) {
                CHECK(inner.contains("error") && inner["error"].is_string() &&
                      inner["error"].get<std::string>().find("Failed to open") != std::string::npos);
            }
        }

        // '-' MUST fail immediately without reading/hanging MCP --stdio stdin!
        const auto dash_resp = expect_tool_error(89, {{"input", "-"}});
        if (dash_resp.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*dash_resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            if (!inner.is_discarded()) {
                CHECK(inner.contains("error") && inner["error"].is_string() &&
                      inner["error"].get<std::string>().find("stdin") != std::string::npos);
            }
        }

        // Impure EffectBits::Io function calling puts() runs cleanly without corrupting MCP framing!
        const std::string impure_io_sexpr = R"sexpr((module "impure_mut_mcp"
  (ir_version 2)
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:greet_code" (name "greet_code") (export_c true) (params (x i32)) (ret i32) (effects ffi io)
    (body
      (expr (call "extern:puts" (str_z "IMPURE_MUT_STDOUT")))
      (if (lt (var x) (i32 0))
        (then (ret (i32 -1)))
        (else (ret (i32 1)))))))
)sexpr";
        const auto io_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 90},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_mutate_audit"},
                 {"arguments", {{"input", impure_io_sexpr}, {"fail_on_ambiguity", false}}},
             }},
        });
        CHECK(io_resp.has_value());
        if (io_resp.has_value()) {
            CHECK((*io_resp)["id"] == 90);
            CHECK((*io_resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*io_resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            if (!inner.is_discarded()) {
                CHECK(inner["ok"] == true);
                CHECK(inner["total_mutants"].get<size_t>() >= 1);
                CHECK(inner.contains("stdout") && inner["stdout"].is_string());
            }
        }

        // Framing health check after all negative & impure-IO calls
        const auto ping = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 91},
            {"method", "ping"},
        });
        CHECK(ping.has_value() && (*ping)["id"] == 91 && (*ping).contains("result"));
    }

    CHECK(mcp.close_session() == 0);
}

// ============================================================================
// Test 11: M4 Task 0 Housekeeping — paths_truncated JSON, patch --no-strict-taint & MCP parity
// ============================================================================

void test_m4_task0_housekeeping_cli_and_mcp() {
    TempDirGuard tmp("telos_e2e_m4_task0");

    const std::string base_sexpr = R"sexpr((module "patch_taint_e2e"
  (ir_version 3)
  (extern "extern:read_untrusted" (c_name "read_untrusted") (params) (ret str_z) (effects ffi io) (taint source))
  (extern "extern:exec_sql" (c_name "exec_sql") (params (q str_z)) (ret i32) (effects ffi io) (taint sink))
  (fn "fn:run_query" (name "run_query") (export_c true) (params) (ret i32) (effects ffi io)
    (body
      (ret (call "extern:exec_sql" (str_z "SELECT 1"))))))
)sexpr";

    telos::TelosPatch taint_patch;
    {
        telos::FuncDecl fn;
        fn.id = "fn:run_query";
        fn.name = "run_query";
        fn.export_c = true;
        fn.ret_type = telos::TelosType{telos::TypeKind::I32};
        fn.effects = telos::EffectBits::Ffi | telos::EffectBits::Io;
        fn.body.push_back(telos::Stmt::Let{
            "raw",
            telos::TelosType{telos::TypeKind::StrZ},
            telos::Expr::make_call("extern:read_untrusted", {}),
        });
        fn.body.push_back(telos::Stmt::Return{
            telos::Expr::make_call("extern:exec_sql", {telos::Expr::make_var("raw")}),
        });
        taint_patch.upsert_functions.push_back(std::move(fn));
    }
    const std::string patch_json_str = telos::encode_patch_json(taint_patch);
    const auto patch_json_obj = nlohmann::json::parse(patch_json_str);

    const auto base_path = tmp.dir / "base.telos";
    const auto patch_path = tmp.dir / "taint_patch.json";
    CHECK(write_text_file(base_path, base_sexpr));
    CHECK(write_text_file(patch_path, patch_json_str));

    // 11a. telos verify JSON output emits report.paths_truncated == false on normal module
    {
        const ProcResult r = run_telos({"verify", "--input", base_path.string(), "--allow-unkeyed"});
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded() && j["ok"] == true);
        CHECK(j.contains("report") && j["report"].contains("paths_truncated"));
        CHECK(j["report"]["paths_truncated"].is_boolean());
        CHECK(j["report"]["paths_truncated"] == false);
    }

    // 11b. telos patch fails by default on tainted patch (exit 2, TaintViolation)
    //      and succeeds with --no-strict-taint (exit 0)
    {
        const ProcResult fail_r = run_telos(
            {"patch", "--base", base_path.string(), "--patch", patch_path.string()});
        CHECK(fail_r.spawned);
        CHECK(fail_r.exit_code == 2);
        const auto fj = nlohmann::json::parse(fail_r.stdout_data, nullptr, false);
        CHECK(!fj.is_discarded() && fj["ok"] == false);
        bool saw_taint = false;
        for (const auto& d : fj["diagnostics"]) {
            if (d.contains("code") && d["code"] == "TaintViolation") {
                saw_taint = true;
            }
        }
        CHECK(saw_taint);

        const ProcResult ok_r = run_telos({
            "patch",
            "--base",
            base_path.string(),
            "--patch",
            patch_path.string(),
            "--no-strict-taint",
        });
        CHECK(ok_r.spawned);
        CHECK(ok_r.exit_code == 0);
        const auto oj = nlohmann::json::parse(ok_r.stdout_data, nullptr, false);
        CHECK(!oj.is_discarded() && oj["ok"] == true);
    }

    // 11c. MCP telos_patch_and_verify exposes strict_taint/strict_typestate and honors strict_taint: false
    {
        McpSession mcp;
        CHECK(mcp.start({"--allow-unkeyed"}, /*use_mcp_subcommand=*/true));

        const auto init_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 1},
            {"method", "initialize"},
            {"params", {{"protocolVersion", "2024-11-05"}, {"clientInfo", {{"name", "m4-task0-e2e"}}}}},
        });
        CHECK(init_resp.has_value());

        const auto list_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 2},
            {"method", "tools/list"},
        });
        CHECK(list_resp.has_value());
        if (list_resp.has_value()) {
            bool found_patch_flags = false;
            for (const auto& t : (*list_resp)["result"]["tools"]) {
                if (t["name"] == "telos_patch_and_verify") {
                    const auto& props = t["inputSchema"]["properties"];
                    found_patch_flags =
                        props.contains("strict_taint") && props.contains("strict_typestate");
                }
            }
            CHECK(found_patch_flags);
        }

        const auto fail_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 3},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_patch_and_verify"},
                 {"arguments", {{"base", base_sexpr}, {"patch", patch_json_obj}}},
             }},
        });
        CHECK(fail_resp.has_value());
        if (fail_resp.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*fail_resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == false);
            bool saw_taint = false;
            for (const auto& d : inner["diagnostics"]) {
                if (d.contains("code") && d["code"] == "TaintViolation") {
                    saw_taint = true;
                }
            }
            CHECK(saw_taint);
        }

        const auto ok_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 4},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_patch_and_verify"},
                 {"arguments",
                  {{"base", base_sexpr}, {"patch", patch_json_obj}, {"strict_taint", false}}},
             }},
        });
        CHECK(ok_resp.has_value());
        if (ok_resp.has_value()) {
            CHECK((*ok_resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*ok_resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            CHECK(inner["ok"] == true);
        }

        CHECK(mcp.close_session() == 0);
    }
}

// ============================================================================
// Test 12: Milestone 4 CLI — DeadlockCycle, --no-strict-concurrency, Patch &
//          4-Thread Native ELF Build + ORC JIT Run
// ============================================================================

const std::string kDeadlockAbBaM4Sexpr = R"sexpr((module "deadlock_ab_ba_e2e"
  (ir_version 4)
  (global "g:m_a" "m_a" (mutex i64) (i64 0))
  (global "g:m_b" "m_b" (mutex i64) (i64 0))
  (fn "fn:worker_ab" (name "worker_ab") (export_c true) (params) (ret void) (effects lock)
    (body
      (with_lock (var m_a) ga
        (with_lock (var m_b) gb
          (deref_set ga (i64 1))
          (deref_set gb (i64 2))))))
  (fn "fn:worker_ba" (name "worker_ba") (export_c true) (params) (ret void) (effects lock)
    (body
      (with_lock (var m_b) gb
        (with_lock (var m_a) ga
          (deref_set gb (i64 3))
          (deref_set ga (i64 4)))))))
)sexpr";

const std::string kSafeLockOrderBaseM4Sexpr = R"sexpr((module "safe_lock_order_e2e"
  (ir_version 4)
  (global "g:m_a" "m_a" (mutex i64) (i64 0))
  (global "g:m_b" "m_b" (mutex i64) (i64 0))
  (fn "fn:worker_ab" (name "worker_ab") (export_c true) (params) (ret void) (effects lock)
    (body
      (with_lock (var m_a) ga
        (with_lock (var m_b) gb
          (deref_set ga (i64 1))
          (deref_set gb (i64 2))))))
  (fn "fn:worker_ba" (name "worker_ba") (export_c true) (params) (ret void) (effects lock)
    (body
      (with_lock (var m_a) ga
        (with_lock (var m_b) gb
          (deref_set ga (i64 3))
          (deref_set gb (i64 4)))))))
)sexpr";

const std::string kParallelCounterM4Sexpr = R"sexpr((module "parallel_counter_e2e"
  (ir_version 4)
  (global "g:mtx" "g_mtx" (mutex i64) (i64 0))
  (global "g:atm" "g_atm" (atomic i64) (i64 0))
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:worker" (name "worker") (export_c false) (params (iters i64)) (ret void) (effects lock)
    (requires (and (gte (var iters) (i64 0)) (lte (var iters) (i64 100000))))
    (body
      (let i i64 (i64 0))
      (while (lt (var i) (var iters))
        (invariant (and (lte (i64 0) (var i)) (lte (var i) (var iters))))
        (decreases (sub (var iters) (var i)))
        (body
          (with_lock (var g_mtx) g
            (if (lt (deref (var g)) (i64 1000000000))
              (then (deref_set g (add (deref (var g)) (i64 1))))))
          (expr (atomic_fetch_add acq_rel (var g_atm) (i64 1)))
          (set i (add (var i) (i64 1)))))))
  (fn "fn:main" (name "main") (export_c true) (params) (ret i32) (effects ffi io lock thread)
    (body
      (let t1 (thread_handle void) (spawn "fn:worker" (i64 25000)))
      (let t2 (thread_handle void) (spawn "fn:worker" (i64 25000)))
      (let t3 (thread_handle void) (spawn "fn:worker" (i64 25000)))
      (let t4 (thread_handle void) (spawn "fn:worker" (i64 25000)))
      (expr (join t1))
      (expr (join t2))
      (expr (join t3))
      (expr (join t4))
      (let mv i64 (i64 0))
      (with_lock (var g_mtx) g
        (set mv (deref (var g))))
      (let av i64 (atomic_load acquire (var g_atm)))
      (if (and (eq (var mv) (i64 100000)) (eq (var av) (i64 100000)))
        (then
          (expr (call "extern:puts" (str_z "100000 100000")))
          (ret (i32 0)))
        (else
          (ret (i32 1)))))))
)sexpr";

const std::string kForkJoinSumM4Sexpr = R"sexpr((module "fork_join_sum_mcp"
  (ir_version 4)
  (fn "fn:sum_range" (name "sum_range") (export_c false)
    (params (s (slice i32)) (lo i64) (hi i64)) (ret i64) (effects pure)
    (requires
      (and
        (and (lte (i64 0) (var lo)) (lte (var lo) (var hi)))
        (and (lte (var hi) (slice_len (var s)))
             (lte (sub (var hi) (var lo)) (i64 10000)))))
    (ensures
      (and (gte (var result) (i64 0)) (lte (var result) (i64 1000010000))))
    (body
      (let acc i64 (i64 0))
      (let i i64 (var lo))
      (while (lt (var i) (var hi))
        (invariant
          (and
            (and (lte (var lo) (var i)) (lte (var i) (var hi)))
            (and (gte (var acc) (i64 0)) (lte (var acc) (i64 1000010000)))))
        (decreases (sub (var hi) (var i)))
        (body
          (let v i32 (slice_index (var s) (var i)))
          (if (and (and (gte (var v) (i32 0)) (lte (var v) (i32 10000)))
                   (lte (var acc) (i64 1000000000)))
            (then (set acc (add (var acc) (cast i64 (var v))))))
          (set i (add (var i) (i64 1)))))
      (ret (var acc))))
  (fn "fn:parallel_sum_slice" (name "parallel_sum_slice") (export_c true)
    (params (s (slice i32))) (ret i64) (effects thread)
    (requires (eq (slice_len (var s)) (i64 1000)))
    (body
      (let t1 (thread_handle i64) (spawn "fn:sum_range" (var s) (i64 0) (i64 500)))
      (let t2 (thread_handle i64) (spawn "fn:sum_range" (var s) (i64 500) (i64 1000)))
      (let r1 i64 (join t1))
      (let r2 i64 (join t2))
      (if (and (and (gte (var r1) (i64 0)) (lte (var r1) (i64 100000000)))
               (and (gte (var r2) (i64 0)) (lte (var r2) (i64 100000000))))
        (then (ret (add (var r1) (var r2)))))
      (ret (i64 -1))))
  (fn "fn:run_parallel_sum" (name "run_parallel_sum") (export_c true)
    (params) (ret i64) (effects alloc thread)
    (body
      (match (buf_alloc i32 (i64 1000))
        (arm "Ok" b
          (let i i64 (i64 0))
          (while (lt (var i) (buf_len (var b)))
            (invariant (and (lte (i64 0) (var i)) (lte (var i) (buf_len (var b)))))
            (decreases (sub (buf_len (var b)) (var i)))
            (body
              (slice_set b (var i) (cast i32 (add (var i) (i64 1))))
              (set i (add (var i) (i64 1)))))
          (ret (call "fn:parallel_sum_slice" (buf_as_slice b))))
        (arm "Err" e
          (ret (i64 -2)))))))
)sexpr";

void test_cli_m4_concurrency_and_multithreaded_build() {
    TempDirGuard tmp("telos_e2e_m4_concurrency");

    const auto deadlock_path = tmp.dir / "deadlock.telos";
    const auto safe_base_path = tmp.dir / "safe_base.telos";
    const auto deadlock_patch_path = tmp.dir / "deadlock_patch.json";
    const auto counter_path = tmp.dir / "parallel_counter.telos";
    const auto counter_exe = tmp.dir / "parallel_counter";

    CHECK(write_text_file(deadlock_path, kDeadlockAbBaM4Sexpr));
    CHECK(write_text_file(safe_base_path, kSafeLockOrderBaseM4Sexpr));
    CHECK(write_text_file(counter_path, kParallelCounterM4Sexpr));

    // 12a. telos verify rejects AB/BA DeadlockCycle by default (exit 2, ConcurrencyViolation,
    //      report.concurrency_violations >= 1)
    {
        const ProcResult r = run_telos({
            "verify",
            "--input",
            deadlock_path.string(),
            "--allow-unkeyed",
        });
        CHECK(r.spawned);
        CHECK(r.exit_code == 2);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        if (!j.is_discarded()) {
            CHECK(j["ok"] == false);
            CHECK(j.contains("report") && j["report"].is_object());
            if (j.contains("report") && j["report"].contains("concurrency_violations")) {
                CHECK(j["report"]["concurrency_violations"].get<size_t>() >= 1);
            } else {
                CHECK(false);
            }
            bool saw_conc = false;
            for (const auto& d : j["diagnostics"]) {
                if (d.contains("code") && d["code"] == "ConcurrencyViolation") {
                    saw_conc = true;
                }
            }
            CHECK(saw_conc);
        }
    }

    // 12b. telos verify --no-strict-concurrency exits 0 while still reporting
    //      report.concurrency_violations >= 1
    {
        const ProcResult r = run_telos({
            "verify",
            "--input",
            deadlock_path.string(),
            "--allow-unkeyed",
            "--no-strict-concurrency",
        });
        CHECK(r.spawned);
        CHECK(r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        if (!j.is_discarded()) {
            CHECK(j["ok"] == true);
            CHECK(j.contains("report") && j["report"].contains("concurrency_violations"));
            CHECK(j["report"]["concurrency_violations"].get<size_t>() >= 1);
        }
    }

    // 12c. 4-thread parallel counter (mutex<i64> + atomic<i64>):
    //      telos build --emit-exe <exe> -O2 -> execute <exe> -> exit 0 & "100000 100000\n"
    //      AND telos run -O2 (ORC JIT) -> exit 0 & "100000 100000\n"
    {
        const ProcResult b = run_telos({
            "build",
            "--input",
            counter_path.string(),
            "--emit-exe",
            counter_exe.string(),
            "-O2",
        });
        if (b.exit_code != 0) {
            std::cerr << "parallel_counter build stderr: " << b.stderr_data
                      << "\nstdout: " << b.stdout_data << "\n";
        }
        CHECK(b.spawned);
        CHECK(b.exit_code == 0);
        CHECK(std::filesystem::exists(counter_exe));

        const ProcResult exec_res = run_exec({counter_exe.string()});
        CHECK(exec_res.spawned);
        CHECK(exec_res.exit_code == 0);
        CHECK(exec_res.stdout_data == "100000 100000\n");

        const ProcResult jit_res = run_telos({
            "run",
            "--input",
            counter_path.string(),
            "-O2",
        });
        if (jit_res.exit_code != 0) {
            std::cerr << "parallel_counter run stderr: " << jit_res.stderr_data
                      << "\nstdout: " << jit_res.stdout_data << "\n";
        }
        CHECK(jit_res.spawned);
        CHECK(jit_res.exit_code == 0);
        CHECK(jit_res.stdout_data == "100000 100000\n");
    }

    // 12d. telos patch rejects deadlock-introducing patch by default (exit 2, ConcurrencyViolation)
    //      and accepts it with --no-strict-concurrency (exit 0)
    {
        telos::TelosPatch dl_patch;
        telos::FuncDecl fba;
        fba.id = "fn:worker_ba";
        fba.name = "worker_ba";
        fba.export_c = true;
        fba.effects = telos::EffectBits::Lock;
        fba.ret_type = telos::TelosType{telos::TypeKind::Void};
        fba.body.push_back(telos::Stmt::make_with_lock(
            telos::Expr::make_var("m_b"), "gb",
            {telos::Stmt::make_with_lock(
                telos::Expr::make_var("m_a"), "ga",
                {telos::Stmt::make_deref_assign("gb", telos::Expr::make_i64(3)),
                 telos::Stmt::make_deref_assign("ga", telos::Expr::make_i64(4))})}));
        dl_patch.upsert_functions.push_back(std::move(fba));
        CHECK(write_text_file(deadlock_patch_path, telos::encode_patch_json(dl_patch)));

        const ProcResult fail_r = run_telos({
            "patch",
            "--base",
            safe_base_path.string(),
            "--patch",
            deadlock_patch_path.string(),
        });
        CHECK(fail_r.spawned);
        CHECK(fail_r.exit_code == 2);
        const auto fj = nlohmann::json::parse(fail_r.stdout_data, nullptr, false);
        CHECK(!fj.is_discarded() && fj["ok"] == false);
        bool saw_conc = false;
        for (const auto& d : fj["diagnostics"]) {
            if (d.contains("code") && d["code"] == "ConcurrencyViolation") {
                saw_conc = true;
            }
        }
        CHECK(saw_conc);

        const ProcResult ok_r = run_telos({
            "patch",
            "--base",
            safe_base_path.string(),
            "--patch",
            deadlock_patch_path.string(),
            "--no-strict-concurrency",
        });
        CHECK(ok_r.spawned);
        CHECK(ok_r.exit_code == 0);
        const auto oj = nlohmann::json::parse(ok_r.stdout_data, nullptr, false);
        CHECK(!oj.is_discarded() && oj["ok"] == true);
    }
}

// ============================================================================
// Test 13: Milestone 4 MCP — v0.5.3, strict_concurrency, Deadlock Reject &
//          2-Thread Fork-Join Parallel Slice Sum via ORC JIT
// ============================================================================

void test_mcp_m4_concurrency_verify_and_jit() {
    McpSession mcp;
    CHECK(mcp.start({"--allow-unkeyed"}, /*use_mcp_subcommand=*/true));

    // 13a. initialize -> serverInfo.version == "0.5.3"
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 1},
            {"method", "initialize"},
            {"params", {{"protocolVersion", "2024-11-05"}, {"clientInfo", {{"name", "m4-e2e"}}}}},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["serverInfo"]["version"] == "1.0.0");
        }
    }

    // 13b. tools/list -> 19 tools & strict_concurrency on telos_verify, telos_patch_and_verify,
    //      telos_mutate_audit; resources/list -> v1/v2/v3/v4/v5 schema display name
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 2},
            {"method", "tools/list"},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            const auto& tools = (*resp)["result"]["tools"];
            CHECK(tools.is_array() && tools.size() == 19);
            bool verify_has_sc = false;
            bool patch_has_sc = false;
            bool mutate_has_sc = false;
            for (const auto& t : tools) {
                const auto name = t["name"].get<std::string>();
                const auto& props = t["inputSchema"]["properties"];
                if (name == "telos_verify") {
                    verify_has_sc = props.contains("strict_concurrency");
                } else if (name == "telos_patch_and_verify") {
                    patch_has_sc = props.contains("strict_concurrency");
                } else if (name == "telos_mutate_audit") {
                    mutate_has_sc = props.contains("strict_concurrency");
                }
            }
            CHECK(verify_has_sc);
            CHECK(patch_has_sc);
            CHECK(mutate_has_sc);
        }

        const auto rlist = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 3},
            {"method", "resources/list"},
        });
        CHECK(rlist.has_value());
        if (rlist.has_value()) {
            bool found_v5_schema = false;
            for (const auto& res : (*rlist)["result"]["resources"]) {
                if (res["uri"] == "telos://schema" &&
                    res["name"] == "Telos IR v1/v2/v3/v4/v5 JSON Schema (telos.ir.v1)") {
                    found_v5_schema = true;
                }
            }
            CHECK(found_v5_schema);
        }
    }

    // 13c. telos_verify on inline AB/BA DeadlockCycle -> ok: false, ConcurrencyViolation,
    //      report.concurrency_violations >= 1
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 4},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_verify"},
                 {"arguments", {{"input", kDeadlockAbBaM4Sexpr}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            if (!inner.is_discarded()) {
                CHECK(inner["ok"] == false);
                CHECK(inner.contains("report") && inner["report"].contains("concurrency_violations"));
                if (inner.contains("report") && inner["report"].contains("concurrency_violations")) {
                    CHECK(inner["report"]["concurrency_violations"].get<size_t>() >= 1);
                }
                bool saw_conc = false;
                for (const auto& d : inner["diagnostics"]) {
                    if (d.contains("code") && d["code"] == "ConcurrencyViolation") {
                        saw_conc = true;
                    }
                }
                CHECK(saw_conc);
            }
        }
    }

    // 13d. telos_verify on same module with strict_concurrency: false -> ok: true,
    //      report.concurrency_violations >= 1
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 5},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_verify"},
                 {"arguments", {{"input", kDeadlockAbBaM4Sexpr}, {"strict_concurrency", false}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            if (!inner.is_discarded()) {
                CHECK(inner["ok"] == true);
                CHECK(inner.contains("report") && inner["report"].contains("concurrency_violations"));
                if (inner.contains("report") && inner["report"].contains("concurrency_violations")) {
                    CHECK(inner["report"]["concurrency_violations"].get<size_t>() >= 1);
                }
            }
        }
    }

    // 13d-2. telos_patch_and_verify rejects deadlock-introducing patch by default
    //        and accepts it with strict_concurrency: false
    {
        telos::TelosPatch dl_patch;
        telos::FuncDecl fba;
        fba.id = "fn:worker_ba";
        fba.name = "worker_ba";
        fba.export_c = true;
        fba.effects = telos::EffectBits::Lock;
        fba.ret_type = telos::TelosType{telos::TypeKind::Void};
        fba.body.push_back(telos::Stmt::make_with_lock(
            telos::Expr::make_var("m_b"), "gb",
            {telos::Stmt::make_with_lock(
                telos::Expr::make_var("m_a"), "ga",
                {telos::Stmt::make_deref_assign("gb", telos::Expr::make_i64(3)),
                 telos::Stmt::make_deref_assign("ga", telos::Expr::make_i64(4))})}));
        dl_patch.upsert_functions.push_back(std::move(fba));
        const auto dl_patch_obj = nlohmann::json::parse(telos::encode_patch_json(dl_patch));

        const auto fail_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 51},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_patch_and_verify"},
                 {"arguments", {{"base", kSafeLockOrderBaseM4Sexpr}, {"patch", dl_patch_obj}}},
             }},
        });
        CHECK(fail_resp.has_value());
        if (fail_resp.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*fail_resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            if (!inner.is_discarded()) {
                CHECK(inner["ok"] == false);
                bool saw_conc = false;
                for (const auto& d : inner["diagnostics"]) {
                    if (d.contains("code") && d["code"] == "ConcurrencyViolation") {
                        saw_conc = true;
                    }
                }
                CHECK(saw_conc);
            }
        }

        const auto ok_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 52},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_patch_and_verify"},
                 {"arguments",
                  {{"base", kSafeLockOrderBaseM4Sexpr},
                   {"patch", dl_patch_obj},
                   {"strict_concurrency", false}}},
             }},
        });
        CHECK(ok_resp.has_value());
        if (ok_resp.has_value()) {
            CHECK((*ok_resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*ok_resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            if (!inner.is_discarded()) {
                CHECK(inner["ok"] == true);
            }
        }
    }

    // 13e. telos_verify + telos_run_jit on 2-thread fork-join parallel slice<i32> sum
    //      (buf_alloc + 2 spawn + join returning 500500) -> ok: true, exit_value == 500500
    {
        const auto vresp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 6},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_verify"},
                 {"arguments", {{"input", kForkJoinSumM4Sexpr}}},
             }},
        });
        CHECK(vresp.has_value());
        if (vresp.has_value()) {
            CHECK((*vresp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*vresp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            if (!inner.is_discarded()) {
                if (inner["ok"] != true) {
                    std::cerr << "MCP fork_join verify failed: " << inner.dump(2) << "\n";
                }
                CHECK(inner["ok"] == true);
                CHECK(inner["report"]["concurrency_violations"] == 0);
            }
        }

        const auto jresp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 7},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_run_jit"},
                 {"arguments", {{"input", kForkJoinSumM4Sexpr}, {"fn", "run_parallel_sum"}}},
             }},
        });
        CHECK(jresp.has_value());
        if (jresp.has_value()) {
            CHECK((*jresp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*jresp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            if (!inner.is_discarded()) {
                CHECK(inner["ok"] == true);
                CHECK(inner["exit_value"] == 500500);
            }
        }

        // Framing health check confirming zero MCP --stdio corruption after multi-threaded JIT
        const auto ping = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 8},
            {"method", "ping"},
        });
        CHECK(ping.has_value() && (*ping)["id"] == 8 && (*ping).contains("result"));
    }

    CHECK(mcp.close_session() == 0);
}

// ============================================================================
// Test 14: Milestone 5a CLI `telos ws` Full Multi-Module Lifecycle
// ============================================================================

void test_cli_m5a_workspace_lifecycle() {
    TempDirGuard tmp("telos_e2e_ws_cli");
    const auto ws_dir = tmp.dir / "ws";

    // 14a. telos ws init
    {
        const ProcResult r = run_telos(
            {"ws", "init", "--dir", ws_dir.string(), "--name", "demo_ws", "--format", "sexpr"});
        if (r.exit_code != 0) {
            std::cerr << "ws init stderr: " << r.stderr_data << "\nstdout: " << r.stdout_data << "\n";
        }
        CHECK(r.spawned && r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded() && j["ok"] == true);
        CHECK(std::filesystem::is_regular_file(ws_dir / "telos.workspace.json"));
        CHECK(std::filesystem::is_regular_file(ws_dir / ".gitignore"));
    }

    // 14b. telos ws patch adding `math` + `app` modules
    const char* kMathSexpr = R"sexpr(
(module "math"
  (ir_version 5)
  (global "g:alpha_cnt" "g_alpha_cnt" (vis public) (atomic i64) (i64 0))
  (global "g:beta_cnt" "g_beta_cnt" (vis private) (atomic i64) (i64 0))
  (fn "fn:double_pos" (name "double_pos") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects pure)
    (requires (and (gt (var x) (i32 0)) (lt (var x) (i32 10000))))
    (ensures (eq (var result) (mul (var x) (i32 2))))
    (body (ret (add (var x) (var x)))))
  (fn "fn:scale_add" (name "scale_add") (export_c false) (vis public)
    (params (a i32) (b i32)) (ret i32) (effects pure)
    (requires (and (and (gt (var a) (i32 0)) (lt (var a) (i32 1000)))
                   (and (gte (var b) (i32 0)) (lt (var b) (i32 1000)))))
    (ensures (eq (var result) (add (var a) (var b))))
    (body (ret (add (var a) (var b)))))
  (fn "fn:alpha_read" (name "alpha_read") (export_c true) (vis public)
    (params) (ret i64) (effects lock)
    (body (ret (atomic_load acquire (var g_alpha_cnt)))))
  (fn "fn:alpha_inc" (name "alpha_inc") (export_c true) (vis public)
    (params) (ret i64) (effects lock)
    (body (ret (atomic_fetch_add acq_rel (var g_alpha_cnt) (i64 1)))))
  (fn "fn:beta_read" (name "beta_read") (export_c true) (vis public)
    (params) (ret i64) (effects lock)
    (body (ret (atomic_load acquire (var g_beta_cnt)))))
  (fn "fn:beta_inc" (name "beta_inc") (export_c true) (vis public)
    (params) (ret i64) (effects lock)
    (body (ret (atomic_fetch_add acq_rel (var g_beta_cnt) (i64 1))))))
)sexpr";

    const char* kAppSexpr = R"sexpr(
(module "app"
  (ir_version 5)
  (import "math" (as "m"))
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:compute" (name "compute") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects pure)
    (requires (and (gte (var x) (i32 1)) (lte (var x) (i32 100))))
    (ensures (gt (var result) (i32 0)))
    (body
      (let d i32 (call "m::fn:double_pos" (var x)))
      (let s i32 (call "m::fn:scale_add" (var x) (i32 1)))
      (ret (add (var d) (var s)))))
  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params) (ret i32) (effects ffi io)
    (body
      (let v i32 (call "m::fn:double_pos" (i32 21)))
      (if (eq (var v) (i32 42))
        (then
          (expr (call "extern:puts" (str_z "WS_OK_42")))
          (ret (i32 0)))
        (else (ret (i32 1))))))
  (test "test:compute_10" (target "fn:compute") (args (i32 10)) (expect (i32 31))))
)sexpr";

    {
        const auto seed_patch_path = tmp.dir / "seed_patch.json";
        const nlohmann::json seed_patch = {
            {"add_modules", nlohmann::json::array({kAppSexpr, kMathSexpr})},
        };
        CHECK(write_text_file(seed_patch_path, seed_patch.dump(2)));

        const ProcResult r = run_telos(
            {"ws", "patch", "--dir", ws_dir.string(), "--patch", seed_patch_path.string()});
        if (r.exit_code != 0) {
            std::cerr << "ws patch seed stderr: " << r.stderr_data << "\nstdout: " << r.stdout_data << "\n";
        }
        CHECK(r.spawned && r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded() && j["ok"] == true && j["committed"] == true);
        CHECK(std::filesystem::is_regular_file(ws_dir / "modules" / "math.telos"));
        CHECK(std::filesystem::is_regular_file(ws_dir / "modules" / "app.telos"));
    }

    // 14c. telos ws status
    {
        const ProcResult r = run_telos({"ws", "status", "--dir", ws_dir.string()});
        CHECK(r.spawned && r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded() && j["ok"] == true);
        CHECK(j["workspace_name"] == "demo_ws");
        CHECK(j["topological_order"].is_array() && j["topological_order"].size() == 2);
        if (j["topological_order"].size() == 2) {
            CHECK(j["topological_order"][0] == "math");
            CHECK(j["topological_order"][1] == "app");
        }
        CHECK(j["symbols"].is_array() && j["symbols"].size() >= 6);
        CHECK(j["graph_nodes"].get<size_t>() > 0);
        CHECK(j["graph_edges"].get<size_t>() > 0);
    }

    // 14d. telos ws verify
    {
        const ProcResult r = run_telos({"ws", "verify", "--dir", ws_dir.string()});
        CHECK(r.spawned && r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded() && j["ok"] == true);
    }

    // 14e. telos ws refactor rename across math -> app
    {
        const ProcResult r = run_telos({
            "ws", "refactor", "--dir", ws_dir.string(), "rename",
            "--module", "math", "--symbol", "fn:scale_add",
            "--new-id", "fn:combine_pos", "--new-name", "combine_pos",
        });
        if (r.exit_code != 0) {
            std::cerr << "ws refactor rename stderr: " << r.stderr_data << "\nstdout: " << r.stdout_data << "\n";
        }
        CHECK(r.spawned && r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded() && j["ok"] == true && j["committed"] == true);

        std::ifstream ifs(ws_dir / "modules" / "app.telos");
        std::string app_txt((std::istreambuf_iterator<char>(ifs)),
                            std::istreambuf_iterator<char>());
        CHECK(app_txt.find("m::fn:combine_pos") != std::string::npos);
        CHECK(app_txt.find("m::fn:scale_add") == std::string::npos);
    }

    // 14f. telos ws refactor cluster (advisory ModRef clustering)
    {
        const ProcResult r =
            run_telos({"ws", "refactor", "--dir", ws_dir.string(), "cluster", "--min-size", "2"});
        CHECK(r.spawned && r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded() && j["ok"] == true);
        CHECK(j["clusters"].is_array() && !j["clusters"].empty());
    }

    // 14g. telos ws test (multi-module ORC LLJIT)
    {
        const ProcResult r = run_telos({"ws", "test", "--dir", ws_dir.string(), "-O2"});
        if (r.exit_code != 0) {
            std::cerr << "ws test stderr: " << r.stderr_data << "\nstdout: " << r.stdout_data << "\n";
        }
        CHECK(r.spawned && r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded() && j["ok"] == true);
        CHECK(j["passed_tests"].get<size_t>() == 1);
        CHECK(j["failed_tests"].get<size_t>() == 0);
    }

    // 14h. telos ws build --emit-exe --emit-lib --emit-header + incremental .o cache verification!
    const auto exe_path = tmp.dir / "ws_demo_bin";
    const auto lib_path = tmp.dir / "libws_demo.a";
    const auto hdr_path = tmp.dir / "ws_demo.h";
    {
        // Build #1: cold cache -> compiled_modules == 2, cached_modules == 0
        const ProcResult b1 = run_telos({
            "ws", "build", "--dir", ws_dir.string(), "-O2",
            "--emit-exe", exe_path.string(),
            "--emit-lib", lib_path.string(),
            "--emit-header", hdr_path.string(),
        });
        if (b1.exit_code != 0) {
            std::cerr << "ws build #1 stderr: " << b1.stderr_data << "\nstdout: " << b1.stdout_data << "\n";
        }
        CHECK(b1.spawned && b1.exit_code == 0);
        const auto j1 = nlohmann::json::parse(b1.stdout_data, nullptr, false);
        CHECK(!j1.is_discarded() && j1["ok"] == true);
        if (!j1.is_discarded()) {
            CHECK(j1["compiled_modules"] == 2);
            CHECK(j1["cached_modules"] == 0);
        }
        CHECK(std::filesystem::is_regular_file(exe_path));
        CHECK(std::filesystem::is_regular_file(lib_path));
        CHECK(std::filesystem::is_regular_file(hdr_path));

        const ProcResult run1 = run_exec({exe_path.string()});
        CHECK(run1.spawned && run1.exit_code == 0);
        CHECK(run1.stdout_data == "WS_OK_42\n");

        // Build #2: fully cached -> compiled_modules == 0, cached_modules == 2
        const ProcResult b2 = run_telos({
            "ws", "build", "--dir", ws_dir.string(), "-O2",
            "--emit-exe", exe_path.string(),
        });
        CHECK(b2.spawned && b2.exit_code == 0);
        const auto j2 = nlohmann::json::parse(b2.stdout_data, nullptr, false);
        CHECK(!j2.is_discarded() && j2["ok"] == true);
        if (!j2.is_discarded()) {
            CHECK(j2["compiled_modules"] == 0);
            CHECK(j2["cached_modules"] == 2);
        }

        // Body-only patch to `app::fn:main` -> Build #3: compiled_modules == 1, cached_modules == 1!
        telos::FuncDecl new_main;
        new_main.id = "fn:main";
        new_main.name = "main";
        new_main.export_c = true;
        new_main.visibility = telos::Visibility::Public;
        new_main.visibility_explicit = true;
        new_main.ret_type = telos::TelosType{telos::TypeKind::I32};
        new_main.effects = telos::EffectBits::Ffi | telos::EffectBits::Io;
        new_main.body.push_back(telos::Stmt::Let{
            "v", telos::TelosType{telos::TypeKind::I32},
            telos::Expr::make_call("m::fn:double_pos", {telos::Expr::make_i32(21)})});
        new_main.body.push_back(telos::Stmt::If{
            telos::Expr::make_binary(telos::BinaryOp::Eq, telos::Expr::make_var("v"),
                                     telos::Expr::make_i32(42)),
            {
                telos::Stmt::ExprStmt{telos::Expr::make_call(
                    "extern:puts", {telos::Expr::make_str_z("WS_OK_V2")})},
                telos::Stmt::Return{telos::Expr::make_i32(0)},
            },
            {telos::Stmt::Return{telos::Expr::make_i32(1)}},
        });
        telos::TelosPatch app_tp;
        app_tp.upsert_functions.push_back(std::move(new_main));
        const nlohmann::json body_patch = {
            {"module_patches", {{"app", nlohmann::json::parse(telos::encode_patch_json(app_tp))}}},
        };
        const auto body_patch_path = tmp.dir / "body_patch.json";
        CHECK(write_text_file(body_patch_path, body_patch.dump(2)));

        const ProcResult pr = run_telos(
            {"ws", "patch", "--dir", ws_dir.string(), "--patch", body_patch_path.string()});
        CHECK(pr.spawned && pr.exit_code == 0);

        const ProcResult b3 = run_telos({
            "ws", "build", "--dir", ws_dir.string(), "-O2",
            "--emit-exe", exe_path.string(),
        });
        CHECK(b3.spawned && b3.exit_code == 0);
        const auto j3 = nlohmann::json::parse(b3.stdout_data, nullptr, false);
        CHECK(!j3.is_discarded() && j3["ok"] == true);
        CHECK(j3["compiled_modules"] == 1);
        CHECK(j3["cached_modules"] == 1);

        const ProcResult run2 = run_exec({exe_path.string()});
        CHECK(run2.spawned && run2.exit_code == 0);
        CHECK(run2.stdout_data == "WS_OK_V2\n");

        // Upstream pure-to-pure body edit on `math::fn:double_pos` (same interface_sha256 AND
        // still in pure_terminating_fn_ids) -> Build #4: ONLY math recompiles (1/1)!
        const auto get_math_iface_hash = [&]() -> std::string {
            const ProcResult st = run_telos({"ws", "status", "--dir", ws_dir.string()});
            if (!st.spawned || st.exit_code != 0) return {};
            const auto sj = nlohmann::json::parse(st.stdout_data, nullptr, false);
            if (sj.is_discarded() || !sj.contains("module_interface_hashes") ||
                !sj["module_interface_hashes"].contains("math")) {
                return {};
            }
            return sj["module_interface_hashes"]["math"].get<std::string>();
        };
        const std::string math_iface_before = get_math_iface_hash();
        CHECK(!math_iface_before.empty());

        telos::FuncDecl math_pure_v2;
        math_pure_v2.id = "fn:double_pos";
        math_pure_v2.name = "double_pos";
        math_pure_v2.export_c = true;
        math_pure_v2.visibility = telos::Visibility::Public;
        math_pure_v2.visibility_explicit = true;
        math_pure_v2.params = {{"x", telos::TelosType{telos::TypeKind::I32}}};
        math_pure_v2.ret_type = telos::TelosType{telos::TypeKind::I32};
        math_pure_v2.effects = telos::EffectBits::Pure;
        math_pure_v2.requires_exprs.push_back(telos::Expr::make_binary(
            telos::BinaryOp::And,
            telos::Expr::make_binary(telos::BinaryOp::Gt, telos::Expr::make_var("x"),
                                     telos::Expr::make_i32(0)),
            telos::Expr::make_binary(telos::BinaryOp::Lt, telos::Expr::make_var("x"),
                                     telos::Expr::make_i32(10000))));
        math_pure_v2.ensures_exprs.push_back(telos::Expr::make_binary(
            telos::BinaryOp::Eq, telos::Expr::make_var("result"),
            telos::Expr::make_binary(telos::BinaryOp::Mul, telos::Expr::make_var("x"),
                                     telos::Expr::make_i32(2))));
        math_pure_v2.body.push_back(telos::Stmt::Return{telos::Expr::make_binary(
            telos::BinaryOp::Mul, telos::Expr::make_var("x"), telos::Expr::make_i32(2))});
        {
            telos::TelosPatch mp;
            mp.upsert_functions.push_back(math_pure_v2);
            const nlohmann::json wp = {
                {"module_patches", {{"math", nlohmann::json::parse(telos::encode_patch_json(mp))}}},
            };
            const auto wp_path = tmp.dir / "math_pure_body_patch.json";
            CHECK(write_text_file(wp_path, wp.dump(2)));
            const ProcResult mpr = run_telos(
                {"ws", "patch", "--dir", ws_dir.string(), "--patch", wp_path.string()});
            CHECK(mpr.spawned && mpr.exit_code == 0);
            CHECK(get_math_iface_hash() == math_iface_before);

            const ProcResult b4 = run_telos({
                "ws", "build", "--dir", ws_dir.string(), "-O2",
                "--emit-exe", exe_path.string(),
            });
            CHECK(b4.spawned && b4.exit_code == 0);
            const auto j4 = nlohmann::json::parse(b4.stdout_data, nullptr, false);
            CHECK(!j4.is_discarded() && j4["ok"] == true);
            CHECK(j4["compiled_modules"] == 1);
            CHECK(j4["cached_modules"] == 1);
        }

        // Upstream pure-to-extern body edit on `math::fn:double_pos` (identical interface_sha256,
        // but calling a Pure C `extern:abs` removes it from pure_terminating_fn_ids!)
        // -> Build #5 MUST invalidate & recompile BOTH math AND downstream app (2/0)!
        {
            telos::ExternFuncDecl ext_abs;
            ext_abs.id = "extern:abs";
            ext_abs.c_name = "abs";
            ext_abs.params = {{"n", telos::TelosType{telos::TypeKind::I32}}};
            ext_abs.ret_type = telos::TelosType{telos::TypeKind::I32};
            ext_abs.effects = telos::EffectBits::Pure;
            ext_abs.requires_exprs.push_back(telos::Expr::make_binary(
                telos::BinaryOp::Gte, telos::Expr::make_var("n"), telos::Expr::make_i32(0)));
            ext_abs.ensures_exprs.push_back(telos::Expr::make_binary(
                telos::BinaryOp::Eq, telos::Expr::make_var("result"), telos::Expr::make_var("n")));

            telos::FuncDecl math_ext_v3 = math_pure_v2;
            math_ext_v3.body.clear();
            math_ext_v3.body.push_back(telos::Stmt::Let{
                "ax", telos::TelosType{telos::TypeKind::I32},
                telos::Expr::make_call("extern:abs", {telos::Expr::make_var("x")})});
            math_ext_v3.body.push_back(telos::Stmt::Return{telos::Expr::make_binary(
                telos::BinaryOp::Add, telos::Expr::make_var("ax"), telos::Expr::make_var("ax"))});

            telos::TelosPatch mp;
            mp.upsert_externs.push_back(std::move(ext_abs));
            mp.upsert_functions.push_back(std::move(math_ext_v3));
            const nlohmann::json wp = {
                {"module_patches", {{"math", nlohmann::json::parse(telos::encode_patch_json(mp))}}},
            };
            const auto wp_path = tmp.dir / "math_extern_body_patch.json";
            CHECK(write_text_file(wp_path, wp.dump(2)));
            const ProcResult mpr = run_telos(
                {"ws", "patch", "--dir", ws_dir.string(), "--patch", wp_path.string()});
            CHECK(mpr.spawned && mpr.exit_code == 0);
            CHECK(get_math_iface_hash() == math_iface_before);

            const ProcResult b5 = run_telos({
                "ws", "build", "--dir", ws_dir.string(), "-O2",
                "--emit-exe", exe_path.string(),
            });
            CHECK(b5.spawned && b5.exit_code == 0);
            const auto j5 = nlohmann::json::parse(b5.stdout_data, nullptr, false);
            CHECK(!j5.is_discarded() && j5["ok"] == true);
            CHECK(j5["compiled_modules"] == 2);
            CHECK(j5["cached_modules"] == 0);

            const ProcResult run3 = run_exec({exe_path.string()});
            CHECK(run3.spawned && run3.exit_code == 0);
            CHECK(run3.stdout_data == "WS_OK_V2\n");
        }
    }

    // 14i. Delete .telos_ws/ completely -> telos ws sync reports rebuilt_store=true & synced_modules
    //      -> telos ws verify passes! Plus dry-run patch, failing patch exit 2 rollback, & empty-arg guards.
    {
        std::error_code ec;
        std::filesystem::remove_all(ws_dir / ".telos_ws", ec);
        CHECK(!std::filesystem::exists(ws_dir / ".telos_ws"));

        const ProcResult sr = run_telos({"ws", "sync", "--dir", ws_dir.string()});
        CHECK(sr.spawned && sr.exit_code == 0);
        const auto sj = nlohmann::json::parse(sr.stdout_data, nullptr, false);
        CHECK(!sj.is_discarded() && sj["ok"] == true);
        if (!sj.is_discarded()) {
            CHECK(sj["rebuilt_store"] == true);
            CHECK(sj["synced_modules"].is_array() && sj["synced_modules"].size() == 2);
        }

        const ProcResult vr = run_telos({"ws", "verify", "--dir", ws_dir.string()});
        CHECK(vr.spawned && vr.exit_code == 0);
        const auto vj = nlohmann::json::parse(vr.stdout_data, nullptr, false);
        CHECK(!vj.is_discarded() && vj["ok"] == true);

        // Dry-run patch leaves disk & epoch unchanged
        const auto dry_patch_path = tmp.dir / "dry_patch.json";
        const char* kExtraMod = R"sexpr(
(module "extra_dry"
  (ir_version 5)
  (fn "fn:id1" (name "id1") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects pure)
    (body (ret (var x)))))
)sexpr";
        CHECK(write_text_file(
            dry_patch_path,
            nlohmann::json{{"add_modules", nlohmann::json::array({kExtraMod})}}.dump(2)));
        const ProcResult dr = run_telos(
            {"ws", "patch", "--dir", ws_dir.string(), "--patch", dry_patch_path.string(), "--dry-run"});
        CHECK(dr.spawned && dr.exit_code == 0);
        const auto dj = nlohmann::json::parse(dr.stdout_data, nullptr, false);
        CHECK(!dj.is_discarded() && dj["ok"] == true && dj["dry_run"] == true &&
              dj["committed"] == false);
        CHECK(!std::filesystem::exists(ws_dir / "modules" / "extra_dry.telos"));

        // Failing patch exits with code 2 & rolls back cleanly
        const auto bad_patch_path = tmp.dir / "bad_patch.json";
        const char* kBadMod = R"sexpr(
(module "bad_cli"
  (ir_version 5)
  (fn "fn:bad" (name "bad") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects pure)
    (requires (gt (var x) (i32 0)))
    (ensures (lt (var result) (i32 0)))
    (body (ret (var x)))))
)sexpr";
        CHECK(write_text_file(
            bad_patch_path,
            nlohmann::json{{"add_modules", nlohmann::json::array({kBadMod})}}.dump(2)));
        const ProcResult fr = run_telos(
            {"ws", "patch", "--dir", ws_dir.string(), "--patch", bad_patch_path.string()});
        CHECK(fr.spawned && fr.exit_code == 2);
        const auto fj = nlohmann::json::parse(fr.stdout_data, nullptr, false);
        CHECK(!fj.is_discarded() && fj["ok"] == false && fj["committed"] == false);
        CHECK(!std::filesystem::exists(ws_dir / "modules" / "bad_cli.telos"));

        // Fail-closed rejection of empty --dir "" and empty --emit-exe ""
        const ProcResult empty_dir_st = run_telos({"ws", "status", "--dir", ""});
        CHECK(empty_dir_st.spawned && empty_dir_st.exit_code == 1);
        const ProcResult empty_dir_init = run_telos({"ws", "init", "--dir", ""});
        CHECK(empty_dir_init.spawned && empty_dir_init.exit_code == 1);
        const ProcResult empty_exe =
            run_telos({"ws", "build", "--dir", ws_dir.string(), "--emit-exe", ""});
        CHECK(empty_exe.spawned && empty_exe.exit_code == 1);
    }
}

// ============================================================================
// Test 15: Milestone 5a Persistent --stdio MCP 15-Tool Warm Workspace Loop
// ============================================================================

void test_mcp_m5a_fifteen_tools_warm_workspace_loop() {
    TempDirGuard tmp("telos_e2e_ws_mcp");
    const auto ws_dir = tmp.dir / "ws";

    // Seed empty workspace via CLI init
    {
        const ProcResult r = run_telos(
            {"ws", "init", "--dir", ws_dir.string(), "--name", "mcp_ws", "--format", "sexpr"});
        CHECK(r.spawned && r.exit_code == 0);
    }

    McpSession mcp;
    CHECK(mcp.start({"--allow-unkeyed"}, /*use_mcp_subcommand=*/true));

    // 15a. initialize -> version 0.5.3
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 1},
            {"method", "initialize"},
            {"params", {{"protocolVersion", "2024-11-05"}, {"clientInfo", {{"name", "m5a-e2e"}}}}},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["serverInfo"]["version"] == "1.0.0");
        }
    }

    // 15b. tools/list -> exactly 19 tools (10 existing + 7 telos_ws_* + telos_explain_contracts + telos_synth_invariants)
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 2},
            {"method", "tools/list"},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            const auto& tools = (*resp)["result"]["tools"];
            CHECK(tools.is_array() && tools.size() == 19);
            std::vector<std::string> names;
            for (const auto& t : tools) {
                names.push_back(t["name"].get<std::string>());
            }
            for (const char* expected : {
                     "telos_get_schema",
                     "telos_convert_format",
                     "telos_verify",
                     "telos_patch_and_verify",
                     "telos_run_jit",
                     "telos_build_native",
                     "telos_inspect_graph",
                     "telos_run_tests",
                     "telos_synth_tests",
                     "telos_mutate_audit",
                     "telos_ws_status",
                     "telos_ws_verify",
                     "telos_ws_patch",
                     "telos_ws_build",
                     "telos_ws_refactor",
                     "telos_ws_run",
                     "telos_ws_lock",
                     "telos_explain_contracts",
                     "telos_synth_invariants",
                 }) {
                CHECK(std::find(names.begin(), names.end(), expected) != names.end());
            }
        }
    }

    // 15c. resources/read telos://schema & telos://sexpr-grammar advertise v0.5
    {
        const auto sresp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 3},
            {"method", "resources/read"},
            {"params", {{"uri", "telos://schema"}}},
        });
        CHECK(sresp.has_value());
        if (sresp.has_value()) {
            const auto sj = nlohmann::json::parse(
                (*sresp)["result"]["contents"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!sj.is_discarded());
            bool has_v5 = false;
            if (!sj.is_discarded() && sj["properties"]["ir_version"]["enum"].is_array()) {
                for (const auto& v : sj["properties"]["ir_version"]["enum"]) {
                    if (v == 5) has_v5 = true;
                }
            }
            CHECK(has_v5);
            CHECK(sj["properties"].contains("imports"));
            CHECK(sj["$defs"].contains("ImportDecl"));
            CHECK(sj["$defs"].contains("Visibility"));
            CHECK(sj["$defs"].contains("TelosPatch"));
            CHECK(sj["$defs"]["TelosPatch"]["properties"].contains("upsert_imports"));
        }

        const auto gresp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 4},
            {"method", "resources/read"},
            {"params", {{"uri", "telos://sexpr-grammar"}}},
        });
        CHECK(gresp.has_value());
        if (gresp.has_value()) {
            const std::string gtxt = (*gresp)["result"]["contents"][0]["text"].get<std::string>();
            CHECK(gtxt.find("v0.6") != std::string::npos);
            CHECK(gtxt.find("(import") != std::string::npos);
            CHECK(gtxt.find("(vis") != std::string::npos);
            CHECK(gtxt.find("::") != std::string::npos);
        }
    }

    // 15d. telos_ws_status on empty workspace -> epoch 0
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 5},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_status"},
                 {"arguments", {{"workspace_dir", ws_dir.string()}}},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            CHECK((*resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == true);
            CHECK(inner["epoch"] == 0);
        }
    }

    // 15e. Failing telos_ws_patch -> rollback verified (epoch remains 0)
    {
        const char* kBadMod = R"sexpr(
(module "broken"
  (ir_version 5)
  (fn "fn:bad" (name "bad") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects pure)
    (requires (gt (var x) (i32 0)))
    (ensures (lt (var result) (i32 0)))
    (body (ret (var x)))))
)sexpr";
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 6},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_patch"},
                 {"arguments",
                  {
                      {"workspace_dir", ws_dir.string()},
                      {"patch", {{"add_modules", nlohmann::json::array({kBadMod})}}},
                  }},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == false && inner["committed"] == false);
            CHECK(inner["diagnostics"].is_array() && !inner["diagnostics"].empty());
        }

        const auto st = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 7},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_status"},
                 {"arguments", {{"workspace_dir", ws_dir.string()}}},
             }},
        });
        CHECK(st.has_value());
        if (st.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*st)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["epoch"] == 0);
            CHECK(inner["topological_order"].empty());
        }
    }

    // 15f. Valid telos_ws_patch adding `lib` + `runner` -> committed
    {
        const char* kLibMod = R"sexpr(
(module "lib"
  (ir_version 5)
  (global "g:c1" "g_c1" (vis public) (atomic i64) (i64 0))
  (global "g:c2" "g_c2" (vis private) (atomic i64) (i64 0))
  (fn "fn:pipeline" (name "pipeline") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects pure)
    (requires (and (gte (var x) (i32 1)) (lte (var x) (i32 100))))
    (ensures (gt (var result) (i32 0)))
    (body
      (let a i32 (add (var x) (i32 2)))
      (let b i32 (mul (var a) (i32 3)))
      (let c i32 (add (var b) (i32 1)))
      (ret (var c))))
  (fn "fn:transform" (name "transform") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects pure)
    (body
      (let a i32 (add (var x) (i32 2)))
      (let b i32 (mul (var a) (i32 3)))
      (let c i32 (add (var b) (i32 1)))
      (ret (var c))))
  (fn "fn:c1_get" (name "c1_get") (export_c true) (vis public)
    (params) (ret i64) (effects lock)
    (body (ret (atomic_load acquire (var g_c1)))))
  (fn "fn:c1_inc" (name "c1_inc") (export_c true) (vis public)
    (params) (ret i64) (effects lock)
    (body (ret (atomic_fetch_add acq_rel (var g_c1) (i64 1)))))
  (fn "fn:c2_get" (name "c2_get") (export_c true) (vis public)
    (params) (ret i64) (effects lock)
    (body (ret (atomic_load acquire (var g_c2)))))
  (fn "fn:c2_inc" (name "c2_inc") (export_c true) (vis public)
    (params) (ret i64) (effects lock)
    (body (ret (atomic_fetch_add acq_rel (var g_c2) (i64 1))))))
)sexpr";

        const char* kRunnerMod = R"sexpr(
(module "runner"
  (ir_version 5)
  (import "lib" (as "l"))
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:run_check" (name "run_check") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects ffi io)
    (requires (and (gte (var x) (i32 1)) (lte (var x) (i32 100))))
    (ensures (gt (var result) (i32 0)))
    (body
      (expr (call "extern:puts" (str_z "TEST_STDOUT_CAPTURED")))
      (ret (call "l::fn:pipeline" (var x)))))
  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params) (ret i32) (effects ffi io)
    (body
      (let r i32 (call "l::fn:pipeline" (i32 5)))
      (if (eq (var r) (i32 22))
        (then
          (expr (call "extern:puts" (str_z "MCP_WS_RUN")))
          (ret (i32 0)))
        (else (ret (i32 1))))))
  (test "test:run_check_5" (target "fn:run_check") (args (i32 5)) (expect (i32 22))))
)sexpr";

        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 8},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_patch"},
                 {"arguments",
                  {
                      {"workspace_dir", ws_dir.string()},
                      {"patch", {{"add_modules", nlohmann::json::array({kLibMod, kRunnerMod})}}},
                  }},
             }},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            if (inner.is_discarded() || inner["ok"] != true) {
                std::cerr << "MCP telos_ws_patch valid failed: " << inner.dump(2) << "\n";
            }
            CHECK(!inner.is_discarded() && inner["ok"] == true && inner["committed"] == true);
        }
    }

    // 15g. telos_ws_verify twice -> confirm warm proof cache hit on second call!
    {
        const auto v1 = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 9},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_verify"},
                 {"arguments", {{"workspace_dir", ws_dir.string()}}},
             }},
        });
        CHECK(v1.has_value());
        if (v1.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*v1)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == true);
        }

        const auto v2 = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 10},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_verify"},
                 {"arguments", {{"workspace_dir", ws_dir.string()}}},
             }},
        });
        CHECK(v2.has_value());
        if (v2.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*v2)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == true);
            CHECK(inner["proof_cache_hits"].get<size_t>() >= 1);
            CHECK(inner["proof_cache_misses"].get<size_t>() == 0);
        }
    }

    // 15h. telos_ws_refactor (extract_function + modref_cluster)
    {
        const auto ext = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 11},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_refactor"},
                 {"arguments",
                  {
                      {"workspace_dir", ws_dir.string()},
                      {"op", "extract_function"},
                      {"module_name", "lib"},
                      {"fn_id", "fn:transform"},
                      {"stmt_start", 1},
                      {"stmt_end", 3},
                      {"new_fn_id", "fn:scale_step"},
                      {"new_fn_name", "scale_step"},
                  }},
             }},
        });
        CHECK(ext.has_value());
        if (ext.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*ext)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            if (inner.is_discarded() || inner["ok"] != true) {
                std::cerr << "MCP extract_function failed: " << inner.dump(2) << "\n";
            }
            CHECK(!inner.is_discarded() && inner["ok"] == true && inner["committed"] == true);
        }

        const auto cl = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 12},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_refactor"},
                 {"arguments",
                  {
                      {"workspace_dir", ws_dir.string()},
                      {"op", "modref_cluster"},
                      {"min_cluster_size", 2},
                  }},
             }},
        });
        CHECK(cl.has_value());
        if (cl.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*cl)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == true);
            CHECK(inner["clusters"].is_array() && !inner["clusters"].empty());
        }
    }

    // 15i. telos_ws_build (run_tests: true + emit_exe) with captured stdout & zero JSON-RPC corruption!
    {
        const auto out_exe = tmp.dir / "mcp_ws_exe";
        const auto bresp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 13},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_build"},
                 {"arguments",
                  {
                      {"workspace_dir", ws_dir.string()},
                      {"opt_level", "O2"},
                      {"emit_exe", out_exe.string()},
                      {"run_tests", true},
                  }},
             }},
        });
        CHECK(bresp.has_value());
        if (bresp.has_value()) {
            CHECK((*bresp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*bresp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            if (inner.is_discarded() || inner["ok"] != true) {
                std::cerr << "MCP telos_ws_build failed: " << inner.dump(2) << "\n";
            }
            CHECK(!inner.is_discarded() && inner["ok"] == true);
            CHECK(inner["test_result"]["passed_tests"] == 1);
            CHECK(inner["test_result"]["failed_tests"] == 0);
            CHECK(inner["stdout"].get<std::string>().find("TEST_STDOUT_CAPTURED") != std::string::npos);
            CHECK(std::filesystem::is_regular_file(out_exe));

            const ProcResult exec_res = run_exec({out_exe.string()});
            CHECK(exec_res.spawned && exec_res.exit_code == 0);
            CHECK(exec_res.stdout_data == "MCP_WS_RUN\n");
        }

        // Follow-up ping proves JSON-RPC framing stayed 100% clean!
        const auto ping = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 14},
            {"method", "ping"},
        });
        CHECK(ping.has_value() && (*ping)["id"] == 14 && (*ping).contains("result"));
    }

    // 15j. Stage 2 hardening: warm MCP recovery after external .telos_ws/ wipe + CLI rebuild
    //      (store inode change!) + external Git edit, plus deeply-nested patch & empty emit_exe guards.
    {
        // Capture old source hash of `lib`
        std::string old_lib_hash;
        {
            const auto st0 = mcp.rpc_call({
                {"jsonrpc", "2.0"},
                {"id", 15},
                {"method", "tools/call"},
                {"params",
                 {{"name", "telos_ws_status"}, {"arguments", {{"workspace_dir", ws_dir.string()}}}}},
            });
            CHECK(st0.has_value());
            if (st0.has_value()) {
                const auto inner = nlohmann::json::parse(
                    (*st0)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
                if (!inner.is_discarded() && inner["module_source_hashes"].contains("lib")) {
                    old_lib_hash = inner["module_source_hashes"]["lib"].get<std::string>();
                }
            }
        }
        CHECK(!old_lib_hash.empty());

        // Externally edit modules/lib.telos (Git edit) AND wipe + CLI-rebuild .telos_ws/ (new inode!)
        {
            std::ifstream ifs(ws_dir / "modules" / "lib.telos", std::ios::binary);
            std::string lib_src((std::istreambuf_iterator<char>(ifs)),
                                std::istreambuf_iterator<char>());
            lib_src = "; external git comment edit\n" + lib_src;
            CHECK(write_text_file(ws_dir / "modules" / "lib.telos", lib_src));

            std::error_code ec;
            std::filesystem::remove_all(ws_dir / ".telos_ws", ec);
            CHECK(!std::filesystem::exists(ws_dir / ".telos_ws"));

            const ProcResult cli_sync = run_telos({"ws", "sync", "--dir", ws_dir.string()});
            CHECK(cli_sync.spawned && cli_sync.exit_code == 0);
        }

        // Same warm MCP session MUST detect the changed l3kvg inode, re-open cleanly, and reflect new hash!
        {
            const auto st1 = mcp.rpc_call({
                {"jsonrpc", "2.0"},
                {"id", 16},
                {"method", "tools/call"},
                {"params",
                 {{"name", "telos_ws_status"}, {"arguments", {{"workspace_dir", ws_dir.string()}}}}},
            });
            CHECK(st1.has_value());
            if (st1.has_value()) {
                CHECK((*st1)["result"]["isError"] == false);
                const auto inner = nlohmann::json::parse(
                    (*st1)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
                CHECK(!inner.is_discarded() && inner["ok"] == true);
                if (!inner.is_discarded() && inner["module_source_hashes"].contains("lib")) {
                    CHECK(inner["module_source_hashes"]["lib"].get<std::string>() != old_lib_hash);
                }
            }

            const auto v_after = mcp.rpc_call({
                {"jsonrpc", "2.0"},
                {"id", 17},
                {"method", "tools/call"},
                {"params",
                 {{"name", "telos_ws_verify"}, {"arguments", {{"workspace_dir", ws_dir.string()}}}}},
            });
            CHECK(v_after.has_value());
            if (v_after.has_value()) {
                const auto inner = nlohmann::json::parse(
                    (*v_after)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
                CHECK(!inner.is_discarded() && inner["ok"] == true);
            }
        }

        // Fail-closed rejection of deeply nested stringified "patch" (1000 nested brackets)
        {
            std::string deep_patch(1000, '[');
            deep_patch.append(1000, ']');
            const auto resp = mcp.rpc_call({
                {"jsonrpc", "2.0"},
                {"id", 18},
                {"method", "tools/call"},
                {"params",
                 {
                     {"name", "telos_ws_patch"},
                     {"arguments",
                      {{"workspace_dir", ws_dir.string()}, {"patch", deep_patch}}},
                 }},
            });
            CHECK(resp.has_value());
            if (resp.has_value()) {
                CHECK((*resp)["result"]["isError"] == true);
                const auto inner = nlohmann::json::parse(
                    (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
                CHECK(!inner.is_discarded() && inner["ok"] == false);
                if (!inner.is_discarded()) {
                    CHECK(inner["error"].get<std::string>().find("nesting") != std::string::npos);
                }
            }
        }

        // Fail-closed rejection of empty emit_exe: "" in telos_ws_build
        {
            const auto resp = mcp.rpc_call({
                {"jsonrpc", "2.0"},
                {"id", 19},
                {"method", "tools/call"},
                {"params",
                 {
                     {"name", "telos_ws_build"},
                     {"arguments", {{"workspace_dir", ws_dir.string()}, {"emit_exe", ""}}},
                 }},
            });
            CHECK(resp.has_value());
            if (resp.has_value()) {
                CHECK((*resp)["result"]["isError"] == true);
                const auto inner = nlohmann::json::parse(
                    (*resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
                CHECK(!inner.is_discarded() && inner["ok"] == false);
            }
        }
    }

    CHECK(mcp.close_session() == 0);
}

// ============================================================================
// Test 16: Milestone 5a Portable Antigravity Plugin Integrity
// ============================================================================

void test_m5a_antigravity_plugin_integrity() {
    const std::filesystem::path repo_root(TELOS_SOURCE_DIR);
    const std::filesystem::path plugin_root = repo_root / "plugin" / "telos";

    auto read_all = [](const std::filesystem::path& p) -> std::optional<std::string> {
        std::ifstream ifs(p, std::ios::binary);
        if (!ifs) return std::nullopt;
        return std::string((std::istreambuf_iterator<char>(ifs)),
                           std::istreambuf_iterator<char>());
    };

    // 16a. plugin/telos/plugin.json
    {
        const auto txt = read_all(plugin_root / "plugin.json");
        CHECK(txt.has_value());
        if (txt.has_value()) {
            const auto j = nlohmann::json::parse(*txt, nullptr, false);
            CHECK(!j.is_discarded() && j.is_object());
            CHECK(j["name"] == "telos");
            CHECK(j["author"].is_string() && !j["author"].get<std::string>().empty());
            CHECK(j["repository"].is_string() && !j["repository"].get<std::string>().empty());
        }
    }

    // 16b. plugin/telos/mcp_config.json
    {
        const auto txt = read_all(plugin_root / "mcp_config.json");
        CHECK(txt.has_value());
        if (txt.has_value()) {
            const auto j = nlohmann::json::parse(*txt, nullptr, false);
            CHECK(!j.is_discarded() && j.is_object());
            CHECK(j.contains("mcpServers") && j["mcpServers"].contains("telos"));
            const auto& srv = j["mcpServers"]["telos"];
            CHECK(srv["command"] == "telos");
            CHECK(srv["args"] == nlohmann::json::array({"mcp", "--stdio", "--allow-unkeyed"}));
        }
    }

    // 16c. plugin/telos/rules/AGENTS.md
    {
        const auto txt = read_all(plugin_root / "rules" / "AGENTS.md");
        CHECK(txt.has_value() && !txt->empty());
        if (txt.has_value()) {
            CHECK(txt->find(".telos_ws/") != std::string::npos);
            CHECK(txt->find("telos_ws_patch") != std::string::npos);
        }
    }

    // 16d. All 5 SKILL.md files with valid YAML frontmatter (name: + description:)
    for (const char* skill_name : {
             "telos-spec-first",
             "telos-repair-loop",
             "telos-completeness-gate",
             "telos-workspace-refactor",
             "telos-cpp-migration",
         }) {
        const auto skill_path = plugin_root / "skills" / skill_name / "SKILL.md";
        const auto txt = read_all(skill_path);
        CHECK(txt.has_value());
        if (txt.has_value()) {
            CHECK(txt->rfind("---\n", 0) == 0);
            const size_t close_pos = txt->find("\n---\n", 4);
            CHECK(close_pos != std::string::npos);
            if (close_pos != std::string::npos) {
                const std::string fm = txt->substr(4, close_pos - 4);
                CHECK(fm.find(std::string("name: ") + skill_name) != std::string::npos);
                CHECK(fm.find("description:") != std::string::npos);
            }
            if (std::string_view(skill_name) == "telos-cpp-migration") {
                CHECK(txt->find("insight_extract_abi_layout") != std::string::npos);
                CHECK(txt->find("insight_plan_migration_order") != std::string::npos);
                CHECK(txt->find("insight_lift_to_telos_ir") != std::string::npos);
                CHECK(txt->find("insight_emit_strangler_shim") != std::string::npos);
                CHECK(txt->find("LegacyOrigin") != std::string::npos);
                CHECK(txt->find("TelosMacros.cmake") != std::string::npos);
            }
        }
    }

    // 16d-2. cmake/TelosMacros.cmake exists and defines telos_add_library, telos_add_executable & DEPFILE
    {
        const auto macros_path = repo_root / "cmake" / "TelosMacros.cmake";
        const auto txt = read_all(macros_path);
        CHECK(txt.has_value());
        if (txt.has_value()) {
            CHECK(txt->find("telos_add_library") != std::string::npos);
            CHECK(txt->find("telos_add_executable") != std::string::npos);
            CHECK(txt->find("DEPFILE") != std::string::npos);
        }
    }

    // 16e. plugin/install.sh exists, executable, passes `bash -n`, and works safely in temp HOME
    {
        const auto install_sh = repo_root / "plugin" / "install.sh";
        CHECK(std::filesystem::is_regular_file(install_sh));
        std::error_code ec;
        const auto perms = std::filesystem::status(install_sh, ec).permissions();
        CHECK(!ec && (perms & std::filesystem::perms::owner_exec) != std::filesystem::perms::none);
        const ProcResult syntax_chk = run_exec({"/bin/bash", "-n", install_sh.string()});
        CHECK(syntax_chk.spawned && syntax_chk.exit_code == 0);

        TempDirGuard fake_home("telos_e2e_plugin_home");
        const std::vector<std::pair<std::string, std::string>> env = {
            {"HOME", fake_home.dir.string()},
        };

        // Install into isolated fake HOME
        const ProcResult inst = run_exec({install_sh.string()}, {}, true, env);
        if (inst.exit_code != 0) {
            std::cerr << "install.sh stderr: " << inst.stderr_data << "\n";
        }
        CHECK(inst.spawned && inst.exit_code == 0);

        const auto installed_plugin = fake_home.dir / ".gemini" / "config" / "plugins" / "telos";
        const auto installed_bin = fake_home.dir / ".local" / "bin" / "telos";
        CHECK(std::filesystem::is_symlink(installed_plugin));
        CHECK(std::filesystem::is_symlink(installed_bin));
        CHECK(std::filesystem::weakly_canonical(installed_plugin) ==
              std::filesystem::weakly_canonical(plugin_root));
        CHECK(std::filesystem::weakly_canonical(installed_bin) ==
              std::filesystem::weakly_canonical(repo_root / "build" / "telos"));

        // Reject unexpected extra arguments with --uninstall
        const ProcResult bad_uninst =
            run_exec({install_sh.string(), "--uninstall", "extra_arg"}, {}, true, env);
        CHECK(bad_uninst.spawned && bad_uninst.exit_code == 1);
        CHECK(std::filesystem::is_symlink(installed_plugin));

        // Uninstall removes both owned symlinks cleanly
        const ProcResult uninst = run_exec({install_sh.string(), "--uninstall"}, {}, true, env);
        CHECK(uninst.spawned && uninst.exit_code == 0);
        CHECK(!std::filesystem::exists(installed_plugin) &&
              !std::filesystem::is_symlink(installed_plugin));
        CHECK(!std::filesystem::exists(installed_bin) &&
              !std::filesystem::is_symlink(installed_bin));

        // --uninstall MUST refuse to remove a foreign symlink pointing elsewhere!
        const auto foreign_target = fake_home.dir / "foreign_plugin";
        std::filesystem::create_directories(foreign_target, ec);
        std::filesystem::create_symlink(foreign_target, installed_plugin, ec);
        CHECK(!ec && std::filesystem::is_symlink(installed_plugin));

        const ProcResult foreign_uninst =
            run_exec({install_sh.string(), "--uninstall"}, {}, true, env);
        CHECK(foreign_uninst.spawned && foreign_uninst.exit_code == 0);
        CHECK(std::filesystem::is_symlink(installed_plugin));
        CHECK(std::filesystem::read_symlink(installed_plugin) == foreign_target);
    }
}

// ============================================================================
// Test 17: Milestone 5b — `telos ws run`, `--depfile`, MCP #16 `telos_ws_run`,
//          & `cmake/TelosMacros.cmake` Real Ninja Incremental Smoke Test
// ============================================================================

void test_m5b_ws_run_depfile_mcp16_and_cmake_macros() {
    TempDirGuard tmp("telos_e2e_m5b");
    const auto ws_dir = tmp.dir / "ws_m5b";

    // Seed multi-module workspace: `math` + `app`
    {
        const ProcResult r = run_telos(
            {"ws", "init", "--dir", ws_dir.string(), "--name", "m5b_ws", "--format", "sexpr"});
        CHECK(r.spawned && r.exit_code == 0);

        const char* kMathMod = R"sexpr(
(module "math"
  (ir_version 5)
  (fn "fn:double_pos" (name "double_pos") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects pure)
    (requires (and (gt (var x) (i32 0)) (lt (var x) (i32 10000))))
    (ensures (eq (var result) (mul (var x) (i32 2))))
    (body (ret (add (var x) (var x)))))
  (fn "fn:get_magic" (name "get_magic") (export_c true) (vis public)
    (params) (ret i32) (effects pure)
    (body (ret (i32 42)))))
)sexpr";

        const char* kAppMod = R"sexpr(
(module "app"
  (ir_version 5)
  (import "math" (as "m"))
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params) (ret i32) (effects ffi io)
    (body
      (let v i32 (call "m::fn:double_pos" (i32 21)))
      (if (eq (var v) (i32 42))
        (then
          (expr (call "extern:puts" (str_z "WS_OK_V2")))
          (ret (i32 0)))
        (else (ret (i32 1)))))))
)sexpr";

        const auto patch_path = tmp.dir / "seed_patch.json";
        CHECK(write_text_file(
            patch_path,
            nlohmann::json{{"add_modules", nlohmann::json::array({kMathMod, kAppMod})}}.dump(2)));
        const ProcResult pr =
            run_telos({"ws", "patch", "--dir", ws_dir.string(), "--patch", patch_path.string()});
        CHECK(pr.spawned && pr.exit_code == 0);
    }

    // 17a. `telos ws run` auto-detects unique `main`, explicit `--module`/`--fn`, & fails closed on 0/>1
    {
        const ProcResult r1 = run_telos({"ws", "run", "--dir", ws_dir.string(), "-O2"});
        CHECK(r1.spawned && r1.exit_code == 0);
        const auto j1 = nlohmann::json::parse(r1.stdout_data, nullptr, false);
        CHECK(!j1.is_discarded() && j1["ok"] == true);
        if (!j1.is_discarded()) {
            CHECK(j1["entry_module"] == "app");
            CHECK(j1["entry_fn"] == "main");
            CHECK(j1["exit_value"] == 0);
            CHECK(j1["stdout"] == "WS_OK_V2\n");
        }

        // Explicit --module math --fn get_magic -> exit_value 42
        const ProcResult r2 = run_telos(
            {"ws", "run", "--dir", ws_dir.string(), "--module", "math", "--fn", "get_magic"});
        CHECK(r2.spawned && r2.exit_code == 0);
        const auto j2 = nlohmann::json::parse(r2.stdout_data, nullptr, false);
        CHECK(!j2.is_discarded() && j2["ok"] == true);
        if (!j2.is_discarded()) {
            CHECK(j2["entry_module"] == "math");
            CHECK(j2["entry_fn"] == "get_magic");
            CHECK(j2["exit_value"] == 42);
        }

        // 0 matching modules -> fail closed (exit 1)
        const ProcResult r_none =
            run_telos({"ws", "run", "--dir", ws_dir.string(), "--fn", "does_not_exist"});
        CHECK(r_none.spawned && r_none.exit_code == 1);

        // >1 matching modules -> fail closed (exit 1) unless --module disambiguates!
        TempDirGuard dup_tmp("telos_e2e_m5b_dup");
        const auto dup_ws = dup_tmp.dir / "dup_ws";
        CHECK(run_telos({"ws", "init", "--dir", dup_ws.string(), "--name", "dup_ws"}).exit_code == 0);
        const char* kDupA = R"sexpr(
(module "dup_a"
  (ir_version 5)
  (fn "fn:entry" (name "entry") (export_c false) (vis public)
    (params) (ret i32) (effects pure)
    (body (ret (i32 11)))))
)sexpr";
        const char* kDupB = R"sexpr(
(module "dup_b"
  (ir_version 5)
  (fn "fn:entry" (name "entry") (export_c false) (vis public)
    (params) (ret i32) (effects pure)
    (body (ret (i32 22)))))
)sexpr";
        const auto dup_patch = dup_tmp.dir / "dup_patch.json";
        CHECK(write_text_file(
            dup_patch,
            nlohmann::json{{"add_modules", nlohmann::json::array({kDupA, kDupB})}}.dump(2)));
        CHECK(run_telos({"ws", "patch", "--dir", dup_ws.string(), "--patch", dup_patch.string()})
                  .exit_code == 0);

        const ProcResult r_ambig =
            run_telos({"ws", "run", "--dir", dup_ws.string(), "--fn", "entry"});
        CHECK(r_ambig.spawned && r_ambig.exit_code == 1);

        const ProcResult r_disambig = run_telos(
            {"ws", "run", "--dir", dup_ws.string(), "--module", "dup_b", "--fn", "entry"});
        CHECK(r_disambig.spawned && r_disambig.exit_code == 0);
        const auto jd = nlohmann::json::parse(r_disambig.stdout_data, nullptr, false);
        CHECK(!jd.is_discarded() && jd["ok"] == true && jd["exit_value"] == 22);
    }

    // 17b. `telos ws build --depfile <path.d>` format, space escaping, & fail-closed guards
    {
        const auto lib_path = tmp.dir / "libm5b.a";
        const auto hdr_path = tmp.dir / "m5b.h";
        const auto dep_path = tmp.dir / "m5b.d";
        const ProcResult br = run_telos({
            "ws", "build", "--dir", ws_dir.string(), "-O2",
            "--emit-lib", lib_path.string(),
            "--emit-header", hdr_path.string(),
            "--depfile", dep_path.string(),
        });
        CHECK(br.spawned && br.exit_code == 0);
        const auto bj = nlohmann::json::parse(br.stdout_data, nullptr, false);
        CHECK(!bj.is_discarded() && bj["ok"] == true);
        if (!bj.is_discarded()) {
            CHECK(bj["emitted_depfile"] == dep_path.string());
        }
        CHECK(std::filesystem::is_regular_file(dep_path));
        std::ifstream dfs(dep_path);
        const std::string dep_txt((std::istreambuf_iterator<char>(dfs)),
                                  std::istreambuf_iterator<char>());
        const size_t colon_pos = dep_txt.find(": ");
        CHECK(colon_pos != std::string::npos);
        if (colon_pos != std::string::npos) {
            const std::string targets = dep_txt.substr(0, colon_pos);
            const std::string prereqs = dep_txt.substr(colon_pos + 2);
            CHECK(targets.find("libm5b.a") != std::string::npos);
            CHECK(targets.find("m5b.h") != std::string::npos);
            CHECK(prereqs.find("telos.workspace.json") != std::string::npos);
            CHECK(prereqs.find("modules/math.telos") != std::string::npos);
            CHECK(prereqs.find("modules/app.telos") != std::string::npos);
        }

        // Empty --depfile "" MUST fail closed (exit 1)
        const ProcResult empty_dep = run_telos({
            "ws", "build", "--dir", ws_dir.string(),
            "--emit-lib", lib_path.string(),
            "--depfile", "",
        });
        CHECK(empty_dep.spawned && empty_dep.exit_code == 1);

        // --depfile WITHOUT any output artifact MUST fail closed (exit 1)
        const ProcResult no_out_dep = run_telos({
            "ws", "build", "--dir", ws_dir.string(),
            "--depfile", (tmp.dir / "orphan.d").string(),
        });
        CHECK(no_out_dep.spawned && no_out_dep.exit_code == 1);

        // Space-in-path escaping (`\ `) test!
        const auto sp_ws = tmp.dir / "my ws dir";
        CHECK(run_telos({"ws", "init", "--dir", sp_ws.string(), "--name", "sp_ws"}).exit_code == 0);
        const char* kSpMod = R"sexpr(
(module "sp_mod"
  (ir_version 5)
  (fn "fn:one" (name "one") (export_c true) (vis public)
    (params) (ret i32) (effects pure)
    (body (ret (i32 1)))))
)sexpr";
        const auto sp_patch = tmp.dir / "sp_patch.json";
        CHECK(write_text_file(
            sp_patch, nlohmann::json{{"add_modules", nlohmann::json::array({kSpMod})}}.dump(2)));
        CHECK(run_telos({"ws", "patch", "--dir", sp_ws.string(), "--patch", sp_patch.string()})
                  .exit_code == 0);

        const auto sp_out_dir = tmp.dir / "out dir with spaces";
        std::error_code ec;
        std::filesystem::create_directories(sp_out_dir, ec);
        const auto sp_lib = sp_out_dir / "lib sp.a";
        const auto sp_dep = sp_out_dir / "sp.d";
        const ProcResult sp_br = run_telos({
            "ws", "build", "--dir", sp_ws.string(), "-O2",
            "--emit-lib", sp_lib.string(),
            "--depfile", sp_dep.string(),
        });
        CHECK(sp_br.spawned && sp_br.exit_code == 0);
        std::ifstream sdfs(sp_dep);
        const std::string sp_dep_txt((std::istreambuf_iterator<char>(sdfs)),
                                     std::istreambuf_iterator<char>());
        CHECK(sp_dep_txt.find("my\\ ws\\ dir/telos.workspace.json") != std::string::npos);
        CHECK(sp_dep_txt.find("out\\ dir\\ with\\ spaces/lib\\ sp.a") != std::string::npos);
        CHECK(sp_dep_txt.find("my\\ ws\\ dir/modules/sp_mod.telos") != std::string::npos);

        // Tab (\t) in depfile or target path MUST fail closed BEFORE emitting partial artifacts!
        const auto tab_hdr = tmp.dir / "should_not_exist.h";
        const auto tab_dep = tmp.dir / "bad\tname.d";
        const ProcResult tab_br = run_telos({
            "ws", "build", "--dir", ws_dir.string(), "-O2",
            "--emit-header", tab_hdr.string(),
            "--depfile", tab_dep.string(),
        });
        CHECK(tab_br.spawned && tab_br.exit_code == 1);
        CHECK(!std::filesystem::exists(tab_hdr));
        CHECK(!std::filesystem::exists(tab_dep));

        // Trailing backslash in target path MUST be doubled before ':' in depfile!
        const auto bs_hdr = tmp.dir / "hdr_trail\\";
        const auto bs_dep = tmp.dir / "bs_trail.d";
        const ProcResult bs_br = run_telos({
            "ws", "build", "--dir", ws_dir.string(), "-O2",
            "--emit-header", bs_hdr.string(),
            "--depfile", bs_dep.string(),
        });
        CHECK(bs_br.spawned && bs_br.exit_code == 0);
        std::ifstream bsdfs(bs_dep);
        const std::string bs_dep_txt((std::istreambuf_iterator<char>(bsdfs)),
                                     std::istreambuf_iterator<char>());
        CHECK(bs_dep_txt.find("hdr_trail\\\\:") != std::string::npos);
    }

    // 17c. MCP Tool #16 `telos_ws_run` (stdout isolation + strict -32602 arg validation) & `depfile`
    {
        McpSession mcp;
        CHECK(mcp.start({"--allow-unkeyed"}, /*use_mcp_subcommand=*/true));

        // Run multi-module `main` via `telos_ws_run`
        const auto run_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 101},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_run"},
                 {"arguments", {{"workspace_dir", ws_dir.string()}, {"opt_level", "O2"}}},
             }},
        });
        CHECK(run_resp.has_value());
        if (run_resp.has_value()) {
            CHECK(!(*run_resp).contains("error"));
            if (!(*run_resp).contains("error") && (*run_resp).contains("result")) {
                CHECK((*run_resp)["result"]["isError"] == false);
                const auto inner = nlohmann::json::parse(
                    (*run_resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
                CHECK(!inner.is_discarded() && inner["ok"] == true);
                if (!inner.is_discarded()) {
                    CHECK(inner["entry_module"] == "app");
                    CHECK(inner["entry_fn"] == "main");
                    CHECK(inner["exit_value"] == 0);
                    CHECK(inner["stdout"] == "WS_OK_V2\n");
                }
            }
        }

        // Follow-up ping confirms ZERO JSON-RPC stdout corruption!
        const auto ping = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 102},
            {"method", "ping"},
        });
        CHECK(ping.has_value() && (*ping)["id"] == 102 && (*ping).contains("result"));

        // Explicit entry_module + entry_fn
        const auto run_magic = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 103},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_run"},
                 {"arguments",
                  {
                      {"workspace_dir", ws_dir.string()},
                      {"entry_module", "math"},
                      {"entry_fn", "get_magic"},
                  }},
             }},
        });
        CHECK(run_magic.has_value());
        if (run_magic.has_value()) {
            CHECK((*run_magic)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*run_magic)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == true && inner["exit_value"] == 42);
        }

        // Wrong-typed args, invalid opt_level, unknown key, empty strings, & non-object arguments
        // MUST all return JSON-RPC -32602!
        for (const nlohmann::json& bad_args : std::vector<nlohmann::json>{
                 {{"workspace_dir", 12345}},
                 {{"workspace_dir", ""}},
                 {{"workspace_dir", ws_dir.string()}, {"entry_fn", 99}},
                 {{"workspace_dir", ws_dir.string()}, {"entry_fn", ""}},
                 {{"workspace_dir", ws_dir.string()}, {"entry_module", true}},
                 {{"workspace_dir", ws_dir.string()}, {"entry_module", ""}},
                 {{"workspace_dir", ws_dir.string()}, {"opt_level", "O9"}},
                 {{"workspace_dir", ws_dir.string()}, {"strict_taint", "false"}},
                 {{"workspace_dir", ws_dir.string()}, {"unknown_extra_key", 1}},
                 nlohmann::json::array({1, 2}),
             }) {
            const auto err_resp = mcp.rpc_call({
                {"jsonrpc", "2.0"},
                {"id", 104},
                {"method", "tools/call"},
                {"params", {{"name", "telos_ws_run"}, {"arguments", bad_args}}},
            });
            CHECK(err_resp.has_value());
            if (err_resp.has_value()) {
                CHECK((*err_resp).contains("error"));
                if ((*err_resp).contains("error")) {
                    CHECK((*err_resp)["error"]["code"] == -32602);
                }
            }
        }

        // telos_ws_build with depfile succeeds, and empty depfile fails closed
        const auto mcp_lib = tmp.dir / "mcp_dep.a";
        const auto mcp_dep = tmp.dir / "mcp_dep.d";
        const auto bd = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 105},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_build"},
                 {"arguments",
                  {
                      {"workspace_dir", ws_dir.string()},
                      {"emit_lib", mcp_lib.string()},
                      {"depfile", mcp_dep.string()},
                  }},
             }},
        });
        CHECK(bd.has_value() && (*bd)["result"]["isError"] == false);
        CHECK(std::filesystem::is_regular_file(mcp_dep));

        const auto bd_empty = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 106},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_ws_build"},
                 {"arguments",
                  {
                      {"workspace_dir", ws_dir.string()},
                      {"emit_lib", mcp_lib.string()},
                      {"depfile", ""},
                  }},
             }},
        });
        CHECK(bd_empty.has_value() && (*bd_empty)["result"]["isError"] == true);

        CHECK(mcp.close_session() == 0);
    }

    // 17d. Real CMake + Ninja downstream build smoke test for `cmake/TelosMacros.cmake`!
    if (std::filesystem::exists("/usr/bin/cmake") && std::filesystem::exists("/usr/bin/ninja")) {
        const auto proj_src = tmp.dir / "downstream_proj";
        const auto proj_bld = tmp.dir / "downstream_bld";
        std::error_code ec;
        std::filesystem::create_directories(proj_src, ec);

        const std::filesystem::path macros_file =
            std::filesystem::path(TELOS_SOURCE_DIR) / "cmake" / "TelosMacros.cmake";
        const std::string cmake_txt =
            "cmake_minimum_required(VERSION 3.20)\n"
            "project(telos_macros_smoke LANGUAGES C CXX)\n"
            "set(CMAKE_CXX_STANDARD 20)\n"
            "include(\"" + macros_file.string() + "\")\n"
            "telos_add_library(smoke_telos\n"
            "    WORKSPACE \"" + ws_dir.string() + "\"\n"
            "    OPT O2\n"
            "    TELOS_BIN \"" + std::string(TELOS_CLI_PATH) + "\"\n"
            ")\n"
            "telos_add_executable(smoke_telos_exe\n"
            "    WORKSPACE \"" + ws_dir.string() + "\"\n"
            "    OPT O2\n"
            "    TELOS_BIN \"" + std::string(TELOS_CLI_PATH) + "\"\n"
            ")\n"
            "add_executable(cpp_consumer main.cpp)\n"
            "target_link_libraries(cpp_consumer PRIVATE smoke_telos)\n";
        const std::string main_cpp =
            "#include \"smoke_telos.h\"\n"
            "#include <cstdio>\n"
            "int main() {\n"
            "    int32_t v = double_pos(21);\n"
            "    std::printf(\"CPP_CONSUMER=%d\\n\", v);\n"
            "    return (v == 42 && get_magic() == 42) ? 0 : 1;\n"
            "}\n";
        CHECK(write_text_file(proj_src / "CMakeLists.txt", cmake_txt));
        CHECK(write_text_file(proj_src / "main.cpp", main_cpp));

        const ProcResult cfg = run_exec({
            "/usr/bin/cmake", "-S", proj_src.string(), "-B", proj_bld.string(), "-G", "Ninja",
        });
        if (!cfg.spawned || cfg.exit_code != 0) {
            std::cerr << "CMake configure stderr:\n" << cfg.stderr_data << "\n";
        }
        CHECK(cfg.spawned && cfg.exit_code == 0);

        const ProcResult bld = run_exec({
            "/usr/bin/cmake", "--build", proj_bld.string(),
        });
        if (!bld.spawned || bld.exit_code != 0) {
            std::cerr << "CMake build stdout:\n" << bld.stdout_data
                      << "\nstderr:\n" << bld.stderr_data << "\n";
        }
        CHECK(bld.spawned && bld.exit_code == 0);

        const ProcResult run_cpp = run_exec({(proj_bld / "cpp_consumer").string()});
        CHECK(run_cpp.spawned && run_cpp.exit_code == 0);
        CHECK(run_cpp.stdout_data == "CPP_CONSUMER=42\n");

        // Plain `cmake --build` above MUST ALSO have built `smoke_telos_exe` via ALL + serialized
        // l3kvg workspace build (no manual `--target` needed)!
        const ProcResult run_texe = run_exec(
            {(proj_bld / "telos_out" / "smoke_telos_exe" / "smoke_telos_exe.bin").string()});
        CHECK(run_texe.spawned && run_texe.exit_code == 0);
        CHECK(run_texe.stdout_data == "WS_OK_V2\n");

        // Second `ninja -n` MUST be a 0-work no-op thanks to `--depfile`!
        const ProcResult noop = run_exec({"/usr/bin/ninja", "-C", proj_bld.string(), "-n"});
        CHECK(noop.spawned && noop.exit_code == 0);
        CHECK(noop.stdout_data.find("ninja: no work to do.") != std::string::npos);

        // Touching a `.telos` module file MUST trigger a Ninja rebuild via `--depfile`!
        {
            const auto mod_file = ws_dir / "modules" / "math.telos";
            const auto now = std::filesystem::file_time_type::clock::now() + std::chrono::seconds(2);
            std::filesystem::last_write_time(mod_file, now, ec);
            CHECK(!ec);
            const ProcResult dirty_chk =
                run_exec({"/usr/bin/ninja", "-C", proj_bld.string(), "-n"});
            CHECK(dirty_chk.spawned && dirty_chk.exit_code == 0);
            CHECK(dirty_chk.stdout_data.find("ninja: no work to do.") == std::string::npos);
        }
    }
}

// ============================================================================
// Test 18: Milestone 6a (v0.5.3) — Cross-Workspace Dependencies, telos.lock,
//          `telos ws lock`, MCP #17 `telos_ws_lock`, CMakePresets.json & bootstrap.sh
// ============================================================================

void test_m6a_cross_ws_deps_lockfile_mcp17_and_onboarding() {
    TempDirGuard tmp("telos_e2e_m6a");

    const auto lib_dir = tmp.dir / "lib_ws";
    const auto app_dir = tmp.dir / "app_ws";
    std::error_code ec;
    std::filesystem::create_directories(lib_dir / "modules", ec);
    std::filesystem::create_directories(app_dir / "modules", ec);

    const std::string kMathLibV1 = R"telos(
(module "mathlib"
  (ir_version 5)
  (fn "fn:add_ten" (name "add_ten") (vis public) (export_c true) (params (x i32)) (ret i32) (effects pure)
    (requires (and (gte (var x) (i32 0)) (lte (var x) (i32 1000))))
    (ensures (eq (var result) (add (var x) (i32 10))))
    (body
      (ret (add (var x) (i32 10))))))
)telos";

    const std::string kMathLibV2 = R"telos(
(module "mathlib"
  (ir_version 5)
  (fn "fn:add_ten" (name "add_ten") (vis public) (export_c true) (params (x i32)) (ret i32) (effects pure)
    (requires (and (gte (var x) (i32 0)) (lte (var x) (i32 1000))))
    (ensures (eq (var result) (add (var x) (i32 10))))
    (body
      (let tmp i32 (add (var x) (i32 5)))
      (ret (add (var tmp) (i32 5))))))
)telos";

    const std::string kAppMain = R"telos(
(module "app"
  (ir_version 5)
  (import "mathlib" (as "ml"))
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:main" (name "main") (vis public) (export_c true) (params) (ret i32) (effects ffi io)
    (body
      (let v i32 (call "ml::fn:add_ten" (i32 32)))
      (expr (call "extern:puts" (str_z "DEP_RESULT=42")))
      (ret (sub (var v) (i32 42))))))
)telos";

    CHECK(write_text_file(lib_dir / "modules" / "mathlib.telos", kMathLibV1));
    CHECK(write_text_file(lib_dir / "telos.workspace.json", R"json({
  "schema_version": 1,
  "workspace_name": "lib_ws",
  "default_format": "sexpr",
  "modules": [
    { "name": "mathlib", "path": "modules/mathlib.telos" }
  ],
  "build": { "opt_level": "O2", "cpu": "generic", "artifact_kind": "lib" }
}
)json"));

    CHECK(write_text_file(app_dir / "modules" / "app.telos", kAppMain));
    CHECK(write_text_file(app_dir / "telos.workspace.json", R"json({
  "schema_version": 1,
  "workspace_name": "app_ws",
  "default_format": "sexpr",
  "modules": [
    { "name": "app", "path": "modules/app.telos" }
  ],
  "dependencies": [
    { "name": "mylib", "path": "../lib_ws" }
  ],
  "build": { "opt_level": "O2", "cpu": "generic", "artifact_kind": "exe" }
}
)json"));

    // 18a. Cross-workspace `telos ws verify`, `telos ws run`, and `telos ws build --emit-exe --depfile`
    {
        const ProcResult vr = run_telos({"ws", "verify", "--dir", app_dir.string()});
        if (!vr.spawned || vr.exit_code != 0) {
            std::cerr << "18a verify stdout:\n" << vr.stdout_data << "\nstderr:\n" << vr.stderr_data << "\n";
        }
        CHECK(vr.spawned && vr.exit_code == 0);
        const auto vj = nlohmann::json::parse(vr.stdout_data, nullptr, false);
        CHECK(!vj.is_discarded() && vj.value("ok", false) == true);
        if (!vj.is_discarded() && vj.contains("ordered_module_names") &&
            vj["ordered_module_names"].is_array() && vj["ordered_module_names"].size() == 2) {
            CHECK(vj["ordered_module_names"][0] == "mathlib");
            CHECK(vj["ordered_module_names"][1] == "app");
        } else {
            CHECK(false);
        }
    }

    {
        const ProcResult rr = run_telos({"ws", "run", "--dir", app_dir.string(), "-O2"});
        CHECK(rr.spawned && rr.exit_code == 0);
        const auto rj = nlohmann::json::parse(rr.stdout_data, nullptr, false);
        CHECK(!rj.is_discarded() && rj["ok"] == true);
        CHECK(rj["entry_module"] == "app");
        CHECK(rj["exit_value"] == 0);
        CHECK(rj["stdout"] == "DEP_RESULT=42\n");
    }

    {
        const auto exe_path = tmp.dir / "app_dep_bin";
        const auto dep_path = tmp.dir / "app_dep.d";
        const ProcResult br = run_telos({
            "ws", "build", "--dir", app_dir.string(), "-O2",
            "--emit-exe", exe_path.string(),
            "--depfile", dep_path.string(),
        });
        CHECK(br.spawned && br.exit_code == 0);
        const auto bj = nlohmann::json::parse(br.stdout_data, nullptr, false);
        CHECK(!bj.is_discarded() && bj["ok"] == true);
        CHECK(bj["emitted_depfile"] == dep_path.string());

        const ProcResult run_exe = run_exec({exe_path.string()});
        CHECK(run_exe.spawned && run_exe.exit_code == 0);
        CHECK(run_exe.stdout_data == "DEP_RESULT=42\n");

        const std::string dep_txt = read_text_file(dep_path);
        CHECK(dep_txt.find("app_ws/telos.workspace.json") != std::string::npos);
        CHECK(dep_txt.find("app_ws/modules/app.telos") != std::string::npos);
        CHECK(dep_txt.find("lib_ws/telos.workspace.json") != std::string::npos);
        CHECK(dep_txt.find("lib_ws/modules/mathlib.telos") != std::string::npos);
    }

    // 18b. `telos ws lock` & `telos ws lock --check` lifecycle
    {
        // Before lockfile exists -> --check exits 1
        const ProcResult chk0 = run_telos({"ws", "lock", "--dir", app_dir.string(), "--check"});
        CHECK(chk0.spawned && chk0.exit_code == 1);
        const auto j0 = nlohmann::json::parse(chk0.stdout_data, nullptr, false);
        CHECK(!j0.is_discarded() && j0["ok"] == false && j0["up_to_date"] == false);

        // Generate telos.lock -> exits 0
        const ProcResult gen1 = run_telos({"ws", "lock", "--dir", app_dir.string()});
        CHECK(gen1.spawned && gen1.exit_code == 0);
        const auto j1 = nlohmann::json::parse(gen1.stdout_data, nullptr, false);
        CHECK(!j1.is_discarded() && j1["ok"] == true && j1["written"] == true);
        CHECK(j1["dependencies"].size() == 1);
        CHECK(j1["dependencies"][0]["name"] == "mylib");
        CHECK(std::filesystem::is_regular_file(app_dir / "telos.lock"));

        // Verify telos.lock -> exits 0
        const ProcResult chk1 = run_telos({"ws", "lock", "--dir", app_dir.string(), "--check"});
        CHECK(chk1.spawned && chk1.exit_code == 0);
        const auto j1c = nlohmann::json::parse(chk1.stdout_data, nullptr, false);
        CHECK(!j1c.is_discarded() && j1c["ok"] == true && j1c["up_to_date"] == true);

        // Mutate dependency module -> --check fails with exit 1
        CHECK(write_text_file(lib_dir / "modules" / "mathlib.telos", kMathLibV2));
        const ProcResult chk2 = run_telos({"ws", "lock", "--dir", app_dir.string(), "--check"});
        CHECK(chk2.spawned && chk2.exit_code == 1);
        const auto j2c = nlohmann::json::parse(chk2.stdout_data, nullptr, false);
        CHECK(!j2c.is_discarded() && j2c["ok"] == false && j2c["up_to_date"] == false);
        CHECK(j2c["mismatches"].is_array() && !j2c["mismatches"].empty());

        // Re-lock -> --check passes again
        const ProcResult gen2 = run_telos({"ws", "lock", "--dir", app_dir.string()});
        CHECK(gen2.spawned && gen2.exit_code == 0);
        const ProcResult chk3 = run_telos({"ws", "lock", "--dir", app_dir.string(), "--check"});
        CHECK(chk3.spawned && chk3.exit_code == 0);
    }

    // 18c. Dependency cycle (A -> B -> A) & module name collision CLI rejection
    {
        const auto cyc_a = tmp.dir / "cyc_a";
        const auto cyc_b = tmp.dir / "cyc_b";
        std::filesystem::create_directories(cyc_a, ec);
        std::filesystem::create_directories(cyc_b, ec);
        CHECK(write_text_file(cyc_a / "telos.workspace.json", R"json({
  "schema_version": 1, "workspace_name": "cyc_a", "default_format": "sexpr",
  "modules": [], "dependencies": [{ "name": "b", "path": "../cyc_b" }]
})json"));
        CHECK(write_text_file(cyc_b / "telos.workspace.json", R"json({
  "schema_version": 1, "workspace_name": "cyc_b", "default_format": "sexpr",
  "modules": [], "dependencies": [{ "name": "a", "path": "../cyc_a" }]
})json"));
        const ProcResult cyc_r = run_telos({"ws", "verify", "--dir", cyc_a.string()});
        CHECK(cyc_r.spawned && cyc_r.exit_code == 2);
        CHECK(cyc_r.stdout_data.find("DependencyCycle") != std::string::npos);

        const auto col_a = tmp.dir / "col_a";
        std::filesystem::create_directories(col_a / "modules", ec);
        CHECK(write_text_file(col_a / "modules" / "mathlib.telos", kMathLibV1));
        CHECK(write_text_file(col_a / "telos.workspace.json", R"json({
  "schema_version": 1, "workspace_name": "col_a", "default_format": "sexpr",
  "modules": [{ "name": "mathlib", "path": "modules/mathlib.telos" }],
  "dependencies": [{ "name": "mylib", "path": "../lib_ws" }]
})json"));
        const ProcResult col_r = run_telos({"ws", "verify", "--dir", col_a.string()});
        CHECK(col_r.spawned && col_r.exit_code == 2);
        CHECK(col_r.stdout_data.find("ModuleNameCollision") != std::string::npos);
    }

    // 18d. MCP Tool #17 `telos_ws_lock` (check: false/true, warm staleness detection, -32602 validation)
    {
        McpSession mcp;
        CHECK(mcp.start({"--allow-unkeyed"}, /*use_mcp_subcommand=*/true));

        const auto init = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 200},
            {"method", "initialize"},
            {"params", {{"protocolVersion", "2024-11-05"}, {"clientInfo", {{"name", "m6a-e2e"}}}}},
        });
        CHECK(init.has_value() && (*init)["result"]["serverInfo"]["version"] == "1.0.0");

        const auto tl = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 201},
            {"method", "tools/list"},
        });
        CHECK(tl.has_value());
        if (tl.has_value()) {
            const auto& tools = (*tl)["result"]["tools"];
            CHECK(tools.is_array() && tools.size() == 19);
            bool found_lock = false;
            for (const auto& t : tools) {
                if (t["name"] == "telos_ws_lock") {
                    found_lock = true;
                    CHECK(t["inputSchema"]["additionalProperties"] == false);
                }
            }
            CHECK(found_lock);
        }

        // Remove lockfile, then generate via MCP check: false
        std::filesystem::remove(app_dir / "telos.lock", ec);
        const auto lk_write = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 202},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_ws_lock"},
              {"arguments", {{"workspace_dir", app_dir.string()}, {"check", false}}}}},
        });
        CHECK(lk_write.has_value());
        if (lk_write.has_value()) {
            CHECK((*lk_write)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*lk_write)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == true && inner["written"] == true);
        }

        // Check via MCP check: true -> passes
        const auto lk_chk1 = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 203},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_ws_lock"},
              {"arguments", {{"workspace_dir", app_dir.string()}, {"check", true}}}}},
        });
        CHECK(lk_chk1.has_value());
        if (lk_chk1.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*lk_chk1)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == true && inner["up_to_date"] == true);
        }

        // Mutate dependency back to V1 while MCP server is warm -> check: true detects staleness!
        CHECK(write_text_file(lib_dir / "modules" / "mathlib.telos", kMathLibV1));
        const auto lk_chk2 = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 204},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_ws_lock"},
              {"arguments", {{"workspace_dir", app_dir.string()}, {"check", true}}}}},
        });
        CHECK(lk_chk2.has_value());
        if (lk_chk2.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*lk_chk2)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == false && inner["up_to_date"] == false);
            CHECK(inner["mismatches"].is_array() && !inner["mismatches"].empty());
        }

        // Strict -32602 validation for telos_ws_lock
        for (const nlohmann::json& bad_args : std::vector<nlohmann::json>{
                 nlohmann::json::object(),
                 {{"workspace_dir", ""}},
                 {{"workspace_dir", 42}},
                 {{"workspace_dir", app_dir.string()}, {"check", "true"}},
                 {{"workspace_dir", app_dir.string()}, {"unknown_param", true}},
                 nlohmann::json::array({1}),
             }) {
            const auto err_resp = mcp.rpc_call({
                {"jsonrpc", "2.0"},
                {"id", 205},
                {"method", "tools/call"},
                {"params", {{"name", "telos_ws_lock"}, {"arguments", bad_args}}},
            });
            CHECK(err_resp.has_value());
            if (err_resp.has_value()) {
                CHECK((*err_resp).contains("error"));
                if ((*err_resp).contains("error")) {
                    CHECK((*err_resp)["error"]["code"] == -32602);
                }
            }
        }

        CHECK(mcp.close_session() == 0);
    }

    // 18e. 2-Step Onboarding artifacts: CMakePresets.json & executable bootstrap.sh
    {
        const std::filesystem::path src_dir(TELOS_SOURCE_DIR);
        const auto presets_path = src_dir / "CMakePresets.json";
        CHECK(std::filesystem::is_regular_file(presets_path));
        const auto presets_j =
            nlohmann::json::parse(read_text_file(presets_path), nullptr, false);
        CHECK(!presets_j.is_discarded() && presets_j["version"] == 6);
        CHECK(presets_j["configurePresets"].is_array() && presets_j["configurePresets"].size() >= 2);
        CHECK(presets_j["buildPresets"].is_array() && presets_j["buildPresets"].size() >= 2);
        CHECK(presets_j["testPresets"].is_array() && presets_j["testPresets"].size() >= 2);

        const auto boot_path = src_dir / "bootstrap.sh";
        CHECK(std::filesystem::is_regular_file(boot_path));
        const auto perms = std::filesystem::status(boot_path, ec).permissions();
        CHECK(!ec && (perms & std::filesystem::perms::owner_exec) != std::filesystem::perms::none);

        const ProcResult bash_n = run_exec({"/bin/bash", "-n", boot_path.string()});
        CHECK(bash_n.spawned && bash_n.exit_code == 0);

        const ProcResult boot_help = run_exec({boot_path.string(), "--help"});
        CHECK(boot_help.spawned && boot_help.exit_code == 0);
        CHECK(boot_help.stdout_data.find("--test") != std::string::npos);
        CHECK(boot_help.stdout_data.find("--build-dir") != std::string::npos);
    }
}

void test_m6_v6_generics_cli_verify_and_run() {
    TempDirGuard tmp("telos_m6_generics_e2e");

    const std::string kGenericsTelos = R"sexpr((module "cli_generics"
  (struct "Pair" (vis public) (type_params T U)
    (field first (type_param T))
    (field second (type_param U)))
  (fn "fn:clamp_t" (name "clamp_t") (export_c false) (vis public) (type_params T)
    (params (x (type_param T)) (lo (type_param T)) (hi (type_param T)))
    (ret (type_param T)) (effects pure)
    (requires (lte (var lo) (var hi)))
    (ensures (gte (var result) (var lo)) (lte (var result) (var hi)))
    (body
      (if (lt (var x) (var lo))
        (then (ret (var lo)))
        (else
          (if (gt (var x) (var hi))
            (then (ret (var hi)))
            (else (ret (var x))))))))
  (fn "fn:main" (name "main") (export_c true) (vis public) (params) (ret i32) (effects pure)
    (body
      (let p (type_app Pair i64 u32)
        (struct_init "Pair" (type_args i64 u32) (i64 500) (u32 7)))
      (let c64 i64 (call "fn:clamp_t" (type_args i64) (field (var p) first) (i64 0) (i64 35)))
      (let c32 i32 (call "fn:clamp_t" (type_args i32) (i32 -10) (i32 0) (i32 100)))
      (ret (add (cast i32 (var c64)) (add (var c32) (cast i32 (field (var p) second))))))))
)sexpr";

    const auto gen_path = tmp.dir / "generics.telos";
    CHECK(write_text_file(gen_path, kGenericsTelos));

    // 1. telos verify passes with Z3 proofs on ir_version 6 generic module
    {
        const ProcResult vr =
            run_telos({"verify", "--input", gen_path.string(), "--allow-unkeyed"});
        CHECK(vr.spawned && vr.exit_code == 0);
        const auto j = nlohmann::json::parse(vr.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        if (!j.is_discarded()) {
            CHECK(j["ok"] == true);
            CHECK(j["report"]["vc_checks_passed"].get<int>() > 0);
            CHECK(j["report"]["vc_checks_failed"].get<int>() == 0);
        }
    }

    // 2. telos run executes monomorphized generic IR via ORC JIT -> exit_code 42 (35 + 0 + 7)
    {
        const ProcResult rr = run_telos({"run", "--input", gen_path.string()});
        CHECK(rr.spawned && rr.exit_code == 42);
    }

    // 3. telos fmt preserves generic module losslessly
    {
        const ProcResult fr = run_telos({"fmt", "--input", gen_path.string(), "--to", "sexpr"});
        CHECK(fr.spawned && fr.exit_code == 0);
        CHECK(fr.stdout_data.find("(type_params T U)") != std::string::npos);
        CHECK(fr.stdout_data.find("(type_app Pair i64 u32)") != std::string::npos);
        CHECK(fr.stdout_data.find("(type_args i64)") != std::string::npos);
    }

    // 4. Negative CLI verify: export_c true on generic function rejected with exit code 2
    {
        const auto bad_path = tmp.dir / "bad_export_c_generic.telos";
        CHECK(write_text_file(bad_path, R"sexpr((module "bad_gen"
  (fn "fn:id" (name "id") (export_c true) (vis public) (type_params T)
    (params (x (type_param T))) (ret (type_param T)) (effects pure)
    (body (ret (var x)))))
)sexpr"));
        const ProcResult vr =
            run_telos({"verify", "--input", bad_path.string(), "--allow-unkeyed"});
        CHECK(vr.spawned && vr.exit_code == 2);
        CHECK(vr.stdout_data.find("GenericExportCNotAllowed") != std::string::npos);
    }

    // 5. Empirical multi-module linker check: m1 and m2 BOTH instantiate lib::fn:clamp_t<i64>
    //    and link into the same executable via `telos ws build --emit-exe` (zero duplicate-symbol errors!).
    {
        TempDirGuard ws_tmp("telos_m6_multi_mono_link");
        const auto ws_dir = ws_tmp.dir / "ws";
        const auto mods_dir = ws_dir / "modules";
        std::filesystem::create_directories(mods_dir);

        CHECK(write_text_file(ws_dir / "telos.workspace.json", R"({
  "schema_version": 1,
  "workspace_name": "multi_mono_link",
  "default_format": "sexpr",
  "modules": [
    {"name": "lib", "path": "modules/lib.telos"},
    {"name": "m1",  "path": "modules/m1.telos"},
    {"name": "m2",  "path": "modules/m2.telos"},
    {"name": "app", "path": "modules/app.telos"}
  ],
  "build": {"opt_level": "O2", "cpu": "generic", "artifact_kind": "exe"}
})"));

        CHECK(write_text_file(mods_dir / "lib.telos", R"sexpr((module "lib"
  (fn "fn:clamp_t" (name "clamp_t") (export_c false) (vis public) (type_params T)
    (params (x (type_param T)) (lo (type_param T)) (hi (type_param T)))
    (ret (type_param T)) (effects pure)
    (requires (lte (var lo) (var hi)))
    (ensures (gte (var result) (var lo)) (lte (var result) (var hi)))
    (body
      (if (lt (var x) (var lo))
        (then (ret (var lo)))
        (else
          (if (gt (var x) (var hi))
            (then (ret (var hi)))
            (else (ret (var x))))))))
)
)sexpr"));

        CHECK(write_text_file(mods_dir / "m1.telos", R"sexpr((module "m1"
  (import "lib" (as "lib"))
  (fn "fn:f1" (name "f1") (export_c false) (vis public)
    (params (x i64)) (ret i64) (effects pure)
    (ensures (gte (var result) (i64 0)) (lte (var result) (i64 20)))
    (body
      (ret (call "lib::fn:clamp_t" (type_args i64) (var x) (i64 0) (i64 20)))))
)
)sexpr"));

        CHECK(write_text_file(mods_dir / "m2.telos", R"sexpr((module "m2"
  (import "lib" (as "lib"))
  (fn "fn:f2" (name "f2") (export_c false) (vis public)
    (params (x i64)) (ret i64) (effects pure)
    (ensures (gte (var result) (i64 0)) (lte (var result) (i64 22)))
    (body
      (ret (call "lib::fn:clamp_t" (type_args i64) (var x) (i64 0) (i64 22)))))
)
)sexpr"));

        CHECK(write_text_file(mods_dir / "app.telos", R"sexpr((module "app"
  (import "m1" (as "m1"))
  (import "m2" (as "m2"))
  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params) (ret i32) (effects pure)
    (body
      (let a i64 (call "m1::fn:f1" (i64 100)))
      (let b i64 (call "m2::fn:f2" (i64 100)))
      (ret (cast i32 (add (var a) (var b))))))
)
)sexpr"));

        const auto exe_path = ws_tmp.dir / "multi_mono_exe";
        const ProcResult br = run_telos({
            "ws", "build",
            "--dir", ws_dir.string(),
            "--emit-exe", exe_path.string(),
        });
        CHECK(br.spawned && br.exit_code == 0);
        if (br.exit_code != 0) {
            std::cerr << "multi_mono ws build failed:\n" << br.stdout_data << "\n" << br.stderr_data << "\n";
        }
        CHECK(std::filesystem::exists(exe_path));
        const ProcResult er = run_exec({exe_path.string()});
        CHECK(er.spawned && er.exit_code == 42);
    }
}

void test_m7_ws_lto_build_cache_and_manifest() {
    TempDirGuard ws_tmp("telos_m7_ws_lto_e2e");
    const auto ws_dir = ws_tmp.dir / "ws";
    const auto mods_dir = ws_dir / "modules";
    std::filesystem::create_directories(mods_dir);

    CHECK(write_text_file(ws_dir / "telos.workspace.json", R"({
  "schema_version": 1,
  "workspace_name": "lto_e2e_ws",
  "default_format": "sexpr",
  "modules": [
    {"name": "leaf", "path": "modules/leaf.telos"},
    {"name": "mid",  "path": "modules/mid.telos"},
    {"name": "app",  "path": "modules/app.telos"}
  ],
  "build": {"opt_level": "O3", "cpu": "generic", "artifact_kind": "exe", "lto": true}
})"));

    CHECK(write_text_file(mods_dir / "leaf.telos", R"sexpr((module "leaf"
  (fn "fn:add_val" (name "add_val") (export_c false) (vis public)
    (params (a i64) (b i64)) (ret i64) (effects pure)
    (requires (gte (var a) (i64 0)) (lte (var a) (i64 100))
              (gte (var b) (i64 0)) (lte (var b) (i64 100)))
    (body (ret (add (var a) (var b)))))
))sexpr"));

    CHECK(write_text_file(mods_dir / "mid.telos", R"sexpr((module "mid"
  (import "leaf" (as "l"))
  (fn "fn:compute" (name "compute") (export_c false) (vis public)
    (params (x i64)) (ret i64) (effects pure)
    (requires (and (gte (var x) (i64 0)) (lte (var x) (i64 50))))
    (body (ret (call "l::fn:add_val" (var x) (i64 22)))))
))sexpr"));

    CHECK(write_text_file(mods_dir / "app.telos", R"sexpr((module "app"
  (import "mid" (as "m"))
  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params) (ret i32) (effects pure)
    (body (ret (cast i32 (call "m::fn:compute" (i64 20))))))
))sexpr"));

    const auto exe_path = ws_tmp.dir / "lto_app";
    const auto lib_path = ws_tmp.dir / "liblto_app.a";
    const auto hdr_path = ws_tmp.dir / "lto_app.h";

    // 1. Cold build inherits build.lto=true from manifest -> 1 merged .o, lto_cache_hit=false
    {
        const ProcResult br = run_telos({
            "ws", "build", "--dir", ws_dir.string(),
            "--emit-exe", exe_path.string(),
            "--emit-lib", lib_path.string(),
            "--emit-header", hdr_path.string(),
        });
        CHECK(br.spawned && br.exit_code == 0);
        const auto j = nlohmann::json::parse(br.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        if (!j.is_discarded() && j.value("ok", false)) {
            CHECK(j["ok"] == true);
            CHECK(j.value("lto", false) == true);
            CHECK(j.value("lto_cache_hit", true) == false);
            CHECK(j["object_paths"].size() == 1);
            CHECK(j["compiled_modules"].get<int>() == 3);
        } else {
            CHECK(false);
            std::cerr << "m7 cold lto build failed:\n" << br.stdout_data << "\n" << br.stderr_data << "\n";
        }
        const ProcResult er = run_exec({exe_path.string()});
        CHECK(er.spawned && er.exit_code == 42);
    }

    // 2. Warm rebuild -> lto_cache_hit=true, compiled_modules=0
    {
        const ProcResult br = run_telos({
            "ws", "build", "--dir", ws_dir.string(),
            "--emit-exe", exe_path.string(),
        });
        CHECK(br.spawned && br.exit_code == 0);
        const auto j = nlohmann::json::parse(br.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        if (!j.is_discarded()) {
            CHECK(j["ok"] == true);
            CHECK(j["lto"] == true);
            CHECK(j["lto_cache_hit"] == true);
            CHECK(j["compiled_modules"].get<int>() == 0);
            CHECK(j["cached_modules"].get<int>() == 3);
        }
    }

    // 3. Explicit --no-lto overrides manifest build.lto=true -> 3 separate .o files
    {
        const ProcResult br = run_telos({
            "ws", "build", "--dir", ws_dir.string(),
            "--no-lto",
            "--emit-exe", exe_path.string(),
        });
        CHECK(br.spawned && br.exit_code == 0);
        const auto j = nlohmann::json::parse(br.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        if (!j.is_discarded()) {
            CHECK(j["ok"] == true);
            CHECK(j["lto"] == false);
            CHECK(j["object_paths"].size() == 3);
        }
        const ProcResult er = run_exec({exe_path.string()});
        CHECK(er.spawned && er.exit_code == 42);
    }
}

// ============================================================================
// Test 21: Task A1.3 — `telos explain`, `telos ws explain`, & MCP #18 `telos_explain_contracts`
// ============================================================================

void test_a1_3_explain_cli_ws_and_mcp18() {
    TempDirGuard tmp("telos_e2e_a1_3_explain");

    // Module with a bounded contract (requires + ensures + pure)
    const std::string clamp_sexpr = R"sexpr((module "explain_demo"
  (ir_version 5)
  (fn "fn:clamp_pct" (name "clamp_pct") (vis public) (export_c true)
    (params (x i64) (lo i64) (hi i64)) (ret i64) (effects pure)
    (requires
      (and (gte (var lo) (i64 0)) (lte (var lo) (i64 100)))
      (and (gte (var hi) (var lo)) (lte (var hi) (i64 100))))
    (ensures
      (and (gte (var result) (var lo)) (lte (var result) (var hi))))
    (body
      (if (lt (var x) (var lo))
        (then (ret (var lo)))
        (else
          (if (gt (var x) (var hi))
            (then (ret (var hi)))
            (else (ret (var x))))))))
))sexpr";

    // Module with an intentional under-specified function so mutation audit finds ambiguity
    const std::string weak_abs_sexpr = R"sexpr((module "weak_abs_demo"
  (ir_version 5)
  (fn "fn:weak_abs" (name "weak_abs") (vis public) (export_c true)
    (params (x i64)) (ret i64) (effects pure)
    (requires (and (gte (var x) (i64 -1000)) (lte (var x) (i64 1000))))
    (ensures (gte (var result) (i64 0)))
    (body
      (if (lt (var x) (i64 0))
        (then (ret (neg (var x))))
        (else (ret (var x))))))
))sexpr";

    const auto clamp_path = tmp.dir / "clamp_pct.telos";
    const auto weak_path = tmp.dir / "weak_abs.telos";
    const auto bad_path = tmp.dir / "bad_mod.telos";
    CHECK(write_text_file(clamp_path, clamp_sexpr));
    CHECK(write_text_file(weak_path, weak_abs_sexpr));
    CHECK(write_text_file(bad_path, R"sexpr((module "bad"
  (ir_version 5)
  (fn "fn:bad" (name "bad") (vis public)
    (params (x i64)) (ret i64) (effects pure)
    (ensures (gt (var result) (i64 100)))
    (body (ret (var x))))
))sexpr"));

    // 21a. `telos explain --input ... --json`
    {
        const ProcResult r = run_telos({"explain", "--input", clamp_path.string(), "--json"});
        CHECK(r.spawned && r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        if (!j.is_discarded() && j.is_object()) {
            CHECK(j["ok"] == true);
            CHECK(j["functions"].is_array() && j["functions"].size() == 1);
            const auto& fn = j["functions"][0];
            CHECK(fn["fn_name"] == "clamp_pct");
            CHECK(fn["strength"] == "strong");
            CHECK(fn["requires_english"].is_array() && fn["requires_english"].size() == 2);
            CHECK(fn["ensures_english"].is_array() && fn["ensures_english"].size() == 1);
            CHECK(fn["valid_examples"].is_array() && !fn["valid_examples"].empty());
            bool any_jit = false;
            for (const auto& ex : fn["valid_examples"]) {
                if (ex.value("evaluated_jit", false)) {
                    any_jit = true;
                    CHECK(!ex["observed_output"].get<std::string>().empty());
                }
            }
            CHECK(any_jit);
            CHECK(fn["rejected_examples"].is_array() && !fn["rejected_examples"].empty());
        }
    }

    // 21b. `telos explain --input ... --with-mutations --json` -> ambiguity_questions & suggested_test_sexpr
    {
        const ProcResult r = run_telos({
            "explain", "--input", weak_path.string(), "--with-mutations", "--json",
        });
        CHECK(r.spawned && r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        if (!j.is_discarded() && j.is_object()) {
            CHECK(j["ok"] == true);
            CHECK(j["functions"].is_array() && j["functions"].size() == 1);
            const auto& fn = j["functions"][0];
            CHECK(fn["mutations_audited"] == true);
            CHECK(fn["strength"] == "partial");
            CHECK(fn["ambiguity_questions"].is_array() && !fn["ambiguity_questions"].empty());
            if (!fn["ambiguity_questions"].empty()) {
                const auto& q = fn["ambiguity_questions"][0];
                CHECK(!q["question_text"].get<std::string>().empty());
                CHECK(!q["suggested_test_sexpr"].get<std::string>().empty());
                CHECK(q["suggested_test_sexpr"].get<std::string>().find("(test ") != std::string::npos);
            }
        }
    }

    // 21c. `telos explain --input ... --markdown` (and default output is Markdown)
    {
        const ProcResult r_md = run_telos({"explain", "--input", clamp_path.string(), "--markdown"});
        CHECK(r_md.spawned && r_md.exit_code == 0);
        CHECK(r_md.stdout_data.find("# Contract Explanation: explain_demo") != std::string::npos);
        CHECK(r_md.stdout_data.find("fn clamp_pct(") != std::string::npos);
        CHECK(r_md.stdout_data.find("### Preconditions (`requires`)") != std::string::npos);
        CHECK(r_md.stdout_data.find("### Postconditions (`ensures`)") != std::string::npos);
        CHECK(r_md.stdout_data.find("### Concrete Examples (Valid Inputs)") != std::string::npos);

        const ProcResult r_def = run_telos({"explain", "--input", clamp_path.string()});
        CHECK(r_def.spawned && r_def.exit_code == 0);
        CHECK(r_def.stdout_data == r_md.stdout_data);
    }

    // 21d. `telos explain` on unverified module -> exits non-zero & emits verification diagnostics JSON to stderr
    {
        const ProcResult r = run_telos({"explain", "--input", bad_path.string(), "--json"});
        CHECK(r.spawned && r.exit_code != 0);
        CHECK(r.stdout_data.empty());
        const auto err_j = nlohmann::json::parse(r.stderr_data, nullptr, false);
        CHECK(!err_j.is_discarded());
        if (!err_j.is_discarded() && err_j.is_object()) {
            CHECK(err_j["ok"] == false);
            CHECK(err_j["diagnostics"].is_array() && !err_j["diagnostics"].empty());
        }
    }

    // 21e. `telos ws explain --dir ... --module ... --json` & `--markdown`
    const auto ws_dir = tmp.dir / "ws_explain";
    std::filesystem::create_directories(ws_dir / "src");
    CHECK(write_text_file(ws_dir / "telos.workspace.json", R"({
  "schema_version": 1,
  "workspace_name": "explain_ws",
  "default_format": "sexpr",
  "modules": [
    { "name": "math_core", "path": "src/math_core.telos" },
    { "name": "rate_calc", "path": "src/rate_calc.telos" }
  ]
})"));
    CHECK(write_text_file(ws_dir / "src" / "math_core.telos", R"sexpr((module "math_core"
  (ir_version 5)
  (fn "fn:double_bounded" (name "double_bounded") (vis public) (export_c false)
    (params (x i64)) (ret i64) (effects pure)
    (requires (and (gte (var x) (i64 0)) (lte (var x) (i64 500))))
    (ensures (eq (var result) (mul (var x) (i64 2))))
    (body (ret (mul (var x) (i64 2)))))
))sexpr"));
    CHECK(write_text_file(ws_dir / "src" / "rate_calc.telos", R"sexpr((module "rate_calc"
  (ir_version 5)
  (import "math_core" (as "mc"))
  (fn "fn:scaled_fee" (name "scaled_fee") (vis public) (export_c true)
    (params (base i64)) (ret i64) (effects pure)
    (requires (and (gte (var base) (i64 1)) (lte (var base) (i64 250))))
    (ensures (and (gte (var result) (i64 12)) (lte (var result) (i64 510))))
    (body
      (let d i64 (call "mc::fn:double_bounded" (var base)))
      (ret (add (var d) (i64 10)))))
))sexpr"));

    {
        const ProcResult r = run_telos({
            "ws", "explain", "--dir", ws_dir.string(), "--module", "rate_calc", "--json",
        });
        CHECK(r.spawned && r.exit_code == 0);
        const auto j = nlohmann::json::parse(r.stdout_data, nullptr, false);
        CHECK(!j.is_discarded());
        if (!j.is_discarded() && j.is_object()) {
            CHECK(j["ok"] == true);
            CHECK(j["workspace_or_module"] == "rate_calc");
            CHECK(j["functions"].is_array() && j["functions"].size() == 1);
            const auto& fn = j["functions"][0];
            CHECK(fn["module_name"] == "rate_calc");
            CHECK(fn["fn_name"] == "scaled_fee");
            CHECK(fn["valid_examples"].is_array() && !fn["valid_examples"].empty());
            bool saw_cross_mod_jit = false;
            for (const auto& ex : fn["valid_examples"]) {
                if (ex.value("evaluated_jit", false)) {
                    saw_cross_mod_jit = true;
                    const int64_t b = std::stoll(ex["args"][0]["value"].get<std::string>());
                    const int64_t obs = std::stoll(ex["observed_output"].get<std::string>());
                    CHECK(obs == b * 2 + 10);
                }
            }
            CHECK(saw_cross_mod_jit);
        }

        const ProcResult r_md = run_telos({
            "ws", "explain", "--dir", ws_dir.string(), "--module", "rate_calc", "--markdown",
        });
        CHECK(r_md.spawned && r_md.exit_code == 0);
        CHECK(r_md.stdout_data.find("fn scaled_fee(base: i64) -> i64") != std::string::npos);
    }

    // 21f. MCP #18 `telos_explain_contracts` (tools/list + single-module + warm workspace mode)
    {
        McpSession mcp;
        CHECK(mcp.start({"--allow-unkeyed"}, /*use_mcp_subcommand=*/true));

        const auto init = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 1},
            {"method", "initialize"},
            {"params", {{"protocolVersion", "2024-11-05"}, {"clientInfo", {{"name", "a1-3-e2e"}}}}},
        });
        CHECK(init.has_value());

        const auto tl = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 2},
            {"method", "tools/list"},
        });
        CHECK(tl.has_value());
        if (tl.has_value()) {
            const auto& tools = (*tl)["result"]["tools"];
            CHECK(tools.is_array() && tools.size() == 19);
            bool found_explain = false;
            for (const auto& t : tools) {
                if (t["name"] == "telos_explain_contracts") {
                    found_explain = true;
                    CHECK(t["inputSchema"]["additionalProperties"] == false);
                }
            }
            CHECK(found_explain);
        }

        // Single-module inline S-expr with mutations
        const auto single_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 3},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_explain_contracts"},
                 {"arguments",
                  {
                      {"input", weak_abs_sexpr},
                      {"with_mutations", true},
                      {"max_examples", 3},
                      {"max_rejected", 2},
                      {"max_mutants", 16},
                  }},
             }},
        });
        CHECK(single_resp.has_value());
        if (single_resp.has_value()) {
            CHECK((*single_resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*single_resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            if (!inner.is_discarded() && inner.is_object() && inner.value("ok", false)) {
                CHECK(inner.contains("report") && inner["report"].is_object());
                CHECK(inner["report"]["ok"] == true);
                CHECK(inner["report"]["functions"].size() == 1);
                CHECK(!inner["report"]["functions"][0]["ambiguity_questions"].empty());
                CHECK(inner.contains("markdown") && inner["markdown"].is_string());
                CHECK(inner["markdown"].get<std::string>().find("weak_abs") != std::string::npos);
            } else {
                CHECK(false);
            }
        }

        // Single-module via `source` file path
        const auto file_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 4},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_explain_contracts"},
                 {"arguments",
                  {
                      {"source", clamp_path.string()},
                      {"fn", "clamp_pct"},
                  }},
             }},
        });
        CHECK(file_resp.has_value());
        if (file_resp.has_value()) {
            CHECK((*file_resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*file_resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner.value("ok", false));
            if (!inner.is_discarded() && inner.value("ok", false)) {
                CHECK(inner["report"]["functions"].size() == 1);
                CHECK(inner["report"]["functions"][0]["fn_name"] == "clamp_pct");
                CHECK(inner["markdown"].get<std::string>().find("clamp_pct") != std::string::npos);
            }
        }

        // Workspace mode via warm workspace_dir + module
        const auto ws_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 5},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_explain_contracts"},
                 {"arguments",
                  {
                      {"workspace_dir", ws_dir.string()},
                      {"module", "rate_calc"},
                  }},
             }},
        });
        CHECK(ws_resp.has_value());
        if (ws_resp.has_value()) {
            CHECK((*ws_resp)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*ws_resp)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded());
            if (!inner.is_discarded() && inner.value("ok", false)) {
                CHECK(inner["report"]["workspace_or_module"] == "rate_calc");
                CHECK(inner["report"]["functions"].size() == 1);
                CHECK(inner["report"]["functions"][0]["fn_name"] == "scaled_fee");
                CHECK(inner["markdown"].get<std::string>().find("scaled_fee") != std::string::npos);
            } else {
                CHECK(false);
            }
        }

        // Invalid call: both workspace_dir and input -> isError: true
        const auto bad_resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 6},
            {"method", "tools/call"},
            {"params",
             {
                 {"name", "telos_explain_contracts"},
                 {"arguments",
                  {
                      {"workspace_dir", ws_dir.string()},
                      {"input", clamp_sexpr},
                  }},
             }},
        });
        CHECK(bad_resp.has_value());
        if (bad_resp.has_value()) {
            CHECK((*bad_resp)["result"]["isError"] == true);
        }
    }
}

// ============================================================================
// Test 22: Task A2.4 — `--no-synth-invariants`, `telos synth-invariants`,
//          `telos ws synth-invariants`, MCP #19 `telos_synth_invariants`,
//          & `ir_version 12` struct refinement CLI E2E
// ============================================================================

void test_a2_4_synth_invariants_cli_ws_and_mcp19() {
    TempDirGuard tmp("telos_e2e_a2_4_synth_inv");

    // Invariant-free Houdini slice-bounds loop (u64 accumulator over (slice u8))
    const std::string slice_loop_sexpr = R"sexpr((module "synth_slice_e2e"
  (ir_version 6)
  (fn "fn:sum_bytes" (name "sum_bytes") (vis public) (export_c true)
    (params (s (slice u8))) (ret u64) (effects read_mem)
    (body
      (let acc u64 (u64 0))
      (let i i64 (i64 0))
      (while (lt (var i) (slice_len (var s)))
        (decreases (sub (slice_len (var s)) (var i)))
        (body
          (let b u64 (cast u64 (slice_index (var s) (var i))))
          (set acc (add (var acc) (var b)))
          (set i (add (var i) (i64 1)))))
      (ret (var acc))))
))sexpr";

    // Invariant-free Spacer relational loop (acc == 2 * n)
    const std::string spacer_loop_sexpr = R"sexpr((module "synth_spacer_e2e"
  (ir_version 6)
  (fn "fn:double_n" (name "double_n") (vis public) (export_c true)
    (params (n i64)) (ret i64) (effects pure)
    (requires (and (gte (var n) (i64 0)) (lte (var n) (i64 1000))))
    (ensures (eq (var result) (mul (var n) (i64 2))))
    (body
      (let i i64 (i64 0))
      (let acc i64 (i64 0))
      (while (lt (var i) (var n))
        (decreases (sub (var n) (var i)))
        (body
          (set acc (add (var acc) (i64 2)))
          (set i (add (var i) (i64 1)))))
      (ret (var acc))))
  (fn "fn:main" (name "main") (vis public) (export_c true)
    (params) (ret i64) (effects pure)
    (body
      (ret (call "fn:double_n" (i64 21)))))
  (test "t:double_5" (target "fn:double_n") (args (i64 5)) (expect (i64 10)))
))sexpr";

    // Unprovable loop (ensures result == 3 * n when body computes 2 * n)
    const std::string unprovable_loop_sexpr = R"sexpr((module "synth_bad_e2e"
  (ir_version 6)
  (fn "fn:bad_double" (name "bad_double") (vis public) (export_c true)
    (params (n i64)) (ret i64) (effects pure)
    (requires (and (gte (var n) (i64 0)) (lte (var n) (i64 100))))
    (ensures (eq (var result) (mul (var n) (i64 3))))
    (body
      (let i i64 (i64 0))
      (let acc i64 (i64 0))
      (while (lt (var i) (var n))
        (decreases (sub (var n) (var i)))
        (body
          (set acc (add (var acc) (i64 2)))
          (set i (add (var i) (i64 1)))))
      (ret (var acc))))
))sexpr";

    const auto slice_path = tmp.dir / "sum_bytes.telos";
    const auto spacer_path = tmp.dir / "double_n.telos";
    const auto bad_path = tmp.dir / "bad_double.telos";
    CHECK(write_text_file(slice_path, slice_loop_sexpr));
    CHECK(write_text_file(spacer_path, spacer_loop_sexpr));
    CHECK(write_text_file(bad_path, unprovable_loop_sexpr));

    // 22a. Single-module Houdini slice loop: --no-synth-invariants fails, default passes,
    //      synth-invariants --write materializes, then --no-synth-invariants passes!
    {
        const ProcResult r_no_synth = run_telos({
            "verify", "--allow-unkeyed", "--no-synth-invariants", "--input", slice_path.string(),
        });
        CHECK(r_no_synth.spawned && r_no_synth.exit_code != 0);

        const ProcResult r_synth = run_telos({
            "verify", "--allow-unkeyed", "--input", slice_path.string(),
        });
        CHECK(r_synth.spawned && r_synth.exit_code == 0);
        const auto j_synth = nlohmann::json::parse(r_synth.stdout_data, nullptr, false);
        CHECK(!j_synth.is_discarded() && j_synth.is_object());
        if (!j_synth.is_discarded() && j_synth.is_object()) {
            CHECK(j_synth["ok"] == true);
            CHECK(j_synth.contains("synthesized_invariants") &&
                  j_synth["synthesized_invariants"].is_array() &&
                  j_synth["synthesized_invariants"].size() == 1);
            CHECK(j_synth["report"].contains("synthesized_invariants"));
            if (j_synth["synthesized_invariants"].is_array() &&
                !j_synth["synthesized_invariants"].empty()) {
                const auto& si = j_synth["synthesized_invariants"][0];
                CHECK(si["function_id"] == "fn:sum_bytes");
                CHECK(si["engine"] == "houdini");
                CHECK(si["invariants_sexpr"].is_array() && !si["invariants_sexpr"].empty());
            }
        }

        // Dry-run synth-invariants (without --write) does NOT mutate file
        const std::string before_dry = read_text_file(slice_path);
        const ProcResult r_dry = run_telos({
            "synth-invariants", "--input", slice_path.string(), "--json",
        });
        CHECK(r_dry.spawned && r_dry.exit_code == 0);
        const auto j_dry = nlohmann::json::parse(r_dry.stdout_data, nullptr, false);
        CHECK(!j_dry.is_discarded() && j_dry.is_object());
        if (!j_dry.is_discarded() && j_dry.is_object()) {
            CHECK(j_dry["ok"] == true);
            CHECK(j_dry["written"] == false);
            CHECK(j_dry["loops_synthesized"] == 1);
        }
        CHECK(read_text_file(slice_path) == before_dry);

        // Materialize with --write
        const ProcResult r_write = run_telos({
            "synth-invariants", "--input", slice_path.string(), "--write", "--json",
        });
        CHECK(r_write.spawned && r_write.exit_code == 0);
        const auto j_write = nlohmann::json::parse(r_write.stdout_data, nullptr, false);
        CHECK(!j_write.is_discarded() && j_write.is_object());
        if (!j_write.is_discarded() && j_write.is_object()) {
            CHECK(j_write["ok"] == true);
            CHECK(j_write["written"] == true);
            CHECK(j_write["loops_synthesized"] == 1);
            CHECK(j_write["synthesized_invariants"].is_array() &&
                  j_write["synthesized_invariants"].size() == 1);
        }

        // After materialization, verify --no-synth-invariants MUST PASS!
        const ProcResult r_after = run_telos({
            "verify", "--allow-unkeyed", "--no-synth-invariants", "--input", slice_path.string(),
        });
        CHECK(r_after.spawned && r_after.exit_code == 0);
        const auto j_after = nlohmann::json::parse(r_after.stdout_data, nullptr, false);
        CHECK(!j_after.is_discarded() && j_after.value("ok", false));
        CHECK(!j_after.contains("synthesized_invariants"));
    }

    // 22b. Single-module Spacer relational loop (acc == 2 * n) + run/build/test --no-synth-invariants
    {
        const ProcResult r_no_synth = run_telos({
            "verify", "--allow-unkeyed", "--no-synth-invariants", "--input", spacer_path.string(),
        });
        CHECK(r_no_synth.spawned && r_no_synth.exit_code != 0);

        const ProcResult r_run_no = run_telos({
            "run", "--no-synth-invariants", "--input", spacer_path.string(),
        });
        CHECK(r_run_no.spawned && r_run_no.exit_code != 0);

        const ProcResult r_run_ok = run_telos({
            "run", "--input", spacer_path.string(),
        });
        CHECK(r_run_ok.spawned && r_run_ok.exit_code == 42);

        const ProcResult r_test_no = run_telos({
            "test", "--no-synth-invariants", "--input", spacer_path.string(),
        });
        CHECK(r_test_no.spawned && r_test_no.exit_code != 0);

        const ProcResult r_build_no = run_telos({
            "build", "--no-synth-invariants", "--input", spacer_path.string(),
            "--emit-ir", (tmp.dir / "should_not_exist.ll").string(),
        });
        CHECK(r_build_no.spawned && r_build_no.exit_code != 0);

        const ProcResult r_synth = run_telos({
            "verify", "--allow-unkeyed", "--input", spacer_path.string(),
        });
        CHECK(r_synth.spawned && r_synth.exit_code == 0);
        const auto j_synth = nlohmann::json::parse(r_synth.stdout_data, nullptr, false);
        CHECK(!j_synth.is_discarded() && j_synth.is_object());
        if (!j_synth.is_discarded() && j_synth.is_object()) {
            CHECK(j_synth["ok"] == true);
            CHECK(j_synth.contains("synthesized_invariants") &&
                  j_synth["synthesized_invariants"].is_array() &&
                  j_synth["synthesized_invariants"].size() == 1);
            if (j_synth["synthesized_invariants"].is_array() &&
                !j_synth["synthesized_invariants"].empty()) {
                const std::string eng =
                    j_synth["synthesized_invariants"][0]["engine"].get<std::string>();
                CHECK(eng == "spacer" || eng == "hybrid");
            }
        }

        const ProcResult r_write = run_telos({
            "synth-invariants", "--input", spacer_path.string(), "--write", "--timeout-ms", "4000",
        });
        CHECK(r_write.spawned && r_write.exit_code == 0);
        const auto j_write = nlohmann::json::parse(r_write.stdout_data, nullptr, false);
        CHECK(!j_write.is_discarded() && j_write.value("ok", false));
        CHECK(!j_write.is_discarded() && j_write.value("written", false));
        CHECK(!j_write.is_discarded() && j_write.value("loops_synthesized", 0) == 1);

        // After materialization, verify --no-synth-invariants MUST PASS!
        const ProcResult r_after = run_telos({
            "verify", "--allow-unkeyed", "--no-synth-invariants", "--input", spacer_path.string(),
        });
        CHECK(r_after.spawned && r_after.exit_code == 0);

        // Unprovable loop must fail with exit code 2 and ZERO disk mutation
        const std::string bad_before = read_text_file(bad_path);
        const ProcResult r_bad = run_telos({
            "synth-invariants", "--input", bad_path.string(), "--write",
        });
        CHECK(r_bad.spawned && r_bad.exit_code == 2);
        CHECK(read_text_file(bad_path) == bad_before);
    }

    // 22c. Workspace `telos ws synth-invariants --dir <ws> --write` across multi-module workspace
    auto create_synth_workspace = [&](const std::filesystem::path& ws_dir) {
        std::filesystem::create_directories(ws_dir / "src");
        CHECK(write_text_file(ws_dir / "telos.workspace.json", R"({
  "schema_version": 1,
  "workspace_name": "synth_ws",
  "default_format": "sexpr",
  "modules": [
    { "name": "math_loops", "path": "src/math_loops.telos" },
    { "name": "slice_app", "path": "src/slice_app.telos" }
  ]
})"));
        CHECK(write_text_file(ws_dir / "src" / "math_loops.telos", R"sexpr((module "math_loops"
  (ir_version 6)
  (fn "fn:double_n" (name "double_n") (vis public) (export_c false)
    (params (n i64)) (ret i64) (effects pure)
    (requires (and (gte (var n) (i64 0)) (lte (var n) (i64 500))))
    (ensures (eq (var result) (mul (var n) (i64 2))))
    (body
      (let i i64 (i64 0))
      (let acc i64 (i64 0))
      (while (lt (var i) (var n))
        (decreases (sub (var n) (var i)))
        (body
          (set acc (add (var acc) (i64 2)))
          (set i (add (var i) (i64 1)))))
      (ret (var acc))))
))sexpr"));
        CHECK(write_text_file(ws_dir / "src" / "slice_app.telos", R"sexpr((module "slice_app"
  (ir_version 6)
  (import "math_loops" (as "ml"))
  (fn "fn:sum_and_double" (name "sum_and_double") (vis public) (export_c true)
    (params (s (slice u8)) (n i64)) (ret u64) (effects read_mem)
    (requires (and (gte (var n) (i64 0)) (lte (var n) (i64 100))))
    (body
      (let d i64 (call "ml::fn:double_n" (var n)))
      (let acc u64 (cast u64 (var d)))
      (let i i64 (i64 0))
      (while (lt (var i) (slice_len (var s)))
        (decreases (sub (slice_len (var s)) (var i)))
        (body
          (let b u64 (cast u64 (slice_index (var s) (var i))))
          (set acc (add (var acc) (var b)))
          (set i (add (var i) (i64 1)))))
      (ret (var acc))))
))sexpr"));
    };

    const auto ws_cli_dir = tmp.dir / "ws_synth_cli";
    create_synth_workspace(ws_cli_dir);
    {
        // Fails without synthesis
        const ProcResult r_no = run_telos({
            "ws", "verify", "--dir", ws_cli_dir.string(), "--no-synth-invariants",
        });
        CHECK(r_no.spawned && r_no.exit_code == 2);

        // Passes with default synthesis (and warms l3kvg proof cache!)
        const ProcResult r_ok = run_telos({
            "ws", "verify", "--dir", ws_cli_dir.string(),
        });
        CHECK(r_ok.spawned && r_ok.exit_code == 0);
        const auto j_ok = nlohmann::json::parse(r_ok.stdout_data, nullptr, false);
        CHECK(!j_ok.is_discarded() && j_ok.is_object());
        if (!j_ok.is_discarded() && j_ok.is_object()) {
            CHECK(j_ok["ok"] == true);
            CHECK(j_ok.contains("synthesized_invariants") &&
                  j_ok["synthesized_invariants"].is_array() &&
                  j_ok["synthesized_invariants"].size() == 2);
        }

        // Materialize across workspace atomically (must still find both loops even after warm verify!)
        const ProcResult r_ws_synth = run_telos({
            "ws", "synth-invariants", "--dir", ws_cli_dir.string(), "--write", "--json",
        });
        CHECK(r_ws_synth.spawned && r_ws_synth.exit_code == 0);
        const auto j_ws = nlohmann::json::parse(r_ws_synth.stdout_data, nullptr, false);
        CHECK(!j_ws.is_discarded() && j_ws.is_object());
        if (!j_ws.is_discarded() && j_ws.is_object()) {
            CHECK(j_ws["ok"] == true);
            CHECK(j_ws["written"] == true);
            CHECK(j_ws["loops_synthesized"] == 2);
            CHECK(j_ws["modules_updated"].is_array() && j_ws["modules_updated"].size() == 2);
            CHECK(j_ws["synthesized_invariants"].is_array() &&
                  j_ws["synthesized_invariants"].size() == 2);
        }

        // Now `telos ws verify --no-synth-invariants` MUST PASS!
        const ProcResult r_after = run_telos({
            "ws", "verify", "--dir", ws_cli_dir.string(), "--no-synth-invariants",
        });
        CHECK(r_after.spawned && r_after.exit_code == 0);
        const auto j_after = nlohmann::json::parse(r_after.stdout_data, nullptr, false);
        CHECK(!j_after.is_discarded() && j_after.value("ok", false));
    }

    // 22d. MCP #19 `telos_synth_invariants` + `auto_synth_invariants` toggle on MCP tools
    const auto ws_mcp_dir = tmp.dir / "ws_synth_mcp";
    create_synth_workspace(ws_mcp_dir);
    const auto mcp_single_file = tmp.dir / "mcp_slice_write.telos";
    CHECK(write_text_file(mcp_single_file, slice_loop_sexpr));
    {
        McpSession mcp;
        CHECK(mcp.start({"--allow-unkeyed"}, /*use_mcp_subcommand=*/true));

        const auto init = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 1},
            {"method", "initialize"},
            {"params", {{"protocolVersion", "2024-11-05"}, {"clientInfo", {{"name", "a2-4-e2e"}}}}},
        });
        CHECK(init.has_value());

        // tools/list -> 19 tools including telos_synth_invariants & auto_synth_invariants property
        const auto tl = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 2},
            {"method", "tools/list"},
        });
        CHECK(tl.has_value());
        if (tl.has_value()) {
            const auto& tools = (*tl)["result"]["tools"];
            CHECK(tools.is_array() && tools.size() == 19);
            bool found_synth_tool = false;
            bool verify_has_toggle = false;
            bool ws_verify_has_toggle = false;
            for (const auto& t : tools) {
                const std::string name = t["name"].get<std::string>();
                if (name == "telos_synth_invariants") {
                    found_synth_tool = true;
                    CHECK(t["inputSchema"]["additionalProperties"] == false);
                } else if (name == "telos_verify") {
                    verify_has_toggle =
                        t["inputSchema"]["properties"].contains("auto_synth_invariants");
                } else if (name == "telos_ws_verify") {
                    ws_verify_has_toggle =
                        t["inputSchema"]["properties"].contains("auto_synth_invariants");
                }
            }
            CHECK(found_synth_tool);
            CHECK(verify_has_toggle);
            CHECK(ws_verify_has_toggle);
        }

        // telos_verify with auto_synth_invariants: false -> ok: false
        const auto v_no = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 3},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_verify"},
              {"arguments", {{"input", spacer_loop_sexpr}, {"auto_synth_invariants", false}}}}},
        });
        CHECK(v_no.has_value());
        if (v_no.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*v_no)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == false);
        }

        // telos_synth_invariants single-module inline (write: false) -> returns updated_source
        std::string updated_source;
        const auto s_inline = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 4},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_synth_invariants"},
              {"arguments", {{"input", spacer_loop_sexpr}, {"write", false}}}}},
        });
        CHECK(s_inline.has_value());
        if (s_inline.has_value()) {
            CHECK((*s_inline)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*s_inline)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner.is_object());
            if (!inner.is_discarded() && inner.is_object()) {
                CHECK(inner["ok"] == true);
                CHECK(inner["written"] == false);
                CHECK(inner["loops_synthesized"] == 1);
                CHECK(inner["synthesized_invariants"].is_array() &&
                      inner["synthesized_invariants"].size() == 1);
                CHECK(inner["updated_source"].is_string() &&
                      !inner["updated_source"].get<std::string>().empty());
                updated_source = inner["updated_source"].get<std::string>();
                CHECK(updated_source.find("(invariant ") != std::string::npos);
            }
        }

        // Feeding updated_source back into telos_verify with auto_synth_invariants: false MUST PASS!
        if (!updated_source.empty()) {
            const auto v_mat = mcp.rpc_call({
                {"jsonrpc", "2.0"},
                {"id", 5},
                {"method", "tools/call"},
                {"params",
                 {{"name", "telos_verify"},
                  {"arguments", {{"input", updated_source}, {"auto_synth_invariants", false}}}}},
            });
            CHECK(v_mat.has_value());
            if (v_mat.has_value()) {
                const auto inner = nlohmann::json::parse(
                    (*v_mat)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
                CHECK(!inner.is_discarded() && inner["ok"] == true);
            }
        }

        // telos_synth_invariants single-module file path with write: true
        const auto s_file = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 6},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_synth_invariants"},
              {"arguments", {{"input", mcp_single_file.string()}, {"write", true}}}}},
        });
        CHECK(s_file.has_value());
        if (s_file.has_value()) {
            CHECK((*s_file)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*s_file)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner.value("ok", false));
            CHECK(!inner.is_discarded() && inner.value("written", false));
            CHECK(!inner.is_discarded() && inner.value("loops_synthesized", 0) == 1);
        }
        {
            const ProcResult r_chk = run_telos({
                "verify", "--allow-unkeyed", "--no-synth-invariants", "--input",
                mcp_single_file.string(),
            });
            CHECK(r_chk.spawned && r_chk.exit_code == 0);
        }

        // telos_synth_invariants workspace mode with write: true -> atomic patch commit!
        const auto s_ws = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 7},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_synth_invariants"},
              {"arguments", {{"workspace_dir", ws_mcp_dir.string()}, {"write", true}}}}},
        });
        CHECK(s_ws.has_value());
        if (s_ws.has_value()) {
            CHECK((*s_ws)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*s_ws)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner.is_object());
            if (!inner.is_discarded() && inner.is_object()) {
                CHECK(inner["ok"] == true);
                CHECK(inner["written"] == true);
                CHECK(inner["loops_synthesized"] == 2);
                CHECK(inner["modules_updated"].is_array() && inner["modules_updated"].size() == 2);
            }
        }

        // telos_ws_verify with auto_synth_invariants: false MUST PASS after materialization!
        const auto v_ws = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 8},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_ws_verify"},
              {"arguments",
               {{"workspace_dir", ws_mcp_dir.string()}, {"auto_synth_invariants", false}}}}},
        });
        CHECK(v_ws.has_value());
        if (v_ws.has_value()) {
            const auto inner = nlohmann::json::parse(
                (*v_ws)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner["ok"] == true);
        }
    }

    // 22e. `ir_version 12` struct refinement module end-to-end through `telos verify` + `telos explain --json`
    const std::string v12_refined_sexpr = R"sexpr((module "v12_refined_e2e"
  (ir_version 12)
  (struct "Range" (vis public)
    (field lo i64)
    (field hi i64)
    (invariant (gte (var lo) (i64 0)) (lte (var lo) (var hi))))
  (fn "fn:range_width" (name "range_width") (vis public) (export_c false)
    (params (r (struct "Range"))) (ret i64) (effects pure)
    (ensures (gte (var result) (i64 0)))
    (body
      (ret (sub (field (var r) hi) (field (var r) lo)))))
  (fn "fn:make_unit_range" (name "make_unit_range") (vis public) (export_c false)
    (params (x i64)) (ret (struct "Range")) (effects pure)
    (requires (gte (var x) (i64 0)))
    (body
      (ret (struct_init "Range" (var x) (var x)))))
))sexpr";
    const auto v12_path = tmp.dir / "v12_refined.telos";
    CHECK(write_text_file(v12_path, v12_refined_sexpr));
    {
        const ProcResult r_ver = run_telos({
            "verify", "--allow-unkeyed", "--input", v12_path.string(),
        });
        CHECK(r_ver.spawned && r_ver.exit_code == 0);
        const auto j_ver = nlohmann::json::parse(r_ver.stdout_data, nullptr, false);
        CHECK(!j_ver.is_discarded() && j_ver.value("ok", false));

        const ProcResult r_exp = run_telos({
            "explain", "--input", v12_path.string(), "--json",
        });
        CHECK(r_exp.spawned && r_exp.exit_code == 0);
        const auto j_exp = nlohmann::json::parse(r_exp.stdout_data, nullptr, false);
        CHECK(!j_exp.is_discarded() && j_exp.is_object());
        if (!j_exp.is_discarded() && j_exp.is_object()) {
            CHECK(j_exp["ok"] == true);
            CHECK(j_exp["functions"].is_array() && j_exp["functions"].size() == 2);
            if (j_exp["functions"].size() == 2) {
                const auto& f0 = j_exp["functions"][0];
                CHECK(f0["fn_name"] == "range_width");
                CHECK(f0["requires_english"].is_array() && f0["requires_english"].size() == 2);
                CHECK(f0["ensures_english"].is_array() && !f0["ensures_english"].empty());
                const auto& f1 = j_exp["functions"][1];
                CHECK(f1["fn_name"] == "make_unit_range");
                CHECK(f1["strength"] == "strong");
                CHECK(f1["ensures_english"].is_array() && f1["ensures_english"].size() == 2);
            }
        }
    }
}

// ============================================================================
// Test 23: Milestone B1.5 — Graph Safety Gates CLI / Workspace / MCP Wiring
// ============================================================================

void test_b1_5_graph_gates_cli_ws_and_mcp() {
    TempDirGuard tmp("telos_e2e_b1_5_graph_gates");

    // 23a. `telos verify --json`: emits "graph_gates" telemetry, rejects secret-branching
    //      (constant_time true) module with ConstantTimeViolation by default, and passes with
    //      `--no-constant-time`.
    {
        const std::string ct_bad_sexpr = R"sexpr((module "ct_cli_e2e"
  (ir_version 13)
  (fn "fn:bad_ct" (name "bad_ct") (export_c true) (vis public) (constant_time true)
    (params (k i64)) (ret i32) (effects pure)
    (body
      (if (eq (var k) (i64 0))
        (then (ret (i32 1)))
        (else (ret (i32 0))))))
))sexpr";
        const auto ct_path = tmp.dir / "ct_bad.telos";
        CHECK(write_text_file(ct_path, ct_bad_sexpr));

        // Default strict_constant_time = true -> exit 2, ConstantTimeViolation + graph_gates
        const ProcResult r_fail = run_telos({
            "verify", "--json", "--allow-unkeyed", "--input", ct_path.string(),
        });
        CHECK(r_fail.spawned && r_fail.exit_code == 2);
        const auto jf = nlohmann::json::parse(r_fail.stdout_data, nullptr, false);
        CHECK(!jf.is_discarded() && jf.is_object());
        if (!jf.is_discarded() && jf.is_object()) {
            CHECK(jf["ok"] == false);
            CHECK(jf.contains("report") && jf["report"].is_object());
            CHECK(jf["report"].contains("graph_gates") && jf["report"]["graph_gates"].is_object());
            if (jf["report"].contains("graph_gates") && jf["report"]["graph_gates"].is_object()) {
                const auto& gg = jf["report"]["graph_gates"];
                CHECK(gg["constant_time_violations"].get<size_t>() >= 1);
                CHECK(gg["constant_time_fns_verified"].get<size_t>() == 0);
                CHECK(gg["cdg_edges_materialized"].get<size_t>() > 0);
                CHECK(gg.contains("provenance_findings") && gg["provenance_findings"].is_array());
                CHECK(gg.contains("lock_hazard_findings") && gg["lock_hazard_findings"].is_array());
                CHECK(gg.contains("hot_loop_findings") && gg["hot_loop_findings"].is_array());
            }
            bool saw_ct = false;
            for (const auto& d : jf["diagnostics"]) {
                if (d.contains("code") && d["code"] == "ConstantTimeViolation") {
                    saw_ct = true;
                }
            }
            CHECK(saw_ct);
        }

        // Opt-out via --no-constant-time -> exit 0, still emits graph_gates telemetry
        const ProcResult r_ok = run_telos({
            "verify", "--json", "--allow-unkeyed", "--no-constant-time", "--input",
            ct_path.string(),
        });
        CHECK(r_ok.spawned && r_ok.exit_code == 0);
        const auto jo = nlohmann::json::parse(r_ok.stdout_data, nullptr, false);
        CHECK(!jo.is_discarded() && jo.is_object());
        if (!jo.is_discarded() && jo.is_object()) {
            CHECK(jo["ok"] == true);
            CHECK(jo["report"].contains("graph_gates") && jo["report"]["graph_gates"].is_object());
            if (jo["report"].contains("graph_gates")) {
                CHECK(jo["report"]["graph_gates"]["constant_time_violations"].get<size_t>() >= 1);
            }
        }

        // Invalid --max-stack-depth / --max-coupling -> exit 1 with clear error
        const ProcResult r_bad_sd = run_telos({
            "verify", "--allow-unkeyed", "--max-stack-depth", "-1", "--input", ct_path.string(),
        });
        CHECK(r_bad_sd.spawned && r_bad_sd.exit_code == 1);
        CHECK(r_bad_sd.stderr_data.find("--max-stack-depth") != std::string::npos);

        const ProcResult r_bad_cp = run_telos({
            "verify", "--allow-unkeyed", "--max-coupling", "abc", "--input", ct_path.string(),
        });
        CHECK(r_bad_cp.spawned && r_bad_cp.exit_code == 1);
        CHECK(r_bad_cp.stderr_data.find("--max-coupling") != std::string::npos);
    }

    // 23b. `telos ws verify --max-stack-depth 1` rejects 3-deep call chain with
    //      StackDepthBudgetExceeded, and `--max-stack-depth 5` passes with graph_gates.
    {
        const auto ws_dir = tmp.dir / "ws_stack_depth";
        std::filesystem::create_directories(ws_dir / "src");
        CHECK(write_text_file(ws_dir / "telos.workspace.json", R"({
  "schema_version": 1,
  "workspace_name": "stack_depth_ws",
  "default_format": "sexpr",
  "modules": [
    { "name": "depth_lib", "path": "src/depth_lib.telos" },
    { "name": "depth_app", "path": "src/depth_app.telos" }
  ]
})"));
        CHECK(write_text_file(ws_dir / "src" / "depth_lib.telos", R"sexpr((module "depth_lib"
  (ir_version 13)
  (fn "fn:leaf" (name "leaf") (vis public) (export_c false)
    (params (x i64)) (ret i64) (effects pure)
    (body (ret (var x))))
))sexpr"));
        CHECK(write_text_file(ws_dir / "src" / "depth_app.telos", R"sexpr((module "depth_app"
  (ir_version 13)
  (import "depth_lib" (as "lib"))
  (fn "fn:mid" (name "mid") (vis private) (export_c false)
    (params (x i64)) (ret i64) (effects pure)
    (body (ret (call "lib::fn:leaf" (var x)))))
  (fn "fn:entry" (name "entry") (vis public) (export_c true)
    (params (x i64)) (ret i64) (effects pure)
    (body (ret (call "fn:mid" (var x)))))
))sexpr"));

        const ProcResult r_fail = run_telos({
            "ws", "verify", "--dir", ws_dir.string(), "--json", "--max-stack-depth", "1",
        });
        CHECK(r_fail.spawned && r_fail.exit_code == 2);
        const auto jf = nlohmann::json::parse(r_fail.stdout_data, nullptr, false);
        CHECK(!jf.is_discarded() && jf.is_object());
        if (!jf.is_discarded() && jf.is_object()) {
            CHECK(jf["ok"] == false);
            CHECK(jf["report"].contains("graph_gates") && jf["report"]["graph_gates"].is_object());
            if (jf["report"].contains("graph_gates")) {
                CHECK(jf["report"]["graph_gates"]["max_call_depth"].get<size_t>() == 3);
            }
            bool saw_depth = false;
            for (const auto& d : jf["diagnostics"]) {
                if (d.contains("code") && d["code"] == "StackDepthBudgetExceeded") {
                    saw_depth = true;
                }
            }
            CHECK(saw_depth);
        }

        const ProcResult r_ok = run_telos({
            "ws", "verify", "--dir", ws_dir.string(), "--json", "--max-stack-depth", "5",
        });
        CHECK(r_ok.spawned && r_ok.exit_code == 0);
        const auto jo = nlohmann::json::parse(r_ok.stdout_data, nullptr, false);
        CHECK(!jo.is_discarded() && jo.is_object());
        if (!jo.is_discarded() && jo.is_object()) {
            CHECK(jo["ok"] == true);
            CHECK(jo["report"].contains("graph_gates") && jo["report"]["graph_gates"].is_object());
            if (jo["report"].contains("graph_gates")) {
                CHECK(jo["report"]["graph_gates"]["max_call_depth"].get<size_t>() == 3);
            }
        }

        // Failing `telos ws patch --json --max-stack-depth 1` MUST still surface report.graph_gates
        const auto patch_path = tmp.dir / "ws_patch_fail.json";
        CHECK(write_text_file(patch_path, R"({"module_patches":{}})"));
        const ProcResult r_pfail = run_telos({
            "ws", "patch", "--dir", ws_dir.string(), "--patch", patch_path.string(),
            "--dry-run", "--json", "--max-stack-depth", "1",
        });
        CHECK(r_pfail.spawned && r_pfail.exit_code == 2);
        const auto jpf = nlohmann::json::parse(r_pfail.stdout_data, nullptr, false);
        CHECK(!jpf.is_discarded() && jpf.is_object());
        if (!jpf.is_discarded() && jpf.is_object()) {
            CHECK(jpf["ok"] == false);
            CHECK(jpf.contains("report") && jpf["report"].is_object());
            CHECK(jpf["report"].contains("graph_gates") && jpf["report"]["graph_gates"].is_object());
            if (jpf["report"].contains("graph_gates")) {
                CHECK(jpf["report"]["graph_gates"]["max_call_depth"].get<size_t>() == 3);
            }
        }
    }

    // 23c. MCP `telos_verify`: returns "graph_gates" telemetry and rejects hot-loop alloc module
    //      when `strict_hot_loop_hazards: true` (while passing by default), plus schema check.
    {
        const std::string hot_loop_sexpr = R"sexpr((module "hot_loop_mcp_e2e"
  (ir_version 13)
  (fn "fn:loop_alloc" (name "loop_alloc") (export_c true) (vis public)
    (params (n i64)) (ret i64) (effects alloc)
    (requires (and (gte (var n) (i64 0)) (lte (var n) (i64 100))))
    (body
      (let i i64 (i64 0))
      (let acc i64 (i64 0))
      (while (lt (var i) (var n))
        (invariant (and (gte (var i) (i64 0)) (lte (var i) (var n))))
        (decreases (sub (var n) (var i)))
        (body
          (let br (result (box i64) i32) (box_new i64 (var i)))
          (match (var br)
            (arm "Ok" b (set acc (deref (var b))))
            (arm "Err" _ (set acc (i64 -1))))
          (set i (add (var i) (i64 1)))))
      (ret (var acc))))
))sexpr";

        McpSession mcp;
        CHECK(mcp.start({"--allow-unkeyed"}, /*use_mcp_subcommand=*/true));

        const auto init = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 1},
            {"method", "initialize"},
            {"params", {{"protocolVersion", "2024-11-05"}, {"clientInfo", {{"name", "b1-5-e2e"}}}}},
        });
        CHECK(init.has_value());

        // Verify schema properties on telos_verify, telos_ws_verify, telos_ws_patch
        const auto tl = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 2},
            {"method", "tools/list"},
        });
        CHECK(tl.has_value());
        if (tl.has_value()) {
            int checked_tools = 0;
            for (const auto& t : (*tl)["result"]["tools"]) {
                const std::string name = t["name"].get<std::string>();
                if (name == "telos_verify" || name == "telos_ws_verify" || name == "telos_ws_patch") {
                    ++checked_tools;
                    const auto& props = t["inputSchema"]["properties"];
                    CHECK(props.contains("strict_constant_time"));
                    CHECK(props.contains("strict_mutual_recursion"));
                    CHECK(props.contains("strict_lock_hazards"));
                    CHECK(props.contains("strict_lock_blocking"));
                    CHECK(props.contains("strict_lock_alloc"));
                    CHECK(props.contains("strict_hot_loop_hazards"));
                    CHECK(props.contains("max_stack_depth"));
                    CHECK(props.contains("max_modref_clusters"));
                }
            }
            CHECK(checked_tools == 3);
        }

        // Default strict_hot_loop_hazards = false -> passes and reports hot_loop_hazards >= 1
        const auto v_def = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 3},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_verify"},
              {"arguments", {{"input", hot_loop_sexpr}}}}},
        });
        CHECK(v_def.has_value());
        if (v_def.has_value()) {
            CHECK((*v_def)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*v_def)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner.is_object());
            if (!inner.is_discarded() && inner.is_object()) {
                CHECK(inner["ok"] == true);
                CHECK(inner["report"].contains("graph_gates") &&
                      inner["report"]["graph_gates"].is_object());
                if (inner["report"].contains("graph_gates")) {
                    const auto& gg = inner["report"]["graph_gates"];
                    CHECK(gg["hot_loop_hazards"].get<size_t>() >= 1);
                    CHECK(gg["hot_loop_findings"].is_array() && !gg["hot_loop_findings"].empty());
                }
            }
        }

        // strict_hot_loop_hazards = true -> rejects with HotLoopHazard
        const auto v_strict = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 4},
            {"method", "tools/call"},
            {"params",
             {{"name", "telos_verify"},
              {"arguments",
               {{"input", hot_loop_sexpr}, {"strict_hot_loop_hazards", true}}}}},
        });
        CHECK(v_strict.has_value());
        if (v_strict.has_value()) {
            CHECK((*v_strict)["result"]["isError"] == false);
            const auto inner = nlohmann::json::parse(
                (*v_strict)["result"]["content"][0]["text"].get<std::string>(), nullptr, false);
            CHECK(!inner.is_discarded() && inner.is_object());
            if (!inner.is_discarded() && inner.is_object()) {
                CHECK(inner["ok"] == false);
                CHECK(inner["report"].contains("graph_gates") &&
                      inner["report"]["graph_gates"].is_object());
                bool saw_hot_loop = false;
                for (const auto& d : inner["diagnostics"]) {
                    if (d.contains("code") && d["code"] == "HotLoopHazard") {
                        saw_hot_loop = true;
                    }
                }
                CHECK(saw_hot_loop);
            }
        }
    }
}

}  // namespace

int main() {
    // Ignore SIGPIPE so oversized writes or closed child pipes never abort the test runner
    signal(SIGPIPE, SIG_IGN);

    test_cli_schema_and_fmt();
    test_cli_verify_repair_and_key_policy();
    test_cli_patch_run_and_build();
    test_mcp_stdio_agent_self_repair_loop();
    test_mcp_sealing_policy_and_validation();
    test_cli_m2_contracts_loops_test_and_synth();
    test_mcp_m2_agent_proof_repair_and_test_synthesis_loop();
    test_cli_mutate_and_verify_ambiguity_gate();
    test_cli_verify_v3_security_and_slice_build();
    test_mcp_ten_tools_and_mutate_audit_loop();
    test_m4_task0_housekeeping_cli_and_mcp();
    test_cli_m4_concurrency_and_multithreaded_build();
    test_mcp_m4_concurrency_verify_and_jit();
    test_cli_m5a_workspace_lifecycle();
    test_mcp_m5a_fifteen_tools_warm_workspace_loop();
    test_m5a_antigravity_plugin_integrity();
    test_m5b_ws_run_depfile_mcp16_and_cmake_macros();
    test_m6a_cross_ws_deps_lockfile_mcp17_and_onboarding();
    test_m6_v6_generics_cli_verify_and_run();
    test_m7_ws_lto_build_cache_and_manifest();
    test_a1_3_explain_cli_ws_and_mcp18();
    test_a2_4_synth_invariants_cli_ws_and_mcp19();
    test_b1_5_graph_gates_cli_ws_and_mcp();

    std::cout << "test_telos_e2e: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
