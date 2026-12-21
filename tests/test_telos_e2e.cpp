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

    bool start(const std::vector<std::string>& extra_args) {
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
            CHECK((*resp)["result"]["serverInfo"]["version"] == "0.2.0");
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

    // 4d. tools/list — assert all 9 tools present
    {
        const auto resp = mcp.rpc_call({
            {"jsonrpc", "2.0"},
            {"id", 5},
            {"method", "tools/list"},
        });
        CHECK(resp.has_value());
        if (resp.has_value()) {
            const auto& tools = (*resp)["result"]["tools"];
            CHECK(tools.is_array() && tools.size() == 9);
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

    std::cout << "test_telos_e2e: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
