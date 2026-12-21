#include "telos/codec.hpp"
#include "telos/graph_lower.hpp"
#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/synth_profile.hpp"
#include "telos/verifier.hpp"

#include "buffer_view.hpp"
#include "dendron/synth.hpp"

#include <nlohmann/json.hpp>

#include <algorithm>
#include <array>
#include <cctype>
#include <cerrno>
#include <chrono>
#include <csignal>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <exception>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <thread>
#include <unistd.h>
#include <utility>
#include <vector>

namespace {

using Json = nlohmann::json;
using OrderedJson = nlohmann::ordered_json;

inline constexpr size_t kMaxMcpLineBytes = 1048576;  // 1 MiB
inline constexpr size_t kMaxMcpJsonNestingDepth =
    static_cast<size_t>(telos::kMaxIrDepth) * 4 + 64;
inline constexpr size_t kMaxKeyFileBytes = 65536;
inline constexpr const char* kTelosVersion = "0.1.0";

bool check_mcp_json_nesting(std::string_view line, size_t max_depth) noexcept {
    bool in_string = false;
    bool escaped = false;
    size_t depth = 0;

    for (const char c : line) {
        if (in_string) {
            if (escaped) {
                escaped = false;
            } else if (c == '\\') {
                escaped = true;
            } else if (c == '"') {
                in_string = false;
            }
            continue;
        }
        if (c == '"') {
            in_string = true;
        } else if (c == '{' || c == '[') {
            ++depth;
            if (depth > max_depth) {
                return false;
            }
        } else if (c == '}' || c == ']') {
            if (depth > 0) {
                --depth;
            }
        }
    }
    return true;
}

int64_t current_time_ms() {
    using namespace std::chrono;
    return duration_cast<milliseconds>(system_clock::now().time_since_epoch()).count();
}

std::string trim_whitespace(std::string_view sv) {
    size_t start = 0;
    while (start < sv.size() &&
           (sv[start] == ' ' || sv[start] == '\t' || sv[start] == '\r' || sv[start] == '\n')) {
        ++start;
    }
    size_t end = sv.size();
    while (end > start &&
           (sv[end - 1] == ' ' || sv[end - 1] == '\t' || sv[end - 1] == '\r' || sv[end - 1] == '\n')) {
        --end;
    }
    return std::string(sv.substr(start, end - start));
}

bool has_extension_ci(std::string_view path, std::string_view ext) noexcept {
    if (path.size() < ext.size()) {
        return false;
    }
    const std::string_view tail = path.substr(path.size() - ext.size());
    for (size_t i = 0; i < ext.size(); ++i) {
        const auto a = static_cast<unsigned char>(tail[i]);
        const auto b = static_cast<unsigned char>(ext[i]);
        if (std::tolower(a) != std::tolower(b)) {
            return false;
        }
    }
    return true;
}

bool has_text_telos_extension(std::string_view path) noexcept {
    return has_extension_ci(path, ".telos") || has_extension_ci(path, ".sexpr") ||
           has_extension_ci(path, ".json");
}

bool has_lite3_module_extension(std::string_view path) noexcept {
    return has_extension_ci(path, ".l3") || has_extension_ci(path, ".lite3");
}

bool has_nul_byte(std::span<const uint8_t> bytes) noexcept {
    return std::find(bytes.begin(), bytes.end(), static_cast<uint8_t>(0)) != bytes.end();
}

bool looks_like_text_telos(std::span<const uint8_t> bytes) noexcept {
    if (has_nul_byte(bytes)) {
        return false;
    }
    size_t i = 0;
    while (i < bytes.size() &&
           (bytes[i] == ' ' || bytes[i] == '\t' || bytes[i] == '\r' || bytes[i] == '\n')) {
        ++i;
    }
    if (i >= bytes.size()) {
        return false;
    }
    const char c = static_cast<char>(bytes[i]);
    return c == '(' || c == ';' || c == '{';
}

bool looks_like_sexpr_text(std::string_view text) noexcept {
    size_t i = 0;
    while (i < text.size() &&
           (text[i] == ' ' || text[i] == '\t' || text[i] == '\r' || text[i] == '\n')) {
        ++i;
    }
    return i < text.size() && (text[i] == '(' || text[i] == ';');
}

struct ReadResult {
    bool ok = false;
    std::vector<uint8_t> bytes;
    std::string error;
};

ReadResult read_bounded_bytes(const std::string& path_or_dash, size_t max_bytes) {
    ReadResult res;
    std::array<char, 8192> chunk{};

    if (path_or_dash == "-") {
        for (;;) {
            const ssize_t n = read(STDIN_FILENO, chunk.data(), chunk.size());
            if (n > 0) {
                const size_t count = static_cast<size_t>(n);
                if (res.bytes.size() + count > max_bytes) {
                    res.error = "Input from stdin exceeds maximum limit (" +
                                std::to_string(max_bytes) + " bytes)";
                    return res;
                }
                res.bytes.insert(res.bytes.end(),
                                 reinterpret_cast<const uint8_t*>(chunk.data()),
                                 reinterpret_cast<const uint8_t*>(chunk.data() + count));
            } else if (n == 0) {
                break;
            } else if (errno == EINTR) {
                continue;
            } else {
                res.error = std::string("Failed reading stdin: ") + std::strerror(errno);
                return res;
            }
        }
        res.ok = true;
        return res;
    }

    std::ifstream ifs(path_or_dash, std::ios::binary);
    if (!ifs) {
        res.error = "Failed to open input file '" + path_or_dash + "'";
        return res;
    }
    while (ifs) {
        ifs.read(chunk.data(), static_cast<std::streamsize>(chunk.size()));
        const std::streamsize got = ifs.gcount();
        if (got > 0) {
            const size_t count = static_cast<size_t>(got);
            if (res.bytes.size() + count > max_bytes) {
                res.error = "Input file '" + path_or_dash + "' exceeds maximum limit (" +
                            std::to_string(max_bytes) + " bytes)";
                return res;
            }
            res.bytes.insert(res.bytes.end(),
                             reinterpret_cast<const uint8_t*>(chunk.data()),
                             reinterpret_cast<const uint8_t*>(chunk.data() + count));
        }
    }
    if (!ifs.eof() && ifs.fail()) {
        res.error = "I/O error while reading '" + path_or_dash + "'";
        return res;
    }
    res.ok = true;
    return res;
}

bool write_binary_file(const std::string& path, std::span<const uint8_t> bytes, std::string& err) {
    std::ofstream ofs(path, std::ios::binary | std::ios::trunc);
    if (!ofs) {
        err = "Failed to open output file '" + path + "' for writing";
        return false;
    }
    if (!bytes.empty()) {
        ofs.write(reinterpret_cast<const char*>(bytes.data()),
                  static_cast<std::streamsize>(bytes.size()));
    }
    if (!ofs) {
        err = "Failed writing output file '" + path + "'";
        return false;
    }
    return true;
}

bool write_text_file(const std::string& path, std::string_view text, std::string& err) {
    return write_binary_file(
        path,
        std::span<const uint8_t>(reinterpret_cast<const uint8_t*>(text.data()), text.size()),
        err);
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

struct TempObjFileGuard {
    std::string path;

    bool create(std::string& err) {
        std::string tmpl = "/tmp/telos_obj_XXXXXX.o";
        std::vector<char> buf(tmpl.begin(), tmpl.end());
        buf.push_back('\0');
        const int fd = mkstemps(buf.data(), 2);
        if (fd < 0) {
            err = std::string("Failed to create temporary object file: ") + std::strerror(errno);
            return false;
        }
        close(fd);
        path.assign(buf.data());
        return true;
    }

    ~TempObjFileGuard() {
        if (!path.empty()) {
            std::error_code ec;
            std::filesystem::remove(path, ec);
        }
    }

    TempObjFileGuard() = default;
    TempObjFileGuard(const TempObjFileGuard&) = delete;
    TempObjFileGuard& operator=(const TempObjFileGuard&) = delete;
};

// ============================================================================
// Sealer Resolution (Fail-Closed Keyed Policy)
// ============================================================================

struct SealerOptions {
    std::optional<std::string> key_file;
    std::optional<std::string> key_id;
    bool allow_unkeyed = false;
};

struct SealerResolution {
    bool ok = false;
    std::unique_ptr<dendron::synth::IBundleSealer> sealer;
    std::string error;
};

SealerResolution resolve_sealer(const SealerOptions& opts) {
    SealerResolution res;
    if (opts.key_file.has_value() && opts.allow_unkeyed) {
        res.error = "Cannot specify both --key-file and --allow-unkeyed";
        return res;
    }

    if (opts.key_file.has_value()) {
        const ReadResult kf = read_bounded_bytes(*opts.key_file, kMaxKeyFileBytes);
        if (!kf.ok) {
            res.error = kf.error;
            return res;
        }
        const std::string raw(reinterpret_cast<const char*>(kf.bytes.data()), kf.bytes.size());
        const std::string trimmed = trim_whitespace(raw);
        if (trimmed.empty()) {
            res.error = "Key file '" + *opts.key_file + "' is empty";
            return res;
        }
        const std::string kid = opts.key_id.value_or("telos-key");
        auto hmac = std::make_unique<dendron::synth::HmacSha256Sealer>(kid, trimmed);
        if (!hmac->valid()) {
            res.error = "Failed to initialize HMAC-SHA256 sealer from key file '" +
                        *opts.key_file + "'";
            return res;
        }
        res.sealer = std::move(hmac);
        res.ok = true;
        return res;
    }

    if (opts.allow_unkeyed) {
        res.sealer = std::make_unique<dendron::synth::Sha256IntegritySealer>();
        res.ok = true;
        return res;
    }

    const char* env_key = std::getenv("TELOS_HMAC_KEY");
    if (env_key != nullptr) {
        const std::string trimmed = trim_whitespace(env_key);
        if (!trimmed.empty()) {
            std::string kid = "env-key";
            if (opts.key_id.has_value()) {
                kid = *opts.key_id;
            } else if (const char* env_kid = std::getenv("TELOS_HMAC_KEY_ID");
                       env_kid != nullptr && env_kid[0] != '\0') {
                kid = env_kid;
            }
            auto hmac = std::make_unique<dendron::synth::HmacSha256Sealer>(kid, trimmed);
            if (!hmac->valid()) {
                res.error = "Failed to initialize HMAC-SHA256 sealer from TELOS_HMAC_KEY";
                return res;
            }
            res.sealer = std::move(hmac);
            res.ok = true;
            return res;
        }
    }

    res.error =
        "Refusing unkeyed bundle operation (fail-closed): supply --key-file <path>, "
        "set TELOS_HMAC_KEY, or explicitly pass --allow-unkeyed";
    return res;
}

// ============================================================================
// Structured JSON Serializers
// ============================================================================

OrderedJson diagnostics_to_json(const std::vector<dendron::synth::RepairDiagnostic>& diags) {
    const std::string raw = dendron::synth::repair_diagnostics_to_json(diags);
    auto parsed = OrderedJson::parse(raw, nullptr, false);
    if (parsed.is_discarded() || !parsed.is_array()) {
        return OrderedJson::array();
    }
    return parsed;
}

OrderedJson report_to_json(const telos::TelosVerificationReport& r) {
    OrderedJson obj = OrderedJson::object();
    obj["graph_nodes"] = r.graph_nodes;
    obj["graph_edges"] = r.graph_edges;
    obj["uninit_warnings"] = r.uninit_warnings;
    obj["dead_branches"] = r.dead_branches;
    obj["unreferenced_internal_symbols"] = r.unreferenced_internal_symbols;
    obj["checked_branches"] = r.checked_branches;
    obj["dead_symbol_names"] = r.dead_symbol_names;
    return obj;
}

OrderedJson certificate_to_json(const dendron::synth::VerificationCertificate& cert) {
    OrderedJson obj = OrderedJson::object();
    obj["validated"] = cert.validated;
    obj["dry_run_passed"] = cert.dry_run_passed;
    obj["dry_run_count"] = cert.dry_run_count;
    obj["z3_status"] = std::string(dendron::synth::proof_check_status_name(cert.z3_status));
    OrderedJson checks = OrderedJson::array();
    for (const auto& c : cert.checks) {
        OrderedJson cj = OrderedJson::object();
        cj["name"] = c.name;
        cj["status"] = std::string(dendron::synth::proof_check_status_name(c.status));
        cj["elapsed_ms"] = c.elapsed_ms;
        cj["detail"] = c.detail;
        cj["witness_json"] = c.witness_json;
        checks.push_back(std::move(cj));
    }
    obj["checks"] = std::move(checks);
    return obj;
}

OrderedJson blast_radius_to_json(const telos::PatchBlastRadius& br) {
    OrderedJson obj = OrderedJson::object();
    obj["added_symbols"] = br.added_symbols;
    obj["modified_symbols"] = br.modified_symbols;
    obj["removed_symbols"] = br.removed_symbols;
    obj["renamed_symbols"] = br.renamed_symbols;
    obj["affected_symbol_ids"] = br.affected_symbol_ids;
    obj["forward_slice_nodes"] = br.forward_slice_nodes;
    obj["backward_slice_nodes"] = br.backward_slice_nodes;
    return obj;
}

// ============================================================================
// Shared Input Loader + Verifier (for run & build)
// ============================================================================

struct LoadedVerifiedModule {
    bool ok = false;
    int exit_code = 1;  // 1 = IO/usage/sealer/unpack error, 2 = repairable diagnostics
    std::optional<telos::VerifiedTelosModule> verified;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
    std::string error;
};

LoadedVerifiedModule load_and_verify_file(const std::string& input_path,
                                          const SealerOptions& sealer_opts,
                                          telos::TelosVerifyOptions verify_opts) {
    LoadedVerifiedModule out;

    if (sealer_opts.key_file.has_value() && sealer_opts.allow_unkeyed) {
        out.exit_code = 1;
        out.error = "Cannot specify both --key-file and --allow-unkeyed";
        return out;
    }

    const ReadResult rr = read_bounded_bytes(input_path, telos::kMaxWireBytes);
    if (!rr.ok) {
        out.exit_code = 1;
        out.error = rr.error;
        return out;
    }

    const std::span<const uint8_t> bytes(rr.bytes.data(), rr.bytes.size());
    const bool force_text = has_text_telos_extension(input_path);
    const bool force_lite3_mod = !force_text && has_lite3_module_extension(input_path);
    const bool treat_as_bundle =
        !force_text && !force_lite3_mod &&
        (has_extension_ci(input_path, ".l3b") || !looks_like_text_telos(bytes));

    telos::TelosModule mod;
    if (treat_as_bundle) {
        const SealerResolution sr = resolve_sealer(sealer_opts);
        if (!sr.ok) {
            out.exit_code = 1;
            out.error = sr.error;
            return out;
        }
        dendron::synth::UnpackOptions uopts;
        uopts.require_keyed_seal = sr.sealer->is_keyed();
        uopts.allow_verified_only = true;

        const lite3cpp::BufferView bv(bytes.data(), bytes.size());
        const auto unpacked = dendron::synth::unpack_verified_bundle(
            bv, telos::kTelosSynthProfileName, *telos::telos_synth_schema(), *sr.sealer, uopts);
        if (!unpacked.ok()) {
            out.exit_code = 1;
            std::string msg = "unknown bundle error";
            if (!unpacked.diagnostics().empty()) {
                msg = unpacked.diagnostics().front().message;
            }
            out.error = "Failed to unpack verified bundle '" + input_path + "': " + msg;
            return out;
        }
        auto decoded = telos::decode_lite3(unpacked.value().payload_bytes);
        if (!decoded.ok) {
            out.exit_code = 2;
            out.diagnostics = std::move(decoded.diagnostics);
            return out;
        }
        mod = std::move(decoded.value);
    } else if (force_lite3_mod) {
        auto decoded = telos::decode_lite3(bytes);
        if (!decoded.ok) {
            out.exit_code = 2;
            out.diagnostics = std::move(decoded.diagnostics);
            return out;
        }
        mod = std::move(decoded.value);
    } else {
        const std::string_view text(reinterpret_cast<const char*>(bytes.data()), bytes.size());
        auto decoded = telos::decode_telos_auto(text);
        if (!decoded.ok) {
            out.exit_code = 2;
            out.diagnostics = std::move(decoded.diagnostics);
            return out;
        }
        mod = std::move(decoded.value);
    }

    auto ver = telos::TelosVerifier::verify(mod, verify_opts);
    if (!ver.ok || !ver.verified.has_value()) {
        out.exit_code = 2;
        out.diagnostics = std::move(ver.diagnostics);
        return out;
    }

    out.ok = true;
    out.exit_code = 0;
    out.verified = std::move(*ver.verified);
    return out;
}

// ============================================================================
// Captured-Stdout ORC JIT Runner (Safe for MCP --stdio!)
// ============================================================================

struct CapturedJitResult {
    telos::JitRunResult jit;
    std::string captured_stdout;
    bool capture_ok = true;
    std::string capture_error;
};

CapturedJitResult run_jit_capturing_stdout(const telos::VerifiedTelosModule& verified,
                                           std::string_view fn_name,
                                           const telos::CodegenOptions& opts) {
    CapturedJitResult res;

    std::fflush(stdout);

    int cap_pipe[2] = {-1, -1};
    if (pipe(cap_pipe) != 0) {
        res.capture_ok = false;
        res.capture_error = std::string("pipe() failed: ") + std::strerror(errno);
        return res;
    }

    const int saved_stdout = dup(STDOUT_FILENO);
    if (saved_stdout < 0) {
        close(cap_pipe[0]);
        close(cap_pipe[1]);
        res.capture_ok = false;
        res.capture_error = std::string("dup(STDOUT_FILENO) failed: ") + std::strerror(errno);
        return res;
    }

    int dup_rc = -1;
    do {
        dup_rc = dup2(cap_pipe[1], STDOUT_FILENO);
    } while (dup_rc < 0 && errno == EINTR);
    if (dup_rc < 0) {
        close(saved_stdout);
        close(cap_pipe[0]);
        close(cap_pipe[1]);
        res.capture_ok = false;
        res.capture_error = std::string("dup2() failed: ") + std::strerror(errno);
        return res;
    }
    close(cap_pipe[1]);

    // Guard saved_stdout & cap_pipe[0] BEFORE launching worker thread so any throw
    // (including std::thread construction failure) always restores STDOUT_FILENO with zero FD leaks.
    std::string captured;
    std::thread reader;
    struct StdoutRestoreGuard {
        int saved_fd;
        int read_fd;
        std::thread& reader_thread;
        bool active = true;

        void restore() noexcept {
            if (!active) {
                return;
            }
            active = false;
            std::fflush(stdout);
            while (dup2(saved_fd, STDOUT_FILENO) < 0 && errno == EINTR) {}
            close(saved_fd);
            if (reader_thread.joinable()) {
                reader_thread.join();
            }
            close(read_fd);
        }

        ~StdoutRestoreGuard() { restore(); }
    } guard{saved_stdout, cap_pipe[0], reader, true};

    // Drain capture pipe concurrently on a worker thread so JIT output > 64 KiB never deadlocks
    reader = std::thread([read_fd = cap_pipe[0], &captured]() {
        char buf[4096];
        for (;;) {
            const ssize_t n = read(read_fd, buf, sizeof(buf));
            if (n > 0) {
                const size_t count = static_cast<size_t>(n);
                if (captured.size() < kMaxMcpLineBytes) {
                    const size_t room = kMaxMcpLineBytes - captured.size();
                    captured.append(buf, std::min(count, room));
                }
            } else if (n == 0) {
                break;
            } else if (errno == EINTR) {
                continue;
            } else {
                break;
            }
        }
    });

    res.jit = telos::TelosLlvmBackend::run_jit(verified, fn_name, opts);
    guard.restore();

    res.captured_stdout = std::move(captured);
    return res;
}

// ============================================================================
// CLI Usage Help
// ============================================================================

void print_usage(std::ostream& os) {
    os << "telos " << kTelosVersion << " — Zero-Human-Review AST-to-LLVM Synthesis Compiler\n\n"
       << "Usage:\n"
       << "  telos schema [--format json-schema|sexpr-spec]\n"
       << "  telos fmt --input <file|-> --to json|sexpr|lite3 [--out <file>]\n"
       << "  telos verify --input <file|-> [--author <id>] [--key-file <path> | --allow-unkeyed]\n"
       << "               [--key-id <id>] [--out <bundle.l3b>]\n"
       << "               [--no-strict-dead-branches] [--no-strict-dead-code]\n"
       << "  telos patch --base <file> --patch <file> [--to json|sexpr] [--out <file>]\n"
       << "              [--no-strict-dead-branches] [--no-strict-dead-code]\n"
       << "  telos run --input <file|bundle.l3b> [--fn main] [--key-file <path> | --allow-unkeyed]\n"
       << "            [--key-id <id>] [-O0|-O2]\n"
       << "  telos build --input <file|bundle.l3b> [--out <bin>] [--emit-ir <out.ll>]\n"
       << "              [--emit-obj <out.o>] [--emit-header <out.h>] [--target <triple>]\n"
       << "              [-O0|-O2] [--key-file <path> | --allow-unkeyed] [--key-id <id>]\n"
       << "  telos --stdio [--key-file <path> | --allow-unkeyed] [--key-id <id>]\n";
}

// ============================================================================
// Subcommand 1: telos schema
// ============================================================================

int cmd_schema(int argc, char** argv) {
    std::string format = "json-schema";
    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--format") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --format requires an argument\n";
                return 1;
            }
            format = argv[++i];
        } else if (arg == "-h" || arg == "--help") {
            print_usage(std::cout);
            return 0;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'schema'\n";
            return 1;
        }
    }

    if (format == "json-schema") {
        std::cout << telos::build_telos_json_schema() << "\n";
        return 0;
    }
    if (format == "sexpr-spec") {
        std::cout << telos::sexpr_grammar_spec();
        if (!telos::sexpr_grammar_spec().empty() && telos::sexpr_grammar_spec().back() != '\n') {
            std::cout << "\n";
        }
        return 0;
    }

    std::cerr << "Error: unknown schema format '" << format
              << "' (expected 'json-schema' or 'sexpr-spec')\n";
    return 1;
}

// ============================================================================
// Subcommand 2: telos fmt
// ============================================================================

int cmd_fmt(int argc, char** argv) {
    std::string input;
    std::string to_format;
    std::optional<std::string> out_path;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a path or '-'\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--to") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --to requires json|sexpr|lite3\n";
                return 1;
            }
            to_format = argv[++i];
        } else if (arg == "--out" || arg == "-o") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --out requires a file path\n";
                return 1;
            }
            out_path = argv[++i];
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'fmt'\n";
            return 1;
        }
    }

    if (input.empty() || to_format.empty()) {
        std::cerr << "Error: 'telos fmt' requires --input <file|-> and --to json|sexpr|lite3\n";
        return 1;
    }
    if (to_format != "json" && to_format != "sexpr" && to_format != "lite3") {
        std::cerr << "Error: invalid --to format '" << to_format
                  << "' (expected json, sexpr, or lite3)\n";
        return 1;
    }

    const ReadResult rr = read_bounded_bytes(input, telos::kMaxWireBytes);
    if (!rr.ok) {
        std::cerr << "Error: " << rr.error << "\n";
        return 1;
    }

    const std::span<const uint8_t> bytes(rr.bytes.data(), rr.bytes.size());
    const bool is_lite3 = !has_text_telos_extension(input) &&
                          (has_lite3_module_extension(input) || !looks_like_text_telos(bytes));

    telos::CodecResult<telos::TelosModule> decoded =
        is_lite3 ? telos::decode_lite3(bytes)
                 : telos::decode_telos_auto(
                       std::string_view(reinterpret_cast<const char*>(bytes.data()), bytes.size()));

    if (!decoded.ok) {
        std::cerr << dendron::synth::repair_diagnostics_to_json(decoded.diagnostics) << "\n";
        return 2;
    }

    if (to_format == "lite3") {
        const auto enc = telos::encode_lite3(decoded.value);
        if (!enc.ok) {
            std::cerr << dendron::synth::repair_diagnostics_to_json(enc.diagnostics) << "\n";
            return 2;
        }
        const std::span<const uint8_t> out_bytes(enc.value.data(), enc.value.size());
        if (out_path.has_value()) {
            std::string err;
            if (!write_binary_file(*out_path, out_bytes, err)) {
                std::cerr << "Error: " << err << "\n";
                return 1;
            }
        } else {
            std::cout.write(reinterpret_cast<const char*>(out_bytes.data()),
                            static_cast<std::streamsize>(out_bytes.size()));
            std::cout.flush();
        }
        return 0;
    }

    const std::string formatted =
        (to_format == "json") ? telos::encode_json(decoded.value)
                              : telos::encode_sexpr(decoded.value);

    if (out_path.has_value()) {
        std::string err;
        if (!write_text_file(*out_path, formatted, err)) {
            std::cerr << "Error: " << err << "\n";
            return 1;
        }
    } else {
        std::cout << formatted;
        if (!formatted.empty() && formatted.back() != '\n') {
            std::cout << "\n";
        }
    }
    return 0;
}

// ============================================================================
// Subcommand 3: telos verify
// ============================================================================

int cmd_verify(int argc, char** argv) {
    std::string input;
    std::string author = "cli-user";
    bool explicit_author = false;
    SealerOptions sealer_opts;
    std::optional<std::string> out_path;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a path or '-'\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--author") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --author requires an identifier\n";
                return 1;
            }
            author = argv[++i];
            explicit_author = true;
        } else if (arg == "--key-file") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-file requires a path\n";
                return 1;
            }
            sealer_opts.key_file = argv[++i];
        } else if (arg == "--key-id") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-id requires a string\n";
                return 1;
            }
            sealer_opts.key_id = argv[++i];
        } else if (arg == "--allow-unkeyed") {
            sealer_opts.allow_unkeyed = true;
        } else if (arg == "--out" || arg == "-o") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --out requires a file path\n";
                return 1;
            }
            out_path = argv[++i];
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'verify'\n";
            return 1;
        }
    }

    if (input.empty()) {
        std::cerr << "Error: 'telos verify' requires --input <file|->\n";
        return 1;
    }
    if (explicit_author && author.empty()) {
        std::cerr << "Error: --author must not be empty\n";
        return 1;
    }

    const SealerResolution sr = resolve_sealer(sealer_opts);
    if (!sr.ok) {
        std::cerr << "Error: " << sr.error << "\n";
        return 1;
    }

    const ReadResult rr = read_bounded_bytes(input, telos::kMaxWireBytes);
    if (!rr.ok) {
        std::cerr << "Error: " << rr.error << "\n";
        return 1;
    }

    const std::span<const uint8_t> bytes(rr.bytes.data(), rr.bytes.size());
    const bool is_lite3 = !has_text_telos_extension(input) &&
                          (has_lite3_module_extension(input) || !looks_like_text_telos(bytes));

    telos::TelosVerificationReport report;
    dendron::synth::SynthesisRegistry registry;
    telos::register_telos_synth_profile(
        registry,
        verify_opts,
        [&report](const telos::TelosVerificationReport& r) { report = r; });
    dendron::synth::SynthesisPipeline pipeline(registry);

    dendron::synth::SynthesisRequest req;
    req.profile_name = std::string(telos::kTelosSynthProfileName);
    req.author_id = author;
    if (is_lite3) {
        req.payload_lite3 = rr.bytes;
    } else {
        req.payload_json.assign(reinterpret_cast<const char*>(bytes.data()), bytes.size());
    }

    const dendron::synth::SynthesisResult synth_res =
        pipeline.verify_and_package(req, *sr.sealer, current_time_ms());

    if (!synth_res.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["diagnostics"] = diagnostics_to_json(synth_res.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    if (out_path.has_value()) {
        std::string err;
        if (!write_binary_file(*out_path, synth_res.bundle_lite3, err)) {
            std::cerr << "Error: " << err << "\n";
            return 1;
        }
    }

    OrderedJson out = OrderedJson::object();
    out["ok"] = true;
    out["bundle_id"] = synth_res.bundle_id;
    out["candidate_sha256"] = synth_res.candidate_sha256;
    out["status"] = std::string(dendron::synth::bundle_status_name(synth_res.status));
    out["keyed"] = synth_res.keyed_seal;
    out["report"] = report_to_json(report);
    out["certificate"] = certificate_to_json(synth_res.certificate);
    std::cout << out.dump(2) << "\n";
    return 0;
}

// ============================================================================
// Subcommand 4: telos patch
// ============================================================================

int cmd_patch(int argc, char** argv) {
    std::string base_path;
    std::string patch_path;
    std::optional<std::string> to_format;
    std::optional<std::string> out_path;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--base") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --base requires a file path\n";
                return 1;
            }
            base_path = argv[++i];
        } else if (arg == "--patch") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --patch requires a file path\n";
                return 1;
            }
            patch_path = argv[++i];
        } else if (arg == "--to") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --to requires json|sexpr\n";
                return 1;
            }
            to_format = argv[++i];
        } else if (arg == "--out" || arg == "-o") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --out requires a file path\n";
                return 1;
            }
            out_path = argv[++i];
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'patch'\n";
            return 1;
        }
    }

    if (base_path.empty() || patch_path.empty()) {
        std::cerr << "Error: 'telos patch' requires --base <file> and --patch <file>\n";
        return 1;
    }
    if (to_format.has_value() && *to_format != "json" && *to_format != "sexpr") {
        std::cerr << "Error: invalid --to format '" << *to_format
                  << "' (expected 'json' or 'sexpr')\n";
        return 1;
    }

    const ReadResult base_rr = read_bounded_bytes(base_path, telos::kMaxWireBytes);
    if (!base_rr.ok) {
        std::cerr << "Error: " << base_rr.error << "\n";
        return 1;
    }
    const ReadResult patch_rr = read_bounded_bytes(patch_path, telos::kMaxWireBytes);
    if (!patch_rr.ok) {
        std::cerr << "Error: " << patch_rr.error << "\n";
        return 1;
    }

    const std::string_view base_text(
        reinterpret_cast<const char*>(base_rr.bytes.data()), base_rr.bytes.size());
    const std::string_view patch_text(
        reinterpret_cast<const char*>(patch_rr.bytes.data()), patch_rr.bytes.size());

    const auto base_dec = telos::decode_telos_auto(base_text);
    if (!base_dec.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["diagnostics"] = diagnostics_to_json(base_dec.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    const auto patch_dec = telos::decode_patch_json(patch_text);
    if (!patch_dec.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["diagnostics"] = diagnostics_to_json(patch_dec.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    const telos::PatchOutcome patch_out =
        telos::TelosVerifier::apply_and_verify_patch(base_dec.value, patch_dec.value, verify_opts);

    if (!patch_out.ok || !patch_out.verified.has_value()) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["blast_radius"] = blast_radius_to_json(patch_out.blast_radius);
        out["diagnostics"] = diagnostics_to_json(patch_out.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    const std::string chosen_fmt =
        to_format.value_or(looks_like_sexpr_text(base_text) ? "sexpr" : "json");
    const std::string encoded = (chosen_fmt == "sexpr")
                                    ? telos::encode_sexpr(patch_out.verified->module())
                                    : telos::encode_json(patch_out.verified->module());

    if (out_path.has_value()) {
        std::string err;
        if (!write_text_file(*out_path, encoded, err)) {
            std::cerr << "Error: " << err << "\n";
            return 1;
        }
    }

    OrderedJson out = OrderedJson::object();
    out["ok"] = true;
    out["blast_radius"] = blast_radius_to_json(patch_out.blast_radius);
    if (chosen_fmt == "sexpr") {
        out["module_sexpr"] = encoded;
    } else {
        out["module_json"] = encoded;
    }
    std::cout << out.dump(2) << "\n";
    return 0;
}

// ============================================================================
// Subcommand 5: telos run
// ============================================================================

int cmd_run(int argc, char** argv) {
    std::string input;
    std::string fn_name = "main";
    SealerOptions sealer_opts;
    telos::CodegenOptions codegen_opts;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a file path\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--fn") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --fn requires a function name\n";
                return 1;
            }
            fn_name = argv[++i];
        } else if (arg == "--key-file") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-file requires a path\n";
                return 1;
            }
            sealer_opts.key_file = argv[++i];
        } else if (arg == "--key-id") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-id requires a string\n";
                return 1;
            }
            sealer_opts.key_id = argv[++i];
        } else if (arg == "--allow-unkeyed") {
            sealer_opts.allow_unkeyed = true;
        } else if (arg == "-O0") {
            codegen_opts.opt_level = telos::OptLevel::O0;
        } else if (arg == "-O2") {
            codegen_opts.opt_level = telos::OptLevel::O2;
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'run'\n";
            return 1;
        }
    }

    if (input.empty()) {
        std::cerr << "Error: 'telos run' requires --input <file|bundle.l3b>\n";
        return 1;
    }

    const LoadedVerifiedModule loaded = load_and_verify_file(input, sealer_opts, verify_opts);
    if (!loaded.ok) {
        if (loaded.exit_code == 2) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(loaded.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << loaded.error << "\n";
        return 1;
    }

    const telos::JitRunResult jit_res =
        telos::TelosLlvmBackend::run_jit(*loaded.verified, fn_name, codegen_opts);
    std::fflush(stdout);
    if (!jit_res.ok) {
        std::cerr << "Error: JIT execution failed: " << jit_res.error << "\n";
        return 1;
    }

    return static_cast<int>(jit_res.exit_value);
}

// ============================================================================
// Subcommand 6: telos build
// ============================================================================

int cmd_build(int argc, char** argv) {
    std::string input;
    std::optional<std::string> out_bin;
    std::optional<std::string> emit_ir_path;
    std::optional<std::string> emit_obj_path;
    std::optional<std::string> emit_header_path;
    SealerOptions sealer_opts;
    telos::CodegenOptions codegen_opts;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a file path\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--out" || arg == "-o") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --out requires an executable path\n";
                return 1;
            }
            out_bin = argv[++i];
        } else if (arg == "--emit-ir") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --emit-ir requires a file path\n";
                return 1;
            }
            emit_ir_path = argv[++i];
        } else if (arg == "--emit-obj") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --emit-obj requires a file path\n";
                return 1;
            }
            emit_obj_path = argv[++i];
        } else if (arg == "--emit-header") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --emit-header requires a file path\n";
                return 1;
            }
            emit_header_path = argv[++i];
        } else if (arg == "--target") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --target requires a target triple\n";
                return 1;
            }
            codegen_opts.target_triple = argv[++i];
        } else if (arg == "-O0") {
            codegen_opts.opt_level = telos::OptLevel::O0;
        } else if (arg == "-O2") {
            codegen_opts.opt_level = telos::OptLevel::O2;
        } else if (arg == "--key-file") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-file requires a path\n";
                return 1;
            }
            sealer_opts.key_file = argv[++i];
        } else if (arg == "--key-id") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-id requires a string\n";
                return 1;
            }
            sealer_opts.key_id = argv[++i];
        } else if (arg == "--allow-unkeyed") {
            sealer_opts.allow_unkeyed = true;
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'build'\n";
            return 1;
        }
    }

    if (input.empty()) {
        std::cerr << "Error: 'telos build' requires --input <file|bundle.l3b>\n";
        return 1;
    }
    if (!out_bin.has_value() && !emit_ir_path.has_value() && !emit_obj_path.has_value() &&
        !emit_header_path.has_value()) {
        std::cerr << "Error: 'telos build' requires at least one output (--out, --emit-ir, "
                     "--emit-obj, or --emit-header)\n";
        return 1;
    }

    const LoadedVerifiedModule loaded = load_and_verify_file(input, sealer_opts, verify_opts);
    if (!loaded.ok) {
        if (loaded.exit_code == 2) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(loaded.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << loaded.error << "\n";
        return 1;
    }

    if (emit_header_path.has_value()) {
        const std::string hdr = telos::TelosLlvmBackend::emit_c_header(*loaded.verified);
        std::string err;
        if (!write_text_file(*emit_header_path, hdr, err)) {
            std::cerr << "Error: " << err << "\n";
            return 1;
        }
    }

    const bool need_obj = emit_obj_path.has_value() || out_bin.has_value();
    if (need_obj) {
        TempObjFileGuard temp_obj;
        std::string obj_path;
        if (emit_obj_path.has_value()) {
            obj_path = *emit_obj_path;
        } else {
            std::string err;
            if (!temp_obj.create(err)) {
                std::cerr << "Error: " << err << "\n";
                return 1;
            }
            obj_path = temp_obj.path;
        }

        const telos::CodegenResult obj_res =
            telos::TelosLlvmBackend::emit_object(*loaded.verified, obj_path, codegen_opts);
        if (!obj_res.ok) {
            std::cerr << "Error: " << obj_res.error << "\n";
            return 1;
        }

        if (emit_ir_path.has_value()) {
            std::string err;
            if (!write_text_file(*emit_ir_path, obj_res.llvm_ir, err)) {
                std::cerr << "Error: " << err << "\n";
                return 1;
            }
        }

        if (out_bin.has_value()) {
            const telos::LinkResult link_res =
                telos::TelosLlvmBackend::link_executable(obj_path, *out_bin);
            if (!link_res.ok) {
                std::cerr << "Error: " << link_res.error << "\n";
                return 1;
            }
        }
    } else if (emit_ir_path.has_value()) {
        const telos::CodegenResult ir_res =
            telos::TelosLlvmBackend::emit_ir(*loaded.verified, codegen_opts);
        if (!ir_res.ok) {
            std::cerr << "Error: " << ir_res.error << "\n";
            return 1;
        }
        std::string err;
        if (!write_text_file(*emit_ir_path, ir_res.llvm_ir, err)) {
            std::cerr << "Error: " << err << "\n";
            return 1;
        }
    }

    return 0;
}

// ============================================================================
// MCP --stdio JSON-RPC 2.0 Server
// ============================================================================

enum class LineReadStatus {
    Ok,
    Eof,
    LineTooLong,
    IoError,
};

class BoundedLineReader {
public:
    explicit BoundedLineReader(int fd, size_t max_bytes) : fd_(fd), max_bytes_(max_bytes) {}

    LineReadStatus read_line(std::string& out_line) {
        out_line.clear();
        bool discarding = false;

        for (;;) {
            if (pos_ >= len_) {
                const ssize_t n = read(fd_, buf_.data(), buf_.size());
                if (n > 0) {
                    pos_ = 0;
                    len_ = static_cast<size_t>(n);
                } else if (n == 0) {
                    if (discarding) {
                        return LineReadStatus::LineTooLong;
                    }
                    if (!out_line.empty()) {
                        if (out_line.back() == '\r') {
                            out_line.pop_back();
                        }
                        return LineReadStatus::Ok;
                    }
                    return LineReadStatus::Eof;
                } else if (errno == EINTR) {
                    continue;
                } else {
                    return LineReadStatus::IoError;
                }
            }

            while (pos_ < len_) {
                const char c = buf_[pos_++];
                if (c == '\n') {
                    if (discarding) {
                        return LineReadStatus::LineTooLong;
                    }
                    if (!out_line.empty() && out_line.back() == '\r') {
                        out_line.pop_back();
                    }
                    return LineReadStatus::Ok;
                }
                if (!discarding) {
                    if (out_line.size() >= max_bytes_) {
                        out_line.clear();
                        discarding = true;
                    } else {
                        out_line.push_back(c);
                    }
                }
            }
        }
    }

private:
    int fd_;
    size_t max_bytes_;
    std::array<char, 8192> buf_{};
    size_t pos_ = 0;
    size_t len_ = 0;
};

bool send_mcp_json(const OrderedJson& msg) {
    std::string line = msg.dump(-1, ' ', false, nlohmann::json::error_handler_t::replace);
    line.push_back('\n');
    return write_all_fd(STDOUT_FILENO, line);
}

bool send_rpc_result(const Json& id, OrderedJson result) {
    OrderedJson resp = OrderedJson::object();
    resp["jsonrpc"] = "2.0";
    resp["id"] = OrderedJson::parse(id.dump());
    resp["result"] = std::move(result);
    return send_mcp_json(resp);
}

bool send_rpc_error(const Json& id, int code, const std::string& message) {
    OrderedJson resp = OrderedJson::object();
    resp["jsonrpc"] = "2.0";
    resp["id"] = id.is_null() ? OrderedJson(nullptr) : OrderedJson::parse(id.dump());
    resp["error"] = OrderedJson{{"code", code}, {"message", message}};
    return send_mcp_json(resp);
}

OrderedJson make_tool_result(const OrderedJson& payload, bool is_error) {
    OrderedJson content_item = OrderedJson::object();
    content_item["type"] = "text";
    content_item["text"] = payload.dump(-1, ' ', false, nlohmann::json::error_handler_t::replace);

    OrderedJson res = OrderedJson::object();
    res["content"] = OrderedJson::array({std::move(content_item)});
    res["isError"] = is_error;
    return res;
}

OrderedJson make_tool_error(const std::string& message) {
    OrderedJson payload = OrderedJson::object();
    payload["ok"] = false;
    payload["error"] = message;
    return make_tool_result(payload, true);
}

OrderedJson build_tools_list() {
    OrderedJson tools = OrderedJson::array();

    // 1. telos_get_schema
    tools.push_back(OrderedJson{
        {"name", "telos_get_schema"},
        {"description",
         "Return the canonical Telos IR v1 JSON Schema or lossless S-expression grammar specification."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {{"format",
                {{"type", "string"},
                 {"enum", OrderedJson::array({"json-schema", "sexpr-spec"})},
                 {"default", "json-schema"}}}}},
             {"additionalProperties", false},
         }},
    });

    // 2. telos_convert_format
    tools.push_back(OrderedJson{
        {"name", "telos_convert_format"},
        {"description",
         "Convert a TelosModule between S-expression, JSON, and base64-encoded Lite3 wire formats."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input", {{"type", "string"}, {"description", "S-expr, JSON, or base64 Lite3"}}},
                  {"to",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"json", "sexpr", "lite3_base64"})}}},
              }},
             {"required", OrderedJson::array({"input", "to"})},
             {"additionalProperties", false},
         }},
    });

    // 3. telos_verify
    tools.push_back(OrderedJson{
        {"name", "telos_verify"},
        {"description",
         "Type-check, lower to InsightGraph, run IFDS + Z3 SMT + GraphStats pre-commit verification, "
         "and seal a cryptographically verifiable ExecutableBundle (telos.ir.v1)."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input", {{"type", "string"}, {"description", "TelosModule in S-expr or JSON"}}},
                  {"author", {{"type", "string"}, {"default", "mcp-agent"}}},
                  {"strict_dead_branches", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_code", {{"type", "boolean"}, {"default", true}}},
              }},
             {"required", OrderedJson::array({"input"})},
             {"additionalProperties", false},
         }},
    });

    // 4. telos_patch_and_verify
    tools.push_back(OrderedJson{
        {"name", "telos_patch_and_verify"},
        {"description",
         "Apply a speculative TelosPatch to a base TelosModule, compute SDGSlicer blast radius, "
         "and verify before returning the updated module (fails closed on regressions)."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"base", {{"type", "string"}, {"description", "Base TelosModule in S-expr or JSON"}}},
                  {"patch",
                   {{"description", "TelosPatch as a JSON object or JSON string"}}},
                  {"output_format",
                   {{"type", "string"}, {"enum", OrderedJson::array({"sexpr", "json"})}}},
                  {"strict_dead_branches", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_code", {{"type", "boolean"}, {"default", true}}},
              }},
             {"required", OrderedJson::array({"base", "patch"})},
             {"additionalProperties", false},
         }},
    });

    // 5. telos_run_jit
    tools.push_back(OrderedJson{
        {"name", "telos_run_jit"},
        {"description",
         "Verify a TelosModule and execute an entry function natively in-process via LLVM 18 ORC JIT "
         "with captured stdout."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input", {{"type", "string"}, {"description", "TelosModule in S-expr or JSON"}}},
                  {"fn", {{"type", "string"}, {"default", "main"}}},
                  {"opt_level",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"O0", "O2"})},
                    {"default", "O2"}}},
              }},
             {"required", OrderedJson::array({"input"})},
             {"additionalProperties", false},
         }},
    });

    // 6. telos_build_native
    tools.push_back(OrderedJson{
        {"name", "telos_build_native"},
        {"description",
         "Verify a TelosModule and compile AOT via LLVM 18 to a native executable, LLVM IR, "
         "object file, and/or C ABI header."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input", {{"type", "string"}, {"description", "TelosModule in S-expr or JSON"}}},
                  {"out_path", {{"type", "string"}}},
                  {"emit_ir_path", {{"type", "string"}}},
                  {"emit_obj_path", {{"type", "string"}}},
                  {"emit_header_path", {{"type", "string"}}},
                  {"target_triple", {{"type", "string"}}},
                  {"opt_level",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"O0", "O2"})},
                    {"default", "O2"}}},
              }},
             {"required", OrderedJson::array({"input"})},
             {"additionalProperties", false},
         }},
    });

    // 7. telos_inspect_graph
    tools.push_back(OrderedJson{
        {"name", "telos_inspect_graph"},
        {"description",
         "Lower a TelosModule to InsightGraph (CFG+DFG) and inspect nodes, edges, symbols, "
         "branches, and verification metrics."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input", {{"type", "string"}, {"description", "TelosModule in S-expr or JSON"}}},
              }},
             {"required", OrderedJson::array({"input"})},
             {"additionalProperties", false},
         }},
    });

    return OrderedJson{{"tools", std::move(tools)}};
}

OrderedJson build_resources_list() {
    OrderedJson resources = OrderedJson::array({
        OrderedJson{
            {"uri", "telos://schema"},
            {"name", "Telos IR v1 JSON Schema"},
            {"description", "Draft-2020-12 JSON Schema for canonical TelosModule (telos.ir.v1)"},
            {"mimeType", "application/schema+json"},
        },
        OrderedJson{
            {"uri", "telos://sexpr-grammar"},
            {"name", "Telos IR v0.1 S-Expression Grammar"},
            {"description", "Canonical lossless bijective S-expression syntax specification"},
            {"mimeType", "text/plain"},
        },
    });
    return OrderedJson{{"resources", std::move(resources)}};
}

OrderedJson handle_tool_call(const std::string& name,
                             const Json& args,
                             const dendron::synth::IBundleSealer* sealer,
                             const std::string& sealer_error,
                             bool& unknown_tool_out) {
    unknown_tool_out = false;
    if (!args.is_object()) {
        return make_tool_error("Tool 'arguments' must be a JSON object");
    }

    if (name == "telos_get_schema") {
        std::string format = "json-schema";
        if (args.contains("format")) {
            if (!args["format"].is_string()) {
                return make_tool_error("'format' must be a string");
            }
            format = args["format"].get<std::string>();
        }
        if (format == "json-schema") {
            return make_tool_result(
                OrderedJson{{"ok", true}, {"format", format}, {"schema", telos::build_telos_json_schema()}},
                false);
        }
        if (format == "sexpr-spec") {
            return make_tool_result(
                OrderedJson{{"ok", true}, {"format", format}, {"spec", telos::sexpr_grammar_spec()}},
                false);
        }
        return make_tool_error("Unknown format '" + format + "' (expected json-schema or sexpr-spec)");
    }

    if (name == "telos_convert_format") {
        if (!args.contains("input") || !args["input"].is_string() || !args.contains("to") ||
            !args["to"].is_string()) {
            return make_tool_error("telos_convert_format requires string 'input' and 'to'");
        }
        const std::string input = args["input"].get<std::string>();
        const std::string to = args["to"].get<std::string>();
        if (to != "json" && to != "sexpr" && to != "lite3_base64") {
            return make_tool_error("Invalid 'to' format (expected json, sexpr, or lite3_base64)");
        }

        const std::span<const uint8_t> raw_bytes(
            reinterpret_cast<const uint8_t*>(input.data()), input.size());
        telos::CodecResult<telos::TelosModule> decoded;
        if (looks_like_text_telos(raw_bytes)) {
            decoded = telos::decode_telos_auto(input);
        } else if (auto b64 = dendron::synth::base64_decode(input); b64.has_value()) {
            decoded = telos::decode_lite3(std::span<const uint8_t>(b64->data(), b64->size()));
        } else {
            decoded = telos::decode_telos_auto(input);
        }

        if (!decoded.ok) {
            return make_tool_result(
                OrderedJson{{"ok", false}, {"diagnostics", diagnostics_to_json(decoded.diagnostics)}},
                false);
        }

        if (to == "lite3_base64") {
            const auto enc = telos::encode_lite3(decoded.value);
            if (!enc.ok) {
                return make_tool_result(
                    OrderedJson{{"ok", false}, {"diagnostics", diagnostics_to_json(enc.diagnostics)}},
                    false);
            }
            const std::string b64 = dendron::synth::base64_encode(
                std::span<const uint8_t>(enc.value.data(), enc.value.size()));
            return make_tool_result(OrderedJson{{"ok", true}, {"format", to}, {"output", b64}},
                                    false);
        }

        const std::string out_text = (to == "json") ? telos::encode_json(decoded.value)
                                                    : telos::encode_sexpr(decoded.value);
        return make_tool_result(OrderedJson{{"ok", true}, {"format", to}, {"output", out_text}},
                                false);
    }

    if (name == "telos_verify") {
        if (sealer == nullptr) {
            return make_tool_error(sealer_error.empty()
                                       ? "No bundle sealer configured (start with --key-file, "
                                         "TELOS_HMAC_KEY, or --allow-unkeyed)"
                                       : sealer_error);
        }
        if (!args.contains("input") || !args["input"].is_string()) {
            return make_tool_error("telos_verify requires string 'input'");
        }
        const std::string input = args["input"].get<std::string>();
        std::string author = "mcp-agent";
        if (args.contains("author")) {
            if (!args["author"].is_string() || args["author"].get<std::string>().empty()) {
                return make_tool_error("'author' must be a non-empty string");
            }
            author = args["author"].get<std::string>();
        }
        telos::TelosVerifyOptions verify_opts;
        if (args.contains("strict_dead_branches")) {
            if (!args["strict_dead_branches"].is_boolean()) {
                return make_tool_error("'strict_dead_branches' must be a boolean");
            }
            verify_opts.strict_dead_branches = args["strict_dead_branches"].get<bool>();
        }
        if (args.contains("strict_dead_code")) {
            if (!args["strict_dead_code"].is_boolean()) {
                return make_tool_error("'strict_dead_code' must be a boolean");
            }
            verify_opts.strict_dead_code = args["strict_dead_code"].get<bool>();
        }

        telos::TelosVerificationReport report;
        dendron::synth::SynthesisRegistry registry;
        telos::register_telos_synth_profile(
            registry,
            verify_opts,
            [&report](const telos::TelosVerificationReport& r) { report = r; });
        dendron::synth::SynthesisPipeline pipeline(registry);

        dendron::synth::SynthesisRequest req;
        req.profile_name = std::string(telos::kTelosSynthProfileName);
        req.payload_json = input;
        req.author_id = author;

        const dendron::synth::SynthesisResult synth_res =
            pipeline.verify_and_package(req, *sealer, current_time_ms());

        if (!synth_res.ok) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(synth_res.diagnostics);
            return make_tool_result(out, false);
        }

        OrderedJson out = OrderedJson::object();
        out["ok"] = true;
        out["bundle_id"] = synth_res.bundle_id;
        out["bundle_base64"] = dendron::synth::base64_encode(synth_res.bundle_lite3);
        out["candidate_sha256"] = synth_res.candidate_sha256;
        out["status"] = std::string(dendron::synth::bundle_status_name(synth_res.status));
        out["keyed"] = synth_res.keyed_seal;
        out["report"] = report_to_json(report);
        out["certificate"] = certificate_to_json(synth_res.certificate);
        out["diagnostics"] = OrderedJson::array();
        return make_tool_result(out, false);
    }

    if (name == "telos_patch_and_verify") {
        if (!args.contains("base") || !args["base"].is_string() || !args.contains("patch")) {
            return make_tool_error("telos_patch_and_verify requires string 'base' and 'patch'");
        }
        const std::string base_text = args["base"].get<std::string>();
        std::string patch_text;
        if (args["patch"].is_string()) {
            patch_text = args["patch"].get<std::string>();
        } else if (args["patch"].is_object()) {
            patch_text = args["patch"].dump();
        } else {
            return make_tool_error("'patch' must be a JSON object or JSON string");
        }

        std::string out_fmt = looks_like_sexpr_text(base_text) ? "sexpr" : "json";
        if (args.contains("output_format")) {
            if (!args["output_format"].is_string()) {
                return make_tool_error("'output_format' must be a string");
            }
            out_fmt = args["output_format"].get<std::string>();
            if (out_fmt != "sexpr" && out_fmt != "json") {
                return make_tool_error("'output_format' must be 'sexpr' or 'json'");
            }
        }

        telos::TelosVerifyOptions verify_opts;
        if (args.contains("strict_dead_branches")) {
            if (!args["strict_dead_branches"].is_boolean()) {
                return make_tool_error("'strict_dead_branches' must be a boolean");
            }
            verify_opts.strict_dead_branches = args["strict_dead_branches"].get<bool>();
        }
        if (args.contains("strict_dead_code")) {
            if (!args["strict_dead_code"].is_boolean()) {
                return make_tool_error("'strict_dead_code' must be a boolean");
            }
            verify_opts.strict_dead_code = args["strict_dead_code"].get<bool>();
        }

        const auto base_dec = telos::decode_telos_auto(base_text);
        if (!base_dec.ok) {
            return make_tool_result(
                OrderedJson{{"ok", false}, {"diagnostics", diagnostics_to_json(base_dec.diagnostics)}},
                false);
        }
        const auto patch_dec = telos::decode_patch_json(patch_text);
        if (!patch_dec.ok) {
            return make_tool_result(
                OrderedJson{{"ok", false}, {"diagnostics", diagnostics_to_json(patch_dec.diagnostics)}},
                false);
        }

        const telos::PatchOutcome res =
            telos::TelosVerifier::apply_and_verify_patch(base_dec.value, patch_dec.value, verify_opts);
        if (!res.ok || !res.verified.has_value()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["blast_radius"] = blast_radius_to_json(res.blast_radius);
            out["diagnostics"] = diagnostics_to_json(res.diagnostics);
            return make_tool_result(out, false);
        }

        const std::string encoded = (out_fmt == "sexpr")
                                        ? telos::encode_sexpr(res.verified->module())
                                        : telos::encode_json(res.verified->module());
        OrderedJson out = OrderedJson::object();
        out["ok"] = true;
        out["blast_radius"] = blast_radius_to_json(res.blast_radius);
        out["output_format"] = out_fmt;
        out["module"] = encoded;
        out["diagnostics"] = OrderedJson::array();
        return make_tool_result(out, false);
    }

    if (name == "telos_run_jit") {
        if (!args.contains("input") || !args["input"].is_string()) {
            return make_tool_error("telos_run_jit requires string 'input'");
        }
        const std::string input = args["input"].get<std::string>();
        std::string fn_name = "main";
        if (args.contains("fn")) {
            if (!args["fn"].is_string()) {
                return make_tool_error("'fn' must be a string");
            }
            fn_name = args["fn"].get<std::string>();
        }
        telos::CodegenOptions cg_opts;
        if (args.contains("opt_level")) {
            if (!args["opt_level"].is_string()) {
                return make_tool_error("'opt_level' must be 'O0' or 'O2'");
            }
            const std::string ol = args["opt_level"].get<std::string>();
            if (ol == "O0") {
                cg_opts.opt_level = telos::OptLevel::O0;
            } else if (ol == "O2") {
                cg_opts.opt_level = telos::OptLevel::O2;
            } else {
                return make_tool_error("'opt_level' must be 'O0' or 'O2'");
            }
        }

        const auto dec = telos::decode_telos_auto(input);
        if (!dec.ok) {
            return make_tool_result(
                OrderedJson{
                    {"ok", false},
                    {"exit_value", 0},
                    {"stdout", ""},
                    {"error", ""},
                    {"diagnostics", diagnostics_to_json(dec.diagnostics)},
                },
                false);
        }

        const auto ver = telos::TelosVerifier::verify(dec.value);
        if (!ver.ok || !ver.verified.has_value()) {
            return make_tool_result(
                OrderedJson{
                    {"ok", false},
                    {"exit_value", 0},
                    {"stdout", ""},
                    {"error", ""},
                    {"diagnostics", diagnostics_to_json(ver.diagnostics)},
                },
                false);
        }

        const CapturedJitResult cap = run_jit_capturing_stdout(*ver.verified, fn_name, cg_opts);
        if (!cap.capture_ok) {
            return make_tool_error("Failed to capture JIT stdout: " + cap.capture_error);
        }

        OrderedJson out = OrderedJson::object();
        out["ok"] = cap.jit.ok;
        out["exit_value"] = cap.jit.exit_value;
        out["stdout"] = cap.captured_stdout;
        out["error"] = cap.jit.error;
        out["diagnostics"] = OrderedJson::array();
        return make_tool_result(out, false);
    }

    if (name == "telos_build_native") {
        if (!args.contains("input") || !args["input"].is_string()) {
            return make_tool_error("telos_build_native requires string 'input'");
        }
        const std::string input = args["input"].get<std::string>();
        std::optional<std::string> out_path;
        std::optional<std::string> emit_ir_path;
        std::optional<std::string> emit_obj_path;
        std::optional<std::string> emit_header_path;
        telos::CodegenOptions cg_opts;

        auto read_opt_str = [&](const char* key, std::optional<std::string>& dst) -> bool {
            if (!args.contains(key) || args[key].is_null()) {
                return true;
            }
            if (!args[key].is_string()) {
                return false;
            }
            const std::string v = args[key].get<std::string>();
            if (!v.empty()) {
                dst = v;
            }
            return true;
        };

        if (!read_opt_str("out_path", out_path) || !read_opt_str("emit_ir_path", emit_ir_path) ||
            !read_opt_str("emit_obj_path", emit_obj_path) ||
            !read_opt_str("emit_header_path", emit_header_path)) {
            return make_tool_error("Path arguments must be strings");
        }
        if (args.contains("target_triple") && !args["target_triple"].is_null()) {
            if (!args["target_triple"].is_string()) {
                return make_tool_error("'target_triple' must be a string");
            }
            cg_opts.target_triple = args["target_triple"].get<std::string>();
        }
        if (args.contains("opt_level")) {
            if (!args["opt_level"].is_string()) {
                return make_tool_error("'opt_level' must be 'O0' or 'O2'");
            }
            const std::string ol = args["opt_level"].get<std::string>();
            if (ol == "O0") {
                cg_opts.opt_level = telos::OptLevel::O0;
            } else if (ol == "O2") {
                cg_opts.opt_level = telos::OptLevel::O2;
            } else {
                return make_tool_error("'opt_level' must be 'O0' or 'O2'");
            }
        }
        if (!out_path.has_value() && !emit_ir_path.has_value() && !emit_obj_path.has_value() &&
            !emit_header_path.has_value()) {
            return make_tool_error(
                "telos_build_native requires at least one of out_path, emit_ir_path, "
                "emit_obj_path, or emit_header_path");
        }

        const auto dec = telos::decode_telos_auto(input);
        if (!dec.ok) {
            return make_tool_result(
                OrderedJson{
                    {"ok", false},
                    {"out_path", out_path.value_or("")},
                    {"error", ""},
                    {"diagnostics", diagnostics_to_json(dec.diagnostics)},
                },
                false);
        }

        const auto ver = telos::TelosVerifier::verify(dec.value);
        if (!ver.ok || !ver.verified.has_value()) {
            return make_tool_result(
                OrderedJson{
                    {"ok", false},
                    {"out_path", out_path.value_or("")},
                    {"error", ""},
                    {"diagnostics", diagnostics_to_json(ver.diagnostics)},
                },
                false);
        }

        const std::string header = telos::TelosLlvmBackend::emit_c_header(*ver.verified);
        if (emit_header_path.has_value()) {
            std::string err;
            if (!write_text_file(*emit_header_path, header, err)) {
                return make_tool_result(
                    OrderedJson{{"ok", false},
                                {"out_path", out_path.value_or("")},
                                {"error", err},
                                {"diagnostics", OrderedJson::array()}},
                    false);
            }
        }

        const bool need_obj = emit_obj_path.has_value() || out_path.has_value();
        if (need_obj) {
            TempObjFileGuard temp_obj;
            std::string obj_path;
            if (emit_obj_path.has_value()) {
                obj_path = *emit_obj_path;
            } else {
                std::string err;
                if (!temp_obj.create(err)) {
                    return make_tool_result(
                        OrderedJson{{"ok", false},
                                    {"out_path", out_path.value_or("")},
                                    {"error", err},
                                    {"diagnostics", OrderedJson::array()}},
                        false);
                }
                obj_path = temp_obj.path;
            }

            const auto obj_res =
                telos::TelosLlvmBackend::emit_object(*ver.verified, obj_path, cg_opts);
            if (!obj_res.ok) {
                return make_tool_result(
                    OrderedJson{{"ok", false},
                                {"out_path", out_path.value_or("")},
                                {"error", obj_res.error},
                                {"diagnostics", OrderedJson::array()}},
                    false);
            }

            if (emit_ir_path.has_value()) {
                std::string err;
                if (!write_text_file(*emit_ir_path, obj_res.llvm_ir, err)) {
                    return make_tool_result(
                        OrderedJson{{"ok", false},
                                    {"out_path", out_path.value_or("")},
                                    {"error", err},
                                    {"diagnostics", OrderedJson::array()}},
                        false);
                }
            }

            if (out_path.has_value()) {
                const auto link_res =
                    telos::TelosLlvmBackend::link_executable(obj_path, *out_path);
                if (!link_res.ok) {
                    return make_tool_result(
                        OrderedJson{{"ok", false},
                                    {"out_path", *out_path},
                                    {"error", link_res.error},
                                    {"diagnostics", OrderedJson::array()}},
                        false);
                }
            }
        } else if (emit_ir_path.has_value()) {
            const auto ir_res = telos::TelosLlvmBackend::emit_ir(*ver.verified, cg_opts);
            if (!ir_res.ok) {
                return make_tool_result(
                    OrderedJson{{"ok", false},
                                {"out_path", ""},
                                {"error", ir_res.error},
                                {"diagnostics", OrderedJson::array()}},
                    false);
            }
            std::string err;
            if (!write_text_file(*emit_ir_path, ir_res.llvm_ir, err)) {
                return make_tool_result(
                    OrderedJson{{"ok", false},
                                {"out_path", ""},
                                {"error", err},
                                {"diagnostics", OrderedJson::array()}},
                    false);
            }
        }

        OrderedJson out = OrderedJson::object();
        out["ok"] = true;
        out["out_path"] = out_path.value_or("");
        out["header"] = header;
        out["error"] = "";
        out["diagnostics"] = OrderedJson::array();
        return make_tool_result(out, false);
    }

    if (name == "telos_inspect_graph") {
        if (!args.contains("input") || !args["input"].is_string()) {
            return make_tool_error("telos_inspect_graph requires string 'input'");
        }
        const std::string input = args["input"].get<std::string>();
        const auto dec = telos::decode_telos_auto(input);
        if (!dec.ok) {
            return make_tool_result(
                OrderedJson{{"ok", false}, {"diagnostics", diagnostics_to_json(dec.diagnostics)}},
                false);
        }

        const telos::TelosModule& mod = dec.value;
        const telos::LoweredGraph lowered = telos::lower_to_insight_graph(mod);
        const telos::TelosVerifyOutcome ver = telos::TelosVerifier::verify(mod);

        OrderedJson symbols = OrderedJson::array();
        for (const auto& ext : mod.externs) {
            OrderedJson s = OrderedJson::object();
            s["id"] = ext.id;
            s["name"] = ext.c_name;
            s["kind"] = "extern";
            s["ret_type"] = std::string(telos::type_to_string(ext.ret_type));
            s["effects"] = telos::effects_to_names(ext.effects);
            if (auto it = lowered.symbol_id_to_node_id.find(ext.id);
                it != lowered.symbol_id_to_node_id.end()) {
                s["node_id"] = it->second;
            }
            symbols.push_back(std::move(s));
        }
        for (const auto& fn : mod.functions) {
            OrderedJson s = OrderedJson::object();
            s["id"] = fn.id;
            s["name"] = fn.name;
            s["kind"] = "function";
            s["export_c"] = fn.export_c;
            s["ret_type"] = std::string(telos::type_to_string(fn.ret_type));
            s["effects"] = telos::effects_to_names(fn.effects);
            if (auto it = lowered.symbol_id_to_node_id.find(fn.id);
                it != lowered.symbol_id_to_node_id.end()) {
                s["node_id"] = it->second;
            }
            symbols.push_back(std::move(s));
        }

        OrderedJson branches = OrderedJson::array();
        for (const auto& br : lowered.branches) {
            OrderedJson bj = OrderedJson::object();
            bj["function_id"] = br.function_id;
            bj["branch_node"] = br.branch_node;
            bj["condition_expr"] = br.condition_expr;
            bj["json_path"] = br.json_path;
            branches.push_back(std::move(bj));
        }

        OrderedJson out = OrderedJson::object();
        out["ok"] = ver.ok;
        out["report"] = report_to_json(ver.report);
        out["nodes_count"] = lowered.graph.node_count();
        out["edges_count"] = lowered.graph.edge_count();
        out["symbols"] = std::move(symbols);
        out["branches"] = std::move(branches);
        out["diagnostics"] = diagnostics_to_json(ver.diagnostics);
        return make_tool_result(out, false);
    }

    unknown_tool_out = true;
    return {};
}

int run_mcp_stdio(int argc, char** argv) {
    SealerOptions sealer_opts;
    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--key-file") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-file requires a path\n";
                return 1;
            }
            sealer_opts.key_file = argv[++i];
        } else if (arg == "--key-id") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-id requires a string\n";
                return 1;
            }
            sealer_opts.key_id = argv[++i];
        } else if (arg == "--allow-unkeyed") {
            sealer_opts.allow_unkeyed = true;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for '--stdio'\n";
            return 1;
        }
    }

    if (sealer_opts.key_file.has_value() && sealer_opts.allow_unkeyed) {
        std::cerr << "Error: Cannot specify both --key-file and --allow-unkeyed\n";
        return 1;
    }

    // Ignore SIGPIPE so closed client stdout breaks cleanly instead of terminating the process
    std::signal(SIGPIPE, SIG_IGN);

    // Resolve sealer upfront: explicit invalid --key-file fails fast; missing key still allows
    // read-only tools while telos_verify fails closed.
    const SealerResolution sr = resolve_sealer(sealer_opts);
    if (!sr.ok && sealer_opts.key_file.has_value()) {
        std::cerr << "Error: " << sr.error << "\n";
        return 1;
    }

    BoundedLineReader reader(STDIN_FILENO, kMaxMcpLineBytes);
    std::string line;

    for (;;) {
        const LineReadStatus st = reader.read_line(line);
        if (st == LineReadStatus::Eof) {
            break;
        }
        if (st == LineReadStatus::IoError) {
            std::cerr << "MCP stdio read error: " << std::strerror(errno) << "\n";
            return 1;
        }
        if (st == LineReadStatus::LineTooLong) {
            if (!send_rpc_error(Json(nullptr), -32600,
                                "Invalid Request: line exceeds 1 MiB limit")) {
                break;
            }
            continue;
        }

        if (trim_whitespace(line).empty()) {
            continue;
        }

        if (!check_mcp_json_nesting(line, kMaxMcpJsonNestingDepth)) {
            if (!send_rpc_error(Json(nullptr), -32600,
                                "Invalid Request: JSON nesting depth exceeds limit")) {
                break;
            }
            continue;
        }

        const Json req = Json::parse(line, nullptr, false);
        if (req.is_discarded()) {
            if (!send_rpc_error(Json(nullptr), -32700, "Parse error: invalid JSON")) {
                break;
            }
            continue;
        }
        if (!req.is_object()) {
            if (!send_rpc_error(Json(nullptr), -32600, "Invalid Request: expected JSON object")) {
                break;
            }
            continue;
        }

        const bool has_id = req.contains("id");
        const Json id = has_id ? req["id"] : Json(nullptr);

        if (!req.contains("jsonrpc") || !req["jsonrpc"].is_string() ||
            req["jsonrpc"].get<std::string>() != "2.0" || !req.contains("method") ||
            !req["method"].is_string()) {
            const Json err_id = has_id ? id : Json(nullptr);
            if (!send_rpc_error(err_id, -32600,
                                "Invalid Request: missing jsonrpc '2.0' or method")) {
                break;
            }
            continue;
        }

        const std::string method = req["method"].get<std::string>();
        const Json params = req.contains("params") ? req["params"] : Json::object();

        // Notifications have no id and MUST NOT produce a response
        if (!has_id) {
            continue;
        }

        bool write_ok = true;
        try {
            if (method == "initialize") {
                OrderedJson result = OrderedJson::object();
                result["protocolVersion"] = "2024-11-05";
                result["capabilities"] = OrderedJson{
                    {"tools", OrderedJson::object()},
                    {"resources", OrderedJson::object()},
                };
                result["serverInfo"] = OrderedJson{
                    {"name", "telos"},
                    {"version", kTelosVersion},
                };
                write_ok = send_rpc_result(id, std::move(result));
            } else if (method == "ping") {
                write_ok = send_rpc_result(id, OrderedJson::object());
            } else if (method == "resources/list") {
                write_ok = send_rpc_result(id, build_resources_list());
            } else if (method == "resources/read") {
                if (!params.is_object() || !params.contains("uri") || !params["uri"].is_string()) {
                    write_ok = send_rpc_error(id, -32602, "Invalid params: 'uri' string is required");
                } else {
                    const std::string uri = params["uri"].get<std::string>();
                    if (uri == "telos://schema") {
                        OrderedJson res = OrderedJson::object();
                        res["contents"] = OrderedJson::array({
                            OrderedJson{
                                {"uri", uri},
                                {"mimeType", "application/schema+json"},
                                {"text", telos::build_telos_json_schema()},
                            },
                        });
                        write_ok = send_rpc_result(id, std::move(res));
                    } else if (uri == "telos://sexpr-grammar") {
                        OrderedJson res = OrderedJson::object();
                        res["contents"] = OrderedJson::array({
                            OrderedJson{
                                {"uri", uri},
                                {"mimeType", "text/plain"},
                                {"text", telos::sexpr_grammar_spec()},
                            },
                        });
                        write_ok = send_rpc_result(id, std::move(res));
                    } else {
                        write_ok = send_rpc_error(id, -32602, "Unknown resource URI: " + uri);
                    }
                }
            } else if (method == "tools/list") {
                write_ok = send_rpc_result(id, build_tools_list());
            } else if (method == "tools/call") {
                if (!params.is_object() || !params.contains("name") || !params["name"].is_string()) {
                    write_ok =
                        send_rpc_error(id, -32602, "Invalid params: tool 'name' string is required");
                } else {
                    const std::string tool_name = params["name"].get<std::string>();
                    const Json tool_args =
                        params.contains("arguments") ? params["arguments"] : Json::object();

                    bool unknown_tool = false;
                    OrderedJson tool_res = handle_tool_call(
                        tool_name, tool_args, sr.sealer.get(), sr.error, unknown_tool);
                    if (unknown_tool) {
                        write_ok = send_rpc_error(id, -32602, "Unknown tool: " + tool_name);
                    } else {
                        write_ok = send_rpc_result(id, std::move(tool_res));
                    }
                }
            } else {
                write_ok = send_rpc_error(id, -32601, "Method not found: " + method);
            }
        } catch (const std::exception& ex) {
            std::cerr << "MCP internal error handling '" << method << "': " << ex.what() << "\n";
            write_ok = send_rpc_error(id, -32603, std::string("Internal error: ") + ex.what());
        }

        if (!write_ok) {
            break;
        }
    }

    return 0;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        print_usage(std::cerr);
        return 1;
    }

    const std::string_view cmd = argv[1];
    if (cmd == "-h" || cmd == "--help") {
        print_usage(std::cout);
        return 0;
    }
    if (cmd == "--version") {
        std::cout << "telos " << kTelosVersion << "\n";
        return 0;
    }
    if (cmd == "--stdio") {
        return run_mcp_stdio(argc, argv);
    }
    if (cmd == "schema") {
        return cmd_schema(argc, argv);
    }
    if (cmd == "fmt") {
        return cmd_fmt(argc, argv);
    }
    if (cmd == "verify") {
        return cmd_verify(argc, argv);
    }
    if (cmd == "patch") {
        return cmd_patch(argc, argv);
    }
    if (cmd == "run") {
        return cmd_run(argc, argv);
    }
    if (cmd == "build") {
        return cmd_build(argc, argv);
    }

    std::cerr << "Error: unknown subcommand '" << cmd << "'\n";
    print_usage(std::cerr);
    return 1;
}
