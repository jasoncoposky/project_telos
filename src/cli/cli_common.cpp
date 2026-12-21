#include "cli_common.hpp"

#include "telos/synth_profile.hpp"

#include "buffer_view.hpp"

#include <algorithm>
#include <array>
#include <cctype>
#include <cerrno>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <thread>
#include <unistd.h>
#include <utility>

namespace telos::cli {

namespace {

bool has_nul_byte(std::span<const uint8_t> bytes) noexcept {
    return std::find(bytes.begin(), bytes.end(), static_cast<uint8_t>(0)) != bytes.end();
}

}  // namespace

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

ReadResult read_stdin_bounded(size_t max_bytes) {
    ReadResult res;
    std::array<char, 8192> chunk{};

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

ReadResult read_file_bounded(const std::string& path_or_dash, size_t max_bytes) {
    if (path_or_dash == "-") {
        return read_stdin_bounded(max_bytes);
    }

    ReadResult res;
    std::array<char, 8192> chunk{};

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

bool write_file_bytes(const std::string& path, std::span<const uint8_t> bytes, std::string& err) {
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

bool write_file_text(const std::string& path, std::string_view text, std::string& err) {
    return write_file_bytes(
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

bool TempObjFileGuard::create(std::string& err) {
    std::error_code ec;
    std::filesystem::path dir = std::filesystem::temp_directory_path(ec);
    if (ec || dir.empty()) {
        dir = "/tmp";
    }
    const std::string tmpl = (dir / "telos_obj_XXXXXX.o").string();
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

TempObjFileGuard::~TempObjFileGuard() {
    if (!path.empty()) {
        std::error_code ec;
        std::filesystem::remove(path, ec);
    }
}

// ============================================================================
// Sealer Resolution (Fail-Closed Keyed Policy)
// ============================================================================

ResolvedSealer resolve_sealer(const SealerConfig& cfg, bool required) {
    ResolvedSealer res;
    if (cfg.key_file.has_value() && cfg.allow_unkeyed) {
        res.error = "Cannot specify both --key-file and --allow-unkeyed";
        return res;
    }

    if (cfg.key_file.has_value()) {
        const ReadResult kf = read_file_bounded(*cfg.key_file, kMaxKeyFileBytes);
        if (!kf.ok) {
            res.error = kf.error;
            return res;
        }
        const std::string raw(reinterpret_cast<const char*>(kf.bytes.data()), kf.bytes.size());
        const std::string trimmed = trim_whitespace(raw);
        if (trimmed.empty()) {
            res.error = "Key file '" + *cfg.key_file + "' is empty";
            return res;
        }
        const std::string kid = cfg.key_id.value_or("telos-key");
        auto hmac = std::make_unique<dendron::synth::HmacSha256Sealer>(kid, trimmed);
        if (!hmac->valid()) {
            res.error = "Failed to initialize HMAC-SHA256 sealer from key file '" +
                        *cfg.key_file + "'";
            return res;
        }
        res.sealer = std::move(hmac);
        res.ok = true;
        return res;
    }

    if (cfg.allow_unkeyed) {
        res.sealer = std::make_unique<dendron::synth::Sha256IntegritySealer>();
        res.ok = true;
        return res;
    }

    const char* env_key = std::getenv("TELOS_HMAC_KEY");
    if (env_key != nullptr) {
        const std::string trimmed = trim_whitespace(env_key);
        if (!trimmed.empty()) {
            std::string kid = "env-key";
            if (cfg.key_id.has_value()) {
                kid = *cfg.key_id;
            } else if (const char* env_kid = std::getenv("TELOS_HMAC_KEY_ID");
                       env_kid != nullptr && env_kid[0] != '\0') {
                kid = env_kid;
            }
            auto hmac = std::make_unique<dendron::synth::HmacSha256Sealer>(kid, trimmed);
            if (!hmac->valid()) {
                res.error = "Failed to initialize HMAC-SHA256 sealer from TELOS_HMAC_KEY";
                res.ok = !required;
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
    res.ok = !required;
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

LoadedVerifiedModule load_and_verify_input(const std::string& input_path,
                                           const SealerConfig& sealer_cfg,
                                           telos::TelosVerifyOptions verify_opts) {
    LoadedVerifiedModule out;

    if (sealer_cfg.key_file.has_value() && sealer_cfg.allow_unkeyed) {
        out.exit_code = 1;
        out.error = "Cannot specify both --key-file and --allow-unkeyed";
        return out;
    }

    const ReadResult rr = read_file_bounded(input_path, telos::kMaxWireBytes);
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
        const ResolvedSealer sr = resolve_sealer(sealer_cfg, true);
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

}  // namespace telos::cli
