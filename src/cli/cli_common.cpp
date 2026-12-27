#include "cli_common.hpp"

#include "telos/synth_profile.hpp"

#include "buffer_view.hpp"

#include <algorithm>
#include <array>
#include <cctype>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <filesystem>
#include <fstream>
#include <functional>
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

bool has_matching_function(const telos::TelosModule& mod, std::string_view fn_filter) noexcept {
    for (const auto& fn : mod.functions) {
        if (fn.id == fn_filter || fn.name == fn_filter) {
            return true;
        }
    }
    return false;
}

bool parse_opt_level(std::string_view value, telos::OptLevel& out, bool cli_flag) noexcept {
    if (cli_flag) {
        if (value == "-O0") {
            out = telos::OptLevel::O0;
            return true;
        }
        if (value == "-O2") {
            out = telos::OptLevel::O2;
            return true;
        }
        if (value == "-O3") {
            out = telos::OptLevel::O3;
            return true;
        }
        return false;
    }
    if (value == "O0") {
        out = telos::OptLevel::O0;
        return true;
    }
    if (value == "O2") {
        out = telos::OptLevel::O2;
        return true;
    }
    if (value == "O3") {
        out = telos::OptLevel::O3;
        return true;
    }
    return false;
}

bool is_valid_cpu_name(std::string_view cpu) noexcept {
    if (cpu.empty() || cpu.size() > 128) {
        return false;
    }
    const auto is_alnum_ascii = [](char c) noexcept {
        return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9');
    };
    if (!is_alnum_ascii(cpu.front())) {
        return false;
    }
    for (size_t i = 1; i < cpu.size(); ++i) {
        const char c = cpu[i];
        if (!is_alnum_ascii(c) && c != '.' && c != '_' && c != '-') {
            return false;
        }
    }
    return true;
}

bool parse_bounded_size_t(std::string_view sv, size_t min_val, size_t max_val, size_t& out) noexcept {
    if (sv.empty() || sv.size() > 6) {
        return false;
    }
    size_t val = 0;
    for (const char c : sv) {
        if (c < '0' || c > '9') {
            return false;
        }
        val = val * 10 + static_cast<size_t>(c - '0');
    }
    if (val < min_val || val > max_val) {
        return false;
    }
    out = val;
    return true;
}

bool parse_max_mutants_value(std::string_view sv, size_t& out) noexcept {
    return parse_bounded_size_t(sv, 1, kMaxMutantsUpperBound, out);
}

bool parse_non_negative_size_t(std::string_view sv, size_t& out) noexcept {
    if (sv.empty()) {
        return false;
    }
    size_t val = 0;
    const auto [ptr, ec] = std::from_chars(sv.data(), sv.data() + sv.size(), val);
    if (ec != std::errc{} || ptr != sv.data() + sv.size()) {
        return false;
    }
    out = val;
    return true;
}

CliFlagParseStatus try_parse_graph_gate_cli_flag(int argc,
                                                 char** argv,
                                                 int& idx,
                                                 telos::TelosVerifyOptions& opts,
                                                 std::string& err_out) {
    const std::string_view arg = argv[idx];
    if (arg == "--no-constant-time") {
        opts.strict_constant_time = false;
        return CliFlagParseStatus::Matched;
    }
    if (arg == "--no-mutual-recursion") {
        opts.strict_mutual_recursion = false;
        return CliFlagParseStatus::Matched;
    }
    if (arg == "--no-lock-hazards") {
        opts.strict_lock_hazards = false;
        return CliFlagParseStatus::Matched;
    }
    if (arg == "--strict-lock-blocking") {
        opts.strict_lock_blocking = true;
        return CliFlagParseStatus::Matched;
    }
    if (arg == "--strict-lock-alloc") {
        opts.strict_lock_alloc = true;
        return CliFlagParseStatus::Matched;
    }
    if (arg == "--strict-hot-loops") {
        opts.strict_hot_loop_hazards = true;
        return CliFlagParseStatus::Matched;
    }
    if (arg == "--max-stack-depth") {
        if (idx + 1 >= argc) {
            err_out = "--max-stack-depth requires a non-negative integer";
            return CliFlagParseStatus::Error;
        }
        const std::string_view val_sv = argv[++idx];
        size_t val = 0;
        if (!parse_non_negative_size_t(val_sv, val)) {
            err_out = "invalid --max-stack-depth value '" + std::string(val_sv) +
                      "' (expected non-negative integer)";
            return CliFlagParseStatus::Error;
        }
        opts.max_stack_depth = val;
        return CliFlagParseStatus::Matched;
    }
    if (arg == "--max-coupling") {
        if (idx + 1 >= argc) {
            err_out = "--max-coupling requires a non-negative integer";
            return CliFlagParseStatus::Error;
        }
        const std::string_view val_sv = argv[++idx];
        size_t val = 0;
        if (!parse_non_negative_size_t(val_sv, val)) {
            err_out = "invalid --max-coupling value '" + std::string(val_sv) +
                      "' (expected non-negative integer)";
            return CliFlagParseStatus::Error;
        }
        opts.max_modref_clusters = val;
        return CliFlagParseStatus::Matched;
    }
    return CliFlagParseStatus::NotMatched;
}

bool has_mutation_jit_infra_error(const telos::MutationAuditReport& report) noexcept {
    for (const auto& d : report.diagnostics) {
        if (d.code == "JitExecutionError") {
            return true;
        }
    }
    return false;
}

std::string format_mutation_jit_infra_errors(const telos::MutationAuditReport& report) {
    std::string combined;
    for (const auto& d : report.diagnostics) {
        if (d.code == "JitExecutionError") {
            if (!combined.empty()) {
                combined.append("; ");
            }
            combined.append(d.message.empty() ? d.actual : d.message);
        }
    }
    return combined.empty() ? std::string("unknown JIT execution error") : combined;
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

ReadResult read_file_bounded(const std::string& path_or_dash,
                             size_t max_bytes,
                             bool allow_stdin) {
    if (path_or_dash == "-") {
        if (!allow_stdin) {
            ReadResult res;
            res.error = "Reading from stdin ('-') is not permitted in this context";
            return res;
        }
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
        const ReadResult kf =
            read_file_bounded(*cfg.key_file, kMaxKeyFileBytes, /*allow_stdin=*/false);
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

OrderedJson synthesized_invariants_to_json(
    const std::vector<telos::SynthesizedLoopInvariants>& synth) {
    OrderedJson arr = OrderedJson::array();
    for (const auto& si : synth) {
        OrderedJson item = OrderedJson::object();
        item["function_id"] = si.function_id;
        item["loop_json_path"] = si.loop_json_path;
        item["engine"] = si.engine;
        item["invariants_sexpr"] = si.invariants_sexpr;
        arr.push_back(std::move(item));
    }
    return arr;
}

OrderedJson graph_gates_to_json(const telos::TelosVerificationReport& r) {
    OrderedJson gg = OrderedJson::object();
    gg["lcp_constants_found"] = r.lcp_constants_found;
    gg["lcp_branches_pruned"] = r.lcp_branches_pruned;
    gg["alias_edges_materialized"] = r.alias_edges_materialized;
    gg["memory_ssa_annotations"] = r.memory_ssa_annotations;
    gg["svfg_edges_materialized"] = r.svfg_edges_materialized;
    gg["cdg_edges_materialized"] = r.cdg_edges_materialized;
    gg["constant_time_fns_verified"] = r.constant_time_fns_verified;
    gg["constant_time_violations"] = r.constant_time_violations;
    gg["mutual_recursion_sccs"] = r.mutual_recursion_sccs;
    gg["lock_hazards"] = r.lock_hazards;
    gg["hot_loop_hazards"] = r.hot_loop_hazards;
    gg["max_call_depth"] = r.max_call_depth;
    gg["modref_cluster_count"] = r.modref_cluster_count;

    OrderedJson prov = OrderedJson::array();
    for (const auto& f : r.provenance_findings) {
        OrderedJson item = OrderedJson::object();
        item["module_name"] = f.module_name;
        item["fn_id"] = f.fn_id;
        item["alloc_kind"] = f.alloc_kind;
        item["json_path"] = f.json_path;
        item["recommended_type"] = f.recommended_type;
        item["escapes_scope"] = f.escapes_scope;
        item["has_shared_ownership"] = f.has_shared_ownership;
        item["is_read_only"] = f.is_read_only;
        prov.push_back(std::move(item));
    }
    gg["provenance_findings"] = std::move(prov);

    OrderedJson lock_h = OrderedJson::array();
    for (const auto& f : r.lock_hazard_findings) {
        OrderedJson item = OrderedJson::object();
        item["module_name"] = f.module_name;
        item["fn_id"] = f.fn_id;
        item["json_path"] = f.json_path;
        item["hazard_kind"] = f.hazard_kind;
        item["detail"] = f.detail;
        lock_h.push_back(std::move(item));
    }
    gg["lock_hazard_findings"] = std::move(lock_h);

    OrderedJson hot_h = OrderedJson::array();
    for (const auto& f : r.hot_loop_findings) {
        OrderedJson item = OrderedJson::object();
        item["module_name"] = f.module_name;
        item["fn_id"] = f.fn_id;
        item["json_path"] = f.json_path;
        item["hazard_kind"] = f.hazard_kind;
        item["detail"] = f.detail;
        hot_h.push_back(std::move(item));
    }
    gg["hot_loop_findings"] = std::move(hot_h);

    return gg;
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
    obj["vc_checks_passed"] = r.vc_checks_passed;
    obj["vc_checks_failed"] = r.vc_checks_failed;
    obj["loops_proved"] = r.loops_proved;
    obj["tests_audited"] = r.tests_audited;
    obj["feasible_paths"] = r.feasible_paths;
    obj["covered_paths"] = r.covered_paths;
    obj["paths_truncated"] = r.paths_truncated;
    obj["taint_violations"] = r.taint_violations;
    obj["typestate_violations"] = r.typestate_violations;
    obj["concurrency_violations"] = r.concurrency_violations;
    obj["slice_bounds_proved"] = r.slice_bounds_proved;
    obj["overflow_proved"] = r.overflow_proved;
    if (!r.synthesized_invariants.empty()) {
        obj["synthesized_invariants"] = synthesized_invariants_to_json(r.synthesized_invariants);
    }
    obj["graph_gates"] = graph_gates_to_json(r);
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

OrderedJson coverage_to_json(const telos::PathCoverageReport& cov) {
    OrderedJson obj = OrderedJson::object();
    obj["total_feasible_paths"] = cov.total_feasible_paths;
    obj["covered_paths"] = cov.covered_paths;
    obj["coverage_pct"] = cov.coverage_pct;
    obj["truncated"] = cov.truncated;
    OrderedJson uncovered = OrderedJson::array();
    for (const auto& u : cov.uncovered_paths) {
        OrderedJson item = OrderedJson::object();
        item["path_id"] = u.path_id;
        item["function_id"] = u.function_id;
        item["witness_json"] = u.witness_json;
        uncovered.push_back(std::move(item));
    }
    obj["uncovered_paths"] = std::move(uncovered);
    return obj;
}

OrderedJson test_suite_result_to_json(const telos::TestSuiteRunResult& res) {
    OrderedJson obj = OrderedJson::object();
    obj["ok"] = res.ok;
    obj["total_tests"] = res.results.size();
    obj["passed_tests"] = res.passed_tests;
    obj["failed_tests"] = res.failed_tests;
    obj["coverage"] = coverage_to_json(res.coverage);
    OrderedJson results = OrderedJson::array();
    for (const auto& r : res.results) {
        OrderedJson item = OrderedJson::object();
        item["test_id"] = r.test_id;
        item["target_fn_id"] = r.target_fn_id;
        item["passed"] = r.passed;
        item["expected"] = r.expected_str;
        item["actual"] = r.actual_str;
        item["error"] = r.error;
        results.push_back(std::move(item));
    }
    obj["results"] = std::move(results);
    obj["error"] = res.error;
    return obj;
}

OrderedJson test_decls_to_json(const std::vector<telos::TestDecl>& tests) {
    if (tests.empty()) {
        return OrderedJson::array();
    }
    telos::TelosPatch patch;
    patch.upsert_tests = tests;
    auto parsed = OrderedJson::parse(telos::encode_patch_json(patch), nullptr, false);
    if (parsed.is_discarded() || !parsed.is_object() || !parsed.contains("upsert_tests") ||
        !parsed["upsert_tests"].is_array()) {
        return OrderedJson::array();
    }
    return std::move(parsed["upsert_tests"]);
}

OrderedJson mutation_report_to_json(const telos::MutationAuditReport& report,
                                    std::optional<std::string_view> captured_stdout) {
    OrderedJson obj = OrderedJson::object();
    obj["ok"] = report.ok;
    obj["total_mutants"] = report.total_mutants;
    obj["equivalent_mutants"] = report.equivalent_mutants;
    obj["killed_by_contract"] = report.killed_by_contract;
    obj["killed_by_test"] = report.killed_by_test;
    obj["survived_ambiguities"] = report.survived_ambiguities;
    obj["mutation_score_pct"] = report.mutation_score_pct;

    OrderedJson weaknesses = OrderedJson::array();
    for (const auto& cw : report.contract_weaknesses) {
        OrderedJson item = OrderedJson::object();
        item["mutant_id"] = cw.mutant_id;
        item["function_id"] = cw.function_id;
        item["json_path"] = cw.json_path;
        item["operator"] = cw.operator_name;
        item["original_sexpr"] = cw.original_sexpr;
        item["mutated_sexpr"] = cw.mutated_sexpr;
        item["killed_by_test_id"] = cw.killed_by_test_id;
        weaknesses.push_back(std::move(item));
    }
    obj["contract_weaknesses"] = std::move(weaknesses);

    OrderedJson ambiguities = OrderedJson::array();
    for (const auto& sa : report.spec_ambiguities) {
        OrderedJson item = OrderedJson::object();
        item["mutant_id"] = sa.mutant_id;
        item["function_id"] = sa.function_id;
        item["json_path"] = sa.json_path;
        item["operator"] = sa.operator_name;
        item["original_sexpr"] = sa.original_sexpr;
        item["mutated_sexpr"] = sa.mutated_sexpr;
        if (!sa.distinguishing_args_json.empty()) {
            auto parsed = OrderedJson::parse(sa.distinguishing_args_json, nullptr, false);
            if (!parsed.is_discarded()) {
                item["distinguishing_args"] = std::move(parsed);
            } else {
                item["distinguishing_args"] = sa.distinguishing_args_json;
            }
        } else {
            item["distinguishing_args"] = std::string{};
        }
        item["orig_output"] = sa.orig_output;
        item["mutant_output"] = sa.mutant_output;
        ambiguities.push_back(std::move(item));
    }
    obj["spec_ambiguities"] = std::move(ambiguities);

    if (captured_stdout.has_value()) {
        obj["stdout"] = std::string(*captured_stdout);
    }
    obj["diagnostics"] = diagnostics_to_json(report.diagnostics);
    return obj;
}

// ============================================================================
// Shared Input Loader + Verifier (for run & build)
// ============================================================================

LoadedVerifiedModule load_and_verify_input(const std::string& input_path,
                                           const SealerConfig& sealer_cfg,
                                           telos::TelosVerifyOptions verify_opts,
                                           bool allow_stdin) {
    LoadedVerifiedModule out;

    if (sealer_cfg.key_file.has_value() && sealer_cfg.allow_unkeyed) {
        out.exit_code = 1;
        out.error = "Cannot specify both --key-file and --allow-unkeyed";
        return out;
    }

    const ReadResult rr = read_file_bounded(input_path, telos::kMaxWireBytes, allow_stdin);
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
// Captured-Stdout ORC JIT Runners (Safe for MCP --stdio!)
// ============================================================================

namespace {

bool capture_stdout_during(const std::function<void()>& fn,
                           std::string& captured_stdout,
                           std::string& capture_err) {
    captured_stdout.clear();
    capture_err.clear();

    std::fflush(stdout);

    const int saved_stdout = fcntl(STDOUT_FILENO, F_DUPFD_CLOEXEC, 0);
    if (saved_stdout < 0) {
        capture_err = std::string("fcntl(F_DUPFD_CLOEXEC) failed: ") + std::strerror(errno);
        return false;
    }

    int cap_pipe[2] = {-1, -1};
    if (pipe2(cap_pipe, O_CLOEXEC) != 0) {
        close(saved_stdout);
        capture_err = std::string("pipe2() failed: ") + std::strerror(errno);
        return false;
    }

    int dup_rc = -1;
    do {
        dup_rc = dup2(cap_pipe[1], STDOUT_FILENO);
    } while (dup_rc < 0 && errno == EINTR);
    if (dup_rc < 0) {
        close(saved_stdout);
        close(cap_pipe[0]);
        close(cap_pipe[1]);
        capture_err = std::string("dup2() failed: ") + std::strerror(errno);
        return false;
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
                try {
                    reader_thread.join();
                } catch (...) {
                }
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

    fn();
    guard.restore();

    captured_stdout = std::move(captured);
    return true;
}

}  // namespace

CapturedJitResult run_jit_capturing_stdout(const telos::VerifiedTelosModule& verified,
                                           std::string_view fn_name,
                                           const telos::CodegenOptions& opts) {
    CapturedJitResult res;
    res.capture_ok = capture_stdout_during(
        [&]() { res.jit = telos::TelosLlvmBackend::run_jit(verified, fn_name, opts); },
        res.captured_stdout,
        res.capture_error);
    return res;
}

CapturedJitResult run_workspace_jit_capturing_stdout(const telos::VerifiedWorkspace& ws,
                                                     std::string_view entry_module,
                                                     std::string_view entry_fn,
                                                     const telos::CodegenOptions& opts) {
    CapturedJitResult res;
    res.capture_ok = capture_stdout_during(
        [&]() {
            res.jit = telos::TelosLlvmBackend::run_workspace_jit(ws, entry_module, entry_fn, opts);
        },
        res.captured_stdout,
        res.capture_error);
    return res;
}

CapturedTestSuiteResult run_tests_jit_capturing_stdout(const telos::VerifiedTelosModule& verified,
                                                       const telos::CodegenOptions& opts) {
    CapturedTestSuiteResult res;
    res.capture_ok = capture_stdout_during(
        [&]() { res.run = telos::TelosLlvmBackend::run_tests_jit(verified, opts); },
        res.captured_stdout,
        res.capture_error);
    return res;
}

CapturedTestSuiteResult run_workspace_tests_jit_capturing_stdout(
    const telos::VerifiedWorkspace& ws,
    const telos::CodegenOptions& opts) {
    CapturedTestSuiteResult res;
    res.capture_ok = capture_stdout_during(
        [&]() { res.run = telos::TelosLlvmBackend::run_workspace_tests_jit(ws, opts); },
        res.captured_stdout,
        res.capture_error);
    return res;
}

CapturedTestSynthResult synthesize_tests_jit_capturing_stdout(
    const telos::VerifiedTelosModule& verified,
    std::string_view fn_filter,
    const telos::CodegenOptions& opts) {
    CapturedTestSynthResult res;
    res.capture_ok = capture_stdout_during(
        [&]() {
            res.synth = telos::TelosLlvmBackend::synthesize_tests_jit(verified, fn_filter, opts);
        },
        res.captured_stdout,
        res.capture_error);
    return res;
}

CapturedMutationAuditResult audit_mutations_jit_capturing_stdout(
    const telos::VerifiedTelosModule& verified,
    const telos::MutationAuditOptions& mut_opts,
    const telos::CodegenOptions& cg_opts) {
    CapturedMutationAuditResult res;
    res.capture_ok = capture_stdout_during(
        [&]() {
            res.report =
                telos::TelosLlvmBackend::audit_mutations_jit(verified, mut_opts, cg_opts);
        },
        res.captured_stdout,
        res.capture_error);
    return res;
}

CapturedContractExplainResult explain_module_contracts_jit_capturing_stdout(
    const telos::VerifiedTelosModule& verified,
    const telos::ContractExplainOptions& opts,
    const telos::CodegenOptions& cg_opts) {
    CapturedContractExplainResult res;
    res.capture_ok = capture_stdout_during(
        [&]() {
            res.report = telos::TelosLlvmBackend::explain_module_contracts_jit(
                verified, opts, cg_opts);
        },
        res.captured_stdout,
        res.capture_error);
    return res;
}

CapturedContractExplainResult explain_workspace_contracts_jit_capturing_stdout(
    const telos::VerifiedWorkspace& ws,
    std::string_view module_filter,
    const telos::ContractExplainOptions& opts,
    const telos::CodegenOptions& cg_opts) {
    CapturedContractExplainResult res;
    res.capture_ok = capture_stdout_during(
        [&]() {
            res.report = telos::TelosLlvmBackend::explain_workspace_contracts_jit(
                ws, module_filter, opts, cg_opts);
        },
        res.captured_stdout,
        res.capture_error);
    return res;
}

}  // namespace telos::cli
