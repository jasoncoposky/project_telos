#pragma once

#include "telos/codec.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/mutator.hpp"
#include "telos/verifier.hpp"
#include "telos/workspace.hpp"

#include "dendron/synth.hpp"

#include <nlohmann/json.hpp>

#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace telos::cli {

using Json = nlohmann::json;
using OrderedJson = nlohmann::ordered_json;

inline constexpr size_t kMaxMcpLineBytes = 1048576;  // 1 MiB
inline constexpr size_t kMaxMcpJsonNestingDepth =
    static_cast<size_t>(telos::kMaxIrDepth) * 4 + 64;
inline constexpr size_t kMaxKeyFileBytes = 65536;
inline constexpr size_t kMaxMutantsUpperBound = 128;
inline constexpr size_t kMaxExplainExamplesUpperBound = 64;
inline constexpr size_t kMaxSynthTimeoutMs = 600000;
inline constexpr std::string_view kTelosVersion = telos::kTelosVersion;

bool check_mcp_json_nesting(std::string_view line, size_t max_depth) noexcept;
int64_t current_time_ms();
std::string trim_whitespace(std::string_view sv);

bool has_extension_ci(std::string_view path, std::string_view ext) noexcept;
bool has_text_telos_extension(std::string_view path) noexcept;
bool has_lite3_module_extension(std::string_view path) noexcept;
bool looks_like_text_telos(std::span<const uint8_t> bytes) noexcept;
bool looks_like_sexpr_text(std::string_view text) noexcept;
bool has_matching_function(const telos::TelosModule& mod, std::string_view fn_filter) noexcept;
bool parse_opt_level(std::string_view value, telos::OptLevel& out, bool cli_flag = false) noexcept;
bool is_valid_cpu_name(std::string_view cpu) noexcept;
bool parse_max_mutants_value(std::string_view sv, size_t& out) noexcept;
bool parse_bounded_size_t(std::string_view sv, size_t min_val, size_t max_val, size_t& out) noexcept;
bool parse_non_negative_size_t(std::string_view sv, size_t& out) noexcept;

enum class CliFlagParseStatus : uint8_t {
    NotMatched,
    Matched,
    Error,
};

CliFlagParseStatus try_parse_graph_gate_cli_flag(int argc,
                                                 char** argv,
                                                 int& idx,
                                                 telos::TelosVerifyOptions& opts,
                                                 std::string& err_out);
bool has_mutation_jit_infra_error(const telos::MutationAuditReport& report) noexcept;
std::string format_mutation_jit_infra_errors(const telos::MutationAuditReport& report);

struct ReadResult {
    bool ok = false;
    std::vector<uint8_t> bytes;
    std::string error;
};

ReadResult read_stdin_bounded(size_t max_bytes);
ReadResult read_file_bounded(const std::string& path_or_dash,
                             size_t max_bytes,
                             bool allow_stdin = true);
bool write_file_bytes(const std::string& path, std::span<const uint8_t> bytes, std::string& err);
bool write_file_text(const std::string& path, std::string_view text, std::string& err);
bool write_all_fd(int fd, std::string_view data);

struct TempObjFileGuard {
    std::string path;

    bool create(std::string& err);
    ~TempObjFileGuard();

    TempObjFileGuard() = default;
    TempObjFileGuard(const TempObjFileGuard&) = delete;
    TempObjFileGuard& operator=(const TempObjFileGuard&) = delete;
};

struct SealerConfig {
    std::optional<std::string> key_file;
    std::optional<std::string> key_id;
    bool allow_unkeyed = false;
};

struct ResolvedSealer {
    bool ok = false;
    std::unique_ptr<dendron::synth::IBundleSealer> sealer;
    std::string error;
};

ResolvedSealer resolve_sealer(const SealerConfig& cfg, bool required = true);

OrderedJson diagnostics_to_json(const std::vector<dendron::synth::RepairDiagnostic>& diags);
OrderedJson synthesized_invariants_to_json(
    const std::vector<telos::SynthesizedLoopInvariants>& synth);
OrderedJson report_to_json(const telos::TelosVerificationReport& r);
OrderedJson certificate_to_json(const dendron::synth::VerificationCertificate& cert);
OrderedJson blast_radius_to_json(const telos::PatchBlastRadius& br);
OrderedJson coverage_to_json(const telos::PathCoverageReport& cov);
OrderedJson test_suite_result_to_json(const telos::TestSuiteRunResult& res);
OrderedJson test_decls_to_json(const std::vector<telos::TestDecl>& tests);
OrderedJson mutation_report_to_json(
    const telos::MutationAuditReport& report,
    std::optional<std::string_view> captured_stdout = std::nullopt);

struct LoadedVerifiedModule {
    bool ok = false;
    int exit_code = 1;  // 1 = IO/usage/sealer/unpack error, 2 = repairable diagnostics
    std::optional<telos::VerifiedTelosModule> verified;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
    std::string error;
};

LoadedVerifiedModule load_and_verify_input(const std::string& input_path,
                                           const SealerConfig& sealer_cfg,
                                           telos::TelosVerifyOptions verify_opts,
                                           bool allow_stdin = true);

struct CapturedJitResult {
    telos::JitRunResult jit;
    std::string captured_stdout;
    bool capture_ok = true;
    std::string capture_error;
};

CapturedJitResult run_jit_capturing_stdout(const telos::VerifiedTelosModule& verified,
                                           std::string_view fn_name,
                                           const telos::CodegenOptions& opts);
CapturedJitResult run_workspace_jit_capturing_stdout(const telos::VerifiedWorkspace& ws,
                                                     std::string_view entry_module,
                                                     std::string_view entry_fn,
                                                     const telos::CodegenOptions& opts);

struct CapturedTestSuiteResult {
    telos::TestSuiteRunResult run;
    std::string captured_stdout;
    bool capture_ok = true;
    std::string capture_error;
};

CapturedTestSuiteResult run_tests_jit_capturing_stdout(const telos::VerifiedTelosModule& verified,
                                                       const telos::CodegenOptions& opts);
CapturedTestSuiteResult run_workspace_tests_jit_capturing_stdout(
    const telos::VerifiedWorkspace& ws,
    const telos::CodegenOptions& opts);

struct CapturedTestSynthResult {
    telos::TestSynthesisResult synth;
    std::string captured_stdout;
    bool capture_ok = true;
    std::string capture_error;
};

CapturedTestSynthResult synthesize_tests_jit_capturing_stdout(
    const telos::VerifiedTelosModule& verified,
    std::string_view fn_filter,
    const telos::CodegenOptions& opts);

struct CapturedMutationAuditResult {
    telos::MutationAuditReport report;
    std::string captured_stdout;
    bool capture_ok = true;
    std::string capture_error;
};

CapturedMutationAuditResult audit_mutations_jit_capturing_stdout(
    const telos::VerifiedTelosModule& verified,
    const telos::MutationAuditOptions& mut_opts,
    const telos::CodegenOptions& cg_opts);

struct CapturedContractExplainResult {
    telos::ContractExplanationReport report;
    std::string captured_stdout;
    bool capture_ok = true;
    std::string capture_error;
};

CapturedContractExplainResult explain_module_contracts_jit_capturing_stdout(
    const telos::VerifiedTelosModule& verified,
    const telos::ContractExplainOptions& opts,
    const telos::CodegenOptions& cg_opts);

CapturedContractExplainResult explain_workspace_contracts_jit_capturing_stdout(
    const telos::VerifiedWorkspace& ws,
    std::string_view module_filter,
    const telos::ContractExplainOptions& opts,
    const telos::CodegenOptions& cg_opts);

// ============================================================================
// Shared Workspace Helpers (used by both `telos ws` CLI & `telos_ws_*` MCP)
// ============================================================================

struct WorkspaceBuildRequest {
    telos::TelosVerifyOptions verify_opts;
    std::optional<telos::OptLevel> opt_level;
    std::optional<bool> lto;
    std::string cpu;
    std::string target_triple;
    std::optional<std::string> emit_exe;
    std::optional<std::string> emit_lib;
    std::optional<std::string> emit_shared;
    std::optional<std::string> emit_header;
    std::optional<std::string> depfile;
    std::optional<std::string> entry_module;
    std::optional<std::string> entry_fn;
    telos::LinkOptions link_opts;
    bool run_tests = false;
    bool capture_test_stdout = false;
};

struct WorkspaceBuildResult {
    bool ok = false;
    int exit_code = 0;  // 0 = ok, 2 = verification/test diagnostic, 1 = toolchain/I/O error
    bool lto = false;
    bool lto_cache_hit = false;
    size_t compiled_modules = 0;
    size_t cached_modules = 0;
    std::vector<std::string> compiled_module_names;
    std::vector<std::string> cached_module_names;
    std::vector<std::string> object_paths;
    std::string emitted_exe;
    std::string emitted_lib;
    std::string emitted_shared;
    std::string emitted_header;
    std::string emitted_depfile;
    size_t proof_cache_hits = 0;
    size_t proof_cache_misses = 0;
    telos::TelosVerificationReport report;
    std::optional<telos::TestSuiteRunResult> test_result;
    std::string captured_stdout;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
    std::string error;
};

struct WorkspacePatchDecodeResult {
    bool ok = false;
    telos::WorkspacePatch patch;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
    std::string error;
};

WorkspacePatchDecodeResult decode_workspace_patch_json(const Json& j);
WorkspacePatchDecodeResult decode_workspace_patch_text(std::string_view text);

struct WorkspaceEntryResolution {
    bool ok = false;
    std::string entry_module;
    std::string error;
};

WorkspaceEntryResolution resolve_workspace_entry_module(
    const telos::VerifiedWorkspace& ws,
    std::optional<std::string_view> explicit_module,
    std::string_view entry_fn);

WorkspaceBuildResult build_workspace_with_cache(telos::TelosWorkspace& ws,
                                                const WorkspaceBuildRequest& req);

OrderedJson workspace_status_to_json(
    const telos::WorkspaceStatus& st,
    const std::vector<telos::StoredSymbolRecord>& symbols);
OrderedJson workspace_sync_result_to_json(const telos::WorkspaceSyncResult& sr);
OrderedJson workspace_blast_radius_to_json(const telos::WorkspaceBlastRadius& br);
OrderedJson workspace_verify_outcome_to_json(const telos::WorkspaceVerifyOutcome& vo);
OrderedJson workspace_patch_outcome_to_json(const telos::WorkspacePatchOutcome& po);
OrderedJson workspace_refactor_outcome_to_json(const telos::WorkspaceRefactorOutcome& ro);
OrderedJson workspace_build_result_to_json(const WorkspaceBuildResult& br);
OrderedJson workspace_lock_result_to_json(const telos::WorkspaceLockResult& lr, bool check_mode);

struct WorkspaceSynthInvariantsResult {
    bool ok = false;
    int exit_code = 0;  // 0 = ok, 2 = verification/diagnostic failure, 1 = usage/IO error
    bool written = false;
    std::vector<std::string> modules_updated;
    std::vector<telos::SynthesizedLoopInvariants> synthesized_invariants;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
    std::string error;
};

WorkspaceSynthInvariantsResult run_workspace_synth_invariants(
    telos::TelosWorkspace& ws,
    std::optional<std::string_view> module_filter,
    bool write_back,
    telos::TelosVerifyOptions verify_opts);
OrderedJson workspace_synth_invariants_result_to_json(
    const WorkspaceSynthInvariantsResult& res);

}  // namespace telos::cli
