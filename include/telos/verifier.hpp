#pragma once

#include "telos/graph_gates.hpp"
#include "telos/graph_lower.hpp"
#include "telos/ir.hpp"
#include "telos/module_index.hpp"
#include "telos/vc_prover.hpp"

#include "dendron/synth.hpp"
#include "insight/graph/graph.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace telos {

struct TelosVerifyOptions {
    bool strict_dead_branches = true;
    bool strict_dead_code = true;
    unsigned smt_timeout_ms = 5000;
    bool verify_contracts = true;
    bool strict_overflow_checks = true;
    bool verify_all_functions_overflow = false;
    bool strict_tautological_ensures = true;
    bool require_path_complete_tests = false;
    bool strict_taint = true;
    bool strict_typestate = true;
    bool strict_concurrency = true;
    // NOTE: TelosVerifier::verify (in zero-LLVM telos_verify) does not enforce this flag directly;
    // enforcement runs at the CLI/MCP/LLVM layer via TelosLlvmBackend::audit_mutations_jit.
    bool require_zero_spec_ambiguity = false;
    // Automatic hybrid Houdini + Z3 Spacer CHC loop-invariant synthesis.
    bool auto_synth_invariants = true;
    unsigned synth_timeout_ms = 2000;
    // Milestone B1: project_insight deep-analysis wiring & systems-safety graph gates.
    bool enable_insight_deep_analysis = true;
    bool strict_constant_time = true;
    bool strict_mutual_recursion = true;
    bool strict_lock_hazards = true;
    bool strict_lock_blocking = false;
    bool strict_lock_alloc = false;
    bool strict_hot_loop_hazards = false;
    size_t max_stack_depth = 0;       // 0 = report-only
    size_t max_modref_clusters = 0;   // 0 = report-only
};

struct TelosVerificationReport {
    size_t graph_nodes = 0;
    size_t graph_edges = 0;
    size_t uninit_warnings = 0;
    size_t dead_branches = 0;
    size_t unreferenced_internal_symbols = 0;
    std::vector<std::string> checked_branches;
    std::vector<std::string> dead_symbol_names;
    size_t vc_checks_passed = 0;
    size_t vc_checks_failed = 0;
    size_t loops_proved = 0;
    size_t tests_audited = 0;
    size_t feasible_paths = 0;
    size_t covered_paths = 0;
    bool paths_truncated = false;
    size_t taint_violations = 0;
    size_t typestate_violations = 0;
    size_t concurrency_violations = 0;
    size_t slice_bounds_proved = 0;
    bool overflow_proved = false;
    std::vector<std::string> overflow_proved_fn_ids;
    std::vector<std::string> loops_proved_fn_ids;
    std::vector<SynthesizedLoopInvariants> synthesized_invariants;
    // Milestone B1: project_insight deep-analysis & graph safety gate telemetry.
    size_t lcp_constants_found = 0;
    size_t lcp_branches_pruned = 0;
    size_t alias_edges_materialized = 0;
    size_t memory_ssa_annotations = 0;
    size_t svfg_edges_materialized = 0;
    size_t cdg_edges_materialized = 0;
    size_t constant_time_fns_verified = 0;
    size_t constant_time_violations = 0;
    size_t mutual_recursion_sccs = 0;
    size_t lock_hazards = 0;
    size_t hot_loop_hazards = 0;
    size_t max_call_depth = 0;
    size_t modref_cluster_count = 0;
    std::vector<ProvenanceFinding> provenance_findings;
    std::vector<HotLoopHazardInfo> hot_loop_findings;
    std::vector<LockHazardInfo> lock_hazard_findings;
};

// Type-enforced verification barrier: ONLY TelosVerifier can construct a VerifiedTelosModule!
class VerifiedTelosModule {
public:
    [[nodiscard]] const TelosModule& module() const noexcept { return module_; }
    [[nodiscard]] const insight::InsightGraph& graph() const noexcept { return graph_; }
    [[nodiscard]] const std::unordered_map<insight::NodeId, std::string>& node_id_to_json_path() const noexcept {
        return node_id_to_json_path_;
    }
    [[nodiscard]] const std::unordered_map<std::string, insight::NodeId>& symbol_id_to_node_id() const noexcept {
        return symbol_id_to_node_id_;
    }
    [[nodiscard]] const TelosVerificationReport& report() const noexcept { return report_; }
    [[nodiscard]] const dendron::synth::VerificationCertificate& certificate() const noexcept {
        return certificate_;
    }

private:
    friend class TelosVerifier;
    VerifiedTelosModule(
        TelosModule module,
        insight::InsightGraph graph,
        std::unordered_map<insight::NodeId, std::string> node_id_to_json_path,
        std::unordered_map<std::string, insight::NodeId> symbol_id_to_node_id,
        TelosVerificationReport report,
        dendron::synth::VerificationCertificate certificate)
        : module_(std::move(module)),
          graph_(std::move(graph)),
          node_id_to_json_path_(std::move(node_id_to_json_path)),
          symbol_id_to_node_id_(std::move(symbol_id_to_node_id)),
          report_(std::move(report)),
          certificate_(std::move(certificate)) {}

    TelosModule module_;
    insight::InsightGraph graph_;
    std::unordered_map<insight::NodeId, std::string> node_id_to_json_path_;
    std::unordered_map<std::string, insight::NodeId> symbol_id_to_node_id_;
    TelosVerificationReport report_;
    dendron::synth::VerificationCertificate certificate_;
};

struct TelosVerifyOutcome {
    bool ok = false;
    std::optional<VerifiedTelosModule> verified;
    TelosVerificationReport report;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

struct PatchBlastRadius {
    std::vector<std::string> added_symbols;
    std::vector<std::string> modified_symbols;
    std::vector<std::string> removed_symbols;
    std::vector<std::string> renamed_symbols;
    std::vector<std::string> affected_symbol_ids;
    size_t forward_slice_nodes = 0;
    size_t backward_slice_nodes = 0;
};

struct PatchOutcome {
    bool ok = false;
    std::optional<VerifiedTelosModule> verified;
    PatchBlastRadius blast_radius;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

// Type-enforced whole-workspace verification barrier: ONLY TelosVerifier can construct VerifiedWorkspace!
class VerifiedWorkspace {
public:
    [[nodiscard]] const std::vector<VerifiedTelosModule>& ordered_modules() const noexcept {
        return ordered_modules_;
    }
    [[nodiscard]] const std::unordered_map<std::string, ImportedSymbolTable>& import_tables()
        const noexcept {
        return import_tables_;
    }
    [[nodiscard]] const insight::InsightGraph& graph() const noexcept { return graph_; }
    [[nodiscard]] const std::unordered_map<insight::NodeId, std::string>& node_id_to_json_path()
        const noexcept {
        return node_id_to_json_path_;
    }
    [[nodiscard]] const std::unordered_map<insight::NodeId, WorkspaceSymbolInfo>&
    node_id_to_symbol_info() const noexcept {
        return node_id_to_symbol_info_;
    }
    [[nodiscard]] const std::unordered_map<std::string, insight::NodeId>& symbol_id_to_node_id()
        const noexcept {
        return symbol_id_to_node_id_;
    }
    [[nodiscard]] const TelosVerificationReport& report() const noexcept { return report_; }
    [[nodiscard]] size_t proof_cache_hits() const noexcept { return proof_cache_hits_; }
    [[nodiscard]] size_t proof_cache_misses() const noexcept { return proof_cache_misses_; }

    [[nodiscard]] const VerifiedTelosModule* find_module(
        std::string_view module_name) const noexcept {
        for (const auto& vm : ordered_modules_) {
            if (vm.module().module_name == module_name) {
                return &vm;
            }
        }
        return nullptr;
    }

private:
    friend class TelosVerifier;
    VerifiedWorkspace(
        std::vector<VerifiedTelosModule> ordered_modules,
        std::unordered_map<std::string, ImportedSymbolTable> import_tables,
        insight::InsightGraph graph,
        std::unordered_map<insight::NodeId, std::string> node_id_to_json_path,
        std::unordered_map<insight::NodeId, WorkspaceSymbolInfo> node_id_to_symbol_info,
        std::unordered_map<std::string, insight::NodeId> symbol_id_to_node_id,
        TelosVerificationReport report,
        size_t proof_cache_hits,
        size_t proof_cache_misses)
        : ordered_modules_(std::move(ordered_modules)),
          import_tables_(std::move(import_tables)),
          graph_(std::move(graph)),
          node_id_to_json_path_(std::move(node_id_to_json_path)),
          node_id_to_symbol_info_(std::move(node_id_to_symbol_info)),
          symbol_id_to_node_id_(std::move(symbol_id_to_node_id)),
          report_(std::move(report)),
          proof_cache_hits_(proof_cache_hits),
          proof_cache_misses_(proof_cache_misses) {}

    std::vector<VerifiedTelosModule> ordered_modules_;
    std::unordered_map<std::string, ImportedSymbolTable> import_tables_;
    insight::InsightGraph graph_;
    std::unordered_map<insight::NodeId, std::string> node_id_to_json_path_;
    std::unordered_map<insight::NodeId, WorkspaceSymbolInfo> node_id_to_symbol_info_;
    std::unordered_map<std::string, insight::NodeId> symbol_id_to_node_id_;
    TelosVerificationReport report_;
    size_t proof_cache_hits_ = 0;
    size_t proof_cache_misses_ = 0;
};

struct WorkspaceVerifyOutcome {
    bool ok = false;
    std::optional<VerifiedWorkspace> verified;
    TelosVerificationReport report;
    std::unordered_map<std::string, TelosVerificationReport> module_reports;
    std::vector<std::string> ordered_module_names;
    std::vector<std::string> dirty_modules;
    size_t proof_cache_hits = 0;
    size_t proof_cache_misses = 0;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

class TelosVerifier {
public:
    [[nodiscard]] static TelosVerifyOutcome verify(const TelosModule& mod, TelosVerifyOptions opts = {});
    [[nodiscard]] static TelosVerifyOutcome verify_with_imports(
        const TelosModule& mod,
        const ImportedSymbolTable* imports,
        TelosVerifyOptions opts = {},
        IVcProofCache* proof_cache = nullptr,
        size_t* cache_hits_out = nullptr,
        size_t* cache_misses_out = nullptr);
    [[nodiscard]] static WorkspaceVerifyOutcome verify_workspace(
        const std::vector<TelosModule>& modules,
        TelosVerifyOptions opts = {},
        IVcProofCache* proof_cache = nullptr);
    [[nodiscard]] static PatchOutcome apply_and_verify_patch(
        const TelosModule& base,
        const TelosPatch& patch,
        TelosVerifyOptions opts = {});
};

}  // namespace telos
