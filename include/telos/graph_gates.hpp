#pragma once

#include "telos/graph_lower.hpp"
#include "telos/ir.hpp"
#include "telos/module_index.hpp"

#include "dendron/synth.hpp"
#include "insight/graph/graph.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace telos {

struct GraphGateOptions {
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

struct ProvenanceFinding {
    std::string module_name;
    std::string fn_id;
    std::string alloc_kind;
    std::string json_path;
    std::string recommended_type;
    bool escapes_scope = false;
    bool has_shared_ownership = false;
    bool is_read_only = false;
};

struct HotLoopHazardInfo {
    std::string module_name;
    std::string fn_id;
    std::string json_path;
    std::string hazard_kind;  // "alloc" | "io" | "ffi" | "lock" | "thread"
    std::string detail;
};

struct LockHazardInfo {
    std::string module_name;
    std::string fn_id;
    std::string json_path;
    std::string hazard_kind;  // "self_deadlock" | "io" | "ffi" | "thread" | "alloc"
    std::string detail;
};

struct GraphGateVcHints {
    // Keyed by fn_id (or module_name + "::" + fn_id) -> local variable names proven disjoint
    // from mut_ref / var_addr_mut arguments via ContextSensitiveAliasAnalysis + SVFG.
    std::unordered_map<std::string, std::unordered_set<std::string>> vc_non_aliased_locals;

    // Keyed by fn_id (or module_name + "::" + fn_id) -> (ptr_var_name -> set of address-taken
    // local variable names proven disjoint from ptr_var_name via CSAlias points-to + SVFG).
    std::unordered_map<std::string,
                       std::unordered_map<std::string, std::unordered_set<std::string>>>
        vc_ptr_disjoint_vars;

    // Keyed by caller fn_id (or module_name + "::" + fn_id) -> map of callee key -> const FuncDecl*
    // in the same non-trivial SCC (|SCC| >= 2) where all members declare decreases_expr.
    std::unordered_map<std::string, std::unordered_map<std::string, const FuncDecl*>>
        mutual_recursion_peers;
};

struct GraphGateSummary {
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
    std::unordered_map<std::string, std::unordered_map<std::string, int64_t>> lcp_fn_constants;
    std::unordered_map<insight::NodeId, std::unordered_map<std::string, int64_t>>
        lcp_node_constants;
    GraphGateVcHints vc_hints;
};

struct GraphGateOutcome {
    bool ok = true;
    GraphGateSummary summary;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

[[nodiscard]] GraphGateOutcome run_module_graph_gates(
    const TelosModule& mod,
    const ImportedSymbolTable* imports,
    insight::InsightGraph& graph,
    const std::unordered_map<insight::NodeId, std::string>& node_to_jp,
    const std::unordered_map<std::string, insight::NodeId>& fn_entry_nodes,
    const std::vector<BranchRecord>& branches,
    const GraphGateOptions& opts);

[[nodiscard]] GraphGateOutcome run_workspace_graph_gates(
    const std::vector<TelosModule>& ordered_modules,
    const std::unordered_map<std::string, ImportedSymbolTable>& import_tables,
    insight::InsightGraph& graph,
    const std::unordered_map<insight::NodeId, std::string>& node_to_jp,
    const std::unordered_map<std::string, insight::NodeId>& fn_entry_nodes,
    const std::vector<WorkspaceBranchRecord>& branches,
    const GraphGateOptions& opts);

// Materialize ContextSensitiveAlias, SparseValueFlowGraph, and ControlDependence edges onto `graph`
// (idempotent; used by workspace cold-sync hydration so persisted MorpheKVG graphs match verify_workspace).
void materialize_insight_graph_edges(insight::InsightGraph& graph);

}  // namespace telos
