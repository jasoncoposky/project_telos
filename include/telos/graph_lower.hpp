#pragma once

#include "telos/ir.hpp"
#include "telos/module_index.hpp"

#include "insight/graph/graph.hpp"

#include <cstdint>
#include <string>
#include <unordered_map>
#include <vector>

namespace telos {

struct BranchRecord {
    std::string function_id;
    insight::NodeId fn_entry{0};
    insight::NodeId branch_node{0};
    insight::NodeId then_entry{0};
    insight::NodeId else_entry{0};
    std::string condition_expr;
    std::string json_path;
};

struct LoweredGraph {
    insight::InsightGraph graph;
    std::unordered_map<insight::NodeId, std::string> node_id_to_json_path;
    std::unordered_map<std::string, insight::NodeId> symbol_id_to_node_id;
    std::unordered_map<std::string, insight::NodeId> fn_entry_nodes;
    std::vector<BranchRecord> branches;
};

struct WorkspaceSymbolInfo {
    std::string module_name;
    std::string symbol_id;
    std::string kind;  // "fn" | "extern" | "global"
    std::string json_path;

    bool operator==(const WorkspaceSymbolInfo&) const = default;
};

struct WorkspaceBranchRecord {
    std::string module_name;
    BranchRecord branch;
};

struct LoweredWorkspaceGraph {
    insight::InsightGraph graph;
    std::unordered_map<insight::NodeId, std::string> node_id_to_json_path;
    std::unordered_map<insight::NodeId, WorkspaceSymbolInfo> node_id_to_symbol_info;
    std::unordered_map<std::string, insight::NodeId> symbol_id_to_node_id;
    std::unordered_map<std::string, insight::NodeId> fn_entry_nodes;
    std::vector<WorkspaceBranchRecord> branches;
};

[[nodiscard]] LoweredGraph lower_to_insight_graph(
    const TelosModule& mod,
    uint32_t module_index = 0,
    const ImportedSymbolTable* imports = nullptr);

[[nodiscard]] LoweredWorkspaceGraph lower_workspace_to_insight_graph(
    const std::vector<TelosModule>& ordered_modules,
    const std::unordered_map<std::string, ImportedSymbolTable>& import_tables);

[[nodiscard]] std::string format_smt_condition(const Expr& expr);

}  // namespace telos
