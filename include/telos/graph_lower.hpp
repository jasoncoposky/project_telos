#pragma once

#include "telos/ir.hpp"

#include "insight/graph/graph.hpp"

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

[[nodiscard]] LoweredGraph lower_to_insight_graph(const TelosModule& mod);
[[nodiscard]] std::string format_smt_condition(const Expr& expr);

}  // namespace telos
