#include "telos/graph_lower.hpp"

#include "telos/codec.hpp"

#include "insight/graph/edge.hpp"
#include "insight/graph/node.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <functional>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace telos {

namespace {

using VarNameResolver = std::function<std::string(std::string_view)>;

std::string sanitize_smt_ident(std::string_view name) {
    if (name.empty() || name == "true" || name == "false" || name == "nullptr" || name == "NULL") {
        return "__var_" + std::string(name);
    }
    std::string out;
    out.reserve(name.size() + 2);
    const unsigned char first = static_cast<unsigned char>(name[0]);
    if (!std::isalpha(first) && name[0] != '_') {
        out.push_back('_');
    }
    for (char c : name) {
        const unsigned char uc = static_cast<unsigned char>(c);
        if (std::isalnum(uc) || c == '_') {
            out.push_back(c);
        } else {
            out.push_back('_');
        }
    }
    return out;
}

std::string format_smt_expr_impl(const Expr& expr,
                                 size_t& opaque_counter,
                                 uint32_t depth,
                                 const VarNameResolver& var_resolver) {
    if (depth > kMaxIrDepth) {
        return "__depth_" + std::to_string(opaque_counter++);
    }
    return std::visit(
        [&](const auto& node) -> std::string {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool>) {
                return node.value ? "1" : "0";
            } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                if (node.value < 0) {
                    const uint64_t mag =
                        uint64_t{0} - static_cast<uint64_t>(static_cast<int64_t>(node.value));
                    return "(- " + std::to_string(mag) + ")";
                }
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                if (node.value == std::numeric_limits<int64_t>::min()) {
                    return "((- 9223372036854775807) - 1)";
                }
                if (node.value < 0) {
                    const uint64_t mag = uint64_t{0} - static_cast<uint64_t>(node.value);
                    return "(- " + std::to_string(mag) + ")";
                }
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                return "__str_" + std::to_string(opaque_counter++);
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                return var_resolver ? var_resolver(node.name) : sanitize_smt_ident(node.name);
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (!node.operand) {
                    return "0";
                }
                const std::string sub =
                    format_smt_expr_impl(*node.operand, opaque_counter, depth + 1, var_resolver);
                switch (node.op) {
                    case UnaryOp::Neg:
                        return "(- " + sub + ")";
                    case UnaryOp::Not:
                        return "(! " + sub + ")";
                }
                return "__unary_" + std::to_string(opaque_counter++);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (!node.lhs || !node.rhs) {
                    return "0";
                }
                const std::string lhs =
                    format_smt_expr_impl(*node.lhs, opaque_counter, depth + 1, var_resolver);
                const std::string rhs =
                    format_smt_expr_impl(*node.rhs, opaque_counter, depth + 1, var_resolver);
                std::string_view op_str;
                switch (node.op) {
                    case BinaryOp::Add: op_str = "+"; break;
                    case BinaryOp::Sub: op_str = "-"; break;
                    case BinaryOp::Mul: op_str = "*"; break;
                    case BinaryOp::Div: op_str = "/"; break;
                    case BinaryOp::Eq:  op_str = "=="; break;
                    case BinaryOp::Neq: op_str = "!="; break;
                    case BinaryOp::Lt:  op_str = "<"; break;
                    case BinaryOp::Lte: op_str = "<="; break;
                    case BinaryOp::Gt:  op_str = ">"; break;
                    case BinaryOp::Gte: op_str = ">="; break;
                    case BinaryOp::And: op_str = "&&"; break;
                    case BinaryOp::Or:  op_str = "||"; break;
                }
                if (op_str.empty()) {
                    return "__bin_" + std::to_string(opaque_counter++);
                }
                return "(" + lhs + " " + std::string(op_str) + " " + rhs + ")";
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                return "__call_" + std::to_string(opaque_counter++);
            } else {
                (void)node;
                return "__v3_" + std::to_string(opaque_counter++);
            }
        },
        expr.node);
}

std::string format_smt_condition_scoped(const Expr& expr, const VarNameResolver& var_resolver) {
    size_t opaque_counter = 0;
    return format_smt_expr_impl(expr, opaque_counter, 0, var_resolver);
}

std::string format_effects_attr(uint32_t effects) {
    if (effects == EffectBits::Pure) {
        return "pure";
    }
    const auto names = effects_to_names(effects);
    std::string out;
    for (size_t i = 0; i < names.size(); ++i) {
        if (i > 0) {
            out.push_back(',');
        }
        out += names[i];
    }
    return out;
}

class GraphLowerer {
public:
    explicit GraphLowerer(const TelosModule& mod) : mod_(mod) {}

    LoweredGraph run() {
        pass1_create_symbols();
        pass2_lower_bodies();
        return std::move(out_);
    }

private:
    using ScopeMap = std::unordered_map<std::string, insight::NodeId>;
    using ScopeStack = std::vector<ScopeMap>;

    static std::optional<insight::NodeId> lookup_var(const ScopeStack& scopes, const std::string& name) {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) {
                return found->second;
            }
        }
        return std::nullopt;
    }

    insight::NodeId add_bb(insight::NodeId fn_sym, std::string label, const std::string& json_path) {
        const insight::NodeId bb = out_.graph.add_control(insight::ControlKind::BasicBlock, std::move(label));
        out_.graph.add_edge(fn_sym, bb, insight::EdgeKind::CONTAINS);
        out_.node_id_to_json_path[bb] = json_path;
        return bb;
    }

    void bump_ssa_version(insight::NodeId var_id) {
        uint32_t& next_v = var_next_version_[var_id];
        if (next_v == 0) {
            next_v = 1;
        }
        var_ssa_version_[var_id] = next_v++;
    }

    static bool is_shadowed(const std::vector<std::unordered_set<std::string>>& inner_scopes,
                            const std::string& name) {
        for (const auto& s : inner_scopes) {
            if (s.contains(name)) {
                return true;
            }
        }
        return false;
    }

    static void collect_assigned_outer_vars_impl(
        const std::vector<Stmt>& stmts,
        const ScopeStack& outer_scopes,
        std::vector<std::unordered_set<std::string>>& inner_scopes,
        std::unordered_set<insight::NodeId>& modified_vars,
        uint32_t depth) {
        if (depth > kMaxIrDepth) {
            return;
        }
        for (const auto& stmt : stmts) {
            std::visit(
                [&](const auto& node) {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Stmt::Let>) {
                        inner_scopes.back().insert(node.name);
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        if (!is_shadowed(inner_scopes, node.name)) {
                            if (const auto vid = lookup_var(outer_scopes, node.name); vid.has_value()) {
                                modified_vars.insert(*vid);
                            }
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        inner_scopes.emplace_back();
                        collect_assigned_outer_vars_impl(
                            node.then_body, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        inner_scopes.pop_back();
                        inner_scopes.emplace_back();
                        collect_assigned_outer_vars_impl(
                            node.else_body, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        inner_scopes.pop_back();
                    } else if constexpr (std::is_same_v<T, Stmt::While>) {
                        inner_scopes.emplace_back();
                        collect_assigned_outer_vars_impl(
                            node.body, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        inner_scopes.pop_back();
                    } else {
                        (void)node;
                    }
                },
                stmt.node);
        }
    }

    static void collect_assigned_outer_vars(const std::vector<Stmt>& stmts,
                                            const ScopeStack& outer_scopes,
                                            std::unordered_set<insight::NodeId>& modified_vars,
                                            uint32_t depth) {
        std::vector<std::unordered_set<std::string>> inner_scopes;
        inner_scopes.emplace_back();
        collect_assigned_outer_vars_impl(stmts, outer_scopes, inner_scopes, modified_vars, depth);
    }

    void pass1_create_symbols() {
        for (size_t i = 0; i < mod_.externs.size(); ++i) {
            const auto& ext = mod_.externs[i];
            const std::string ext_path = "$.externs[" + std::to_string(i) + "]";
            const insight::NodeId sym =
                out_.graph.add_symbol(insight::SymbolKind::Function, ext.c_name);
            out_.graph.set_node_property(sym, "telos.symbol_id", ext.id);
            out_.graph.set_node_property(sym, "telos.is_extern", "true");
            out_.graph.set_node_property(sym, "telos.effects", format_effects_attr(ext.effects));
            out_.graph.set_node_property(sym, "simple_name", ext.c_name);
            out_.graph.set_node_property(sym, "ret_type", std::string(type_to_string(ext.ret_type)));

            out_.symbol_id_to_node_id[ext.id] = sym;
            out_.node_id_to_json_path[sym] = ext_path;
        }

        fn_sym_nodes_.resize(mod_.functions.size(), 0);
        fn_entry_by_index_.resize(mod_.functions.size(), 0);
        fn_exit_by_index_.resize(mod_.functions.size(), 0);
        fn_param_scopes_.resize(mod_.functions.size());
        for (size_t i = 0; i < mod_.functions.size(); ++i) {
            const auto& fn = mod_.functions[i];
            const std::string fn_path = "$.functions[" + std::to_string(i) + "]";
            const insight::NodeId sym =
                out_.graph.add_symbol(insight::SymbolKind::Function, fn.name);
            out_.graph.set_node_property(sym, "telos.symbol_id", fn.id);
            out_.graph.set_node_property(sym, "telos.export_c", fn.export_c ? "true" : "false");
            out_.graph.set_node_property(sym, "telos.effects", format_effects_attr(fn.effects));
            out_.graph.set_node_property(sym, "simple_name", fn.name);
            out_.graph.set_node_property(sym, "ret_type", std::string(type_to_string(fn.ret_type)));

            out_.symbol_id_to_node_id[fn.id] = sym;
            out_.node_id_to_json_path[sym] = fn_path;
            fn_sym_nodes_[i] = sym;

            const insight::NodeId fn_entry =
                out_.graph.add_control(insight::ControlKind::FunctionEntry, fn.name + "_entry");
            const insight::NodeId fn_exit =
                out_.graph.add_control(insight::ControlKind::FunctionExit, fn.name + "_exit");

            out_.graph.add_edge(sym, fn_entry, insight::EdgeKind::CONTAINS);
            out_.graph.add_edge(sym, fn_exit, insight::EdgeKind::CONTAINS);
            out_.graph.add_edge(sym, fn_entry, insight::EdgeKind::CONTROLS);

            out_.fn_entry_nodes[fn.id] = fn_entry;
            fn_exit_nodes_[fn.id] = fn_exit;
            fn_entry_by_index_[i] = fn_entry;
            fn_exit_by_index_[i] = fn_exit;
            out_.node_id_to_json_path[fn_entry] = fn_path;
            out_.node_id_to_json_path[fn_exit] = fn_path;

            for (size_t p_idx = 0; p_idx < fn.params.size(); ++p_idx) {
                const auto& p = fn.params[p_idx];
                const insight::NodeId param_node =
                    out_.graph.add_data(insight::DataKind::Parameter, p.name);
                out_.graph.set_node_property(param_node, "var_name", p.name);
                out_.graph.set_node_property(param_node, "is_parameter", "true");
                out_.graph.set_node_property(param_node, "param_index", std::to_string(p_idx));
                out_.graph.set_node_property(param_node, "type", std::string(type_to_string(p.type)));

                out_.graph.add_edge(sym, param_node, insight::EdgeKind::CONTAINS);
                out_.graph.add_edge(fn_entry, param_node, insight::EdgeKind::DEFINES);
                out_.node_id_to_json_path[param_node] =
                    fn_path + ".params[" + std::to_string(p_idx) + "]";
                fn_param_scopes_[i][p.name] = param_node;
                var_ssa_version_[param_node] = 0;
                var_next_version_[param_node] = 1;
            }
        }
    }

    void collect_expr_deps(const Expr& expr,
                           insight::NodeId bb,
                           const ScopeStack& scopes,
                           std::unordered_set<insight::NodeId>& bb_uses_seen,
                           std::vector<insight::NodeId>& used_nodes,
                           uint32_t depth) {
        if (depth > kMaxIrDepth) {
            return;
        }
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool> ||
                              std::is_same_v<T, Expr::LitI32> ||
                              std::is_same_v<T, Expr::LitI64> ||
                              std::is_same_v<T, Expr::LitStrZ>) {
                    // Literals introduce no variable or call dependencies.
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    if (const auto var_id = lookup_var(scopes, node.name); var_id.has_value()) {
                        if (bb_uses_seen.insert(*var_id).second) {
                            out_.graph.add_edge(bb, *var_id, insight::EdgeKind::USES);
                        }
                        used_nodes.push_back(*var_id);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (node.operand) {
                        collect_expr_deps(*node.operand, bb, scopes, bb_uses_seen, used_nodes, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (node.lhs) {
                        collect_expr_deps(*node.lhs, bb, scopes, bb_uses_seen, used_nodes, depth + 1);
                    }
                    if (node.rhs) {
                        collect_expr_deps(*node.rhs, bb, scopes, bb_uses_seen, used_nodes, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    for (const auto& arg : node.args) {
                        collect_expr_deps(arg, bb, scopes, bb_uses_seen, used_nodes, depth + 1);
                    }

                    const insight::NodeId cs_node = out_.graph.add_data(
                        insight::DataKind::CallSite,
                        "call_" + std::to_string(callsite_counter_++) + "_" + node.callee_id);
                    out_.graph.set_node_property(cs_node, "callee_id", node.callee_id);
                    out_.graph.add_edge(bb, cs_node, insight::EdgeKind::CONTAINS);
                    used_nodes.push_back(cs_node);

                    if (auto it = out_.symbol_id_to_node_id.find(node.callee_id);
                        it != out_.symbol_id_to_node_id.end()) {
                        const insight::NodeId callee_sym = it->second;
                        out_.graph.add_edge(bb, callee_sym, insight::EdgeKind::INVOKE_CALL);
                        out_.graph.add_edge(bb, callee_sym, insight::EdgeKind::CALLS);
                        out_.graph.add_edge(cs_node, callee_sym, insight::EdgeKind::CALLS);

                        if (auto exit_it = fn_exit_nodes_.find(node.callee_id);
                            exit_it != fn_exit_nodes_.end()) {
                            insight::Edge ret_edge(exit_it->second, bb, insight::EdgeKind::RET_FLOW);
                            ret_edge.set_context(insight::ContextKind::CallSite, bb);
                            out_.graph.add_edge(ret_edge);
                        }
                    }

                    for (size_t k = 0; k < node.args.size(); ++k) {
                        if (const auto* arg_var = std::get_if<Expr::Var>(&node.args[k].node)) {
                            if (const auto arg_var_id = lookup_var(scopes, arg_var->name);
                                arg_var_id.has_value()) {
                                insight::Edge pb_edge(cs_node, *arg_var_id, insight::EdgeKind::PARAM_BINDING);
                                pb_edge.set_attribute("arg_index", std::to_string(k));
                                out_.graph.add_edge(pb_edge);
                                out_.graph.add_edge(*arg_var_id, cs_node, insight::EdgeKind::DFG);
                            }
                        }
                    }
                }
            },
            expr.node);
    }

    std::optional<insight::NodeId> lower_stmt_list(const std::vector<Stmt>& stmts,
                                                   const std::string& base_path,
                                                   std::optional<insight::NodeId> curr_tail,
                                                   const FuncDecl& fn,
                                                   insight::NodeId fn_sym,
                                                   insight::NodeId fn_entry,
                                                   insight::NodeId fn_exit,
                                                   ScopeStack& scopes,
                                                   uint32_t depth) {
        if (depth > kMaxIrDepth) {
            return curr_tail;
        }
        for (size_t idx = 0; idx < stmts.size(); ++idx) {
            if (!curr_tail.has_value()) {
                break;
            }
            const std::string stmt_path = base_path + "[" + std::to_string(idx) + "]";
            const Stmt& stmt = stmts[idx];

            std::visit(
                [&](const auto& node) {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Stmt::Let>) {
                        std::vector<insight::NodeId> used_nodes;
                        insight::NodeId pred_for_decl = *curr_tail;

                        if (node.init.has_value()) {
                            const insight::NodeId read_bb = add_bb(
                                fn_sym,
                                "let_init_" + std::to_string(block_counter_++),
                                stmt_path);
                            out_.graph.add_edge(*curr_tail, read_bb, insight::EdgeKind::FLOWS_TO);
                            std::unordered_set<insight::NodeId> seen_uses;
                            collect_expr_deps(*node.init, read_bb, scopes, seen_uses, used_nodes, depth + 1);
                            pred_for_decl = read_bb;
                        }

                        const insight::NodeId var_id =
                            out_.graph.add_data(insight::DataKind::Variable, node.name);
                        out_.graph.set_node_property(var_id, "var_name", node.name);
                        out_.graph.set_node_property(var_id, "type", std::string(type_to_string(node.type)));
                        out_.graph.set_node_property(var_id, "has_init", node.init.has_value() ? "true" : "false");
                        out_.graph.add_edge(fn_sym, var_id, insight::EdgeKind::CONTAINS);
                        out_.node_id_to_json_path[var_id] = stmt_path;
                        scopes.back()[node.name] = var_id;
                        var_ssa_version_[var_id] = 0;
                        var_next_version_[var_id] = 1;

                        const insight::NodeId decl_bb = add_bb(
                            fn_sym,
                            "let_decl_" + std::to_string(block_counter_++),
                            stmt_path);
                        out_.graph.add_edge(pred_for_decl, decl_bb, insight::EdgeKind::FLOWS_TO);
                        out_.graph.add_edge(decl_bb, var_id, insight::EdgeKind::DECLARES);
                        if (node.init.has_value()) {
                            out_.graph.add_edge(decl_bb, var_id, insight::EdgeKind::DEFINES);
                            for (insight::NodeId u : used_nodes) {
                                out_.graph.add_edge(u, var_id, insight::EdgeKind::DFG);
                            }
                        }
                        curr_tail = decl_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        const auto target_var_id = lookup_var(scopes, node.name);

                        const insight::NodeId read_bb = add_bb(
                            fn_sym,
                            "assign_rhs_" + std::to_string(block_counter_++),
                            stmt_path);
                        out_.graph.add_edge(*curr_tail, read_bb, insight::EdgeKind::FLOWS_TO);

                        std::unordered_set<insight::NodeId> seen_uses;
                        std::vector<insight::NodeId> used_nodes;
                        collect_expr_deps(node.value, read_bb, scopes, seen_uses, used_nodes, depth + 1);

                        const insight::NodeId assign_bb = add_bb(
                            fn_sym,
                            "assign_" + std::to_string(block_counter_++),
                            stmt_path);
                        out_.graph.add_edge(read_bb, assign_bb, insight::EdgeKind::FLOWS_TO);
                        if (target_var_id.has_value()) {
                            out_.graph.add_edge(assign_bb, *target_var_id, insight::EdgeKind::DEFINES);
                            for (insight::NodeId u : used_nodes) {
                                out_.graph.add_edge(u, *target_var_id, insight::EdgeKind::DFG);
                            }
                            uint32_t& next_v = var_next_version_[*target_var_id];
                            if (next_v == 0) {
                                next_v = 1;
                            }
                            var_ssa_version_[*target_var_id] = next_v++;
                        }
                        curr_tail = assign_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        const insight::NodeId cond_bb = add_bb(
                            fn_sym,
                            "if_cond_" + std::to_string(block_counter_++),
                            stmt_path);
                        out_.graph.add_edge(*curr_tail, cond_bb, insight::EdgeKind::FLOWS_TO);

                        std::unordered_set<insight::NodeId> seen_uses;
                        std::vector<insight::NodeId> used_nodes;
                        collect_expr_deps(node.cond, cond_bb, scopes, seen_uses, used_nodes, depth + 1);

                        const auto smt_var_resolver = [&](std::string_view vname) -> std::string {
                            if (const auto vid = lookup_var(scopes, std::string(vname)); vid.has_value()) {
                                const auto ver_it = var_ssa_version_.find(*vid);
                                const uint32_t ver = (ver_it != var_ssa_version_.end()) ? ver_it->second : 0U;
                                return sanitize_smt_ident(vname) + "__n" + std::to_string(*vid) +
                                       "_v" + std::to_string(ver);
                            }
                            return sanitize_smt_ident(vname);
                        };

                        const std::string cond_str = format_smt_condition_scoped(node.cond, smt_var_resolver);
                        const insight::NodeId branch_node = out_.graph.add_control(
                            insight::ControlKind::Branch,
                            "if_branch_" + std::to_string(block_counter_++));
                        out_.graph.set_node_property(branch_node, "condition_expr", cond_str);
                        out_.graph.add_edge(fn_sym, branch_node, insight::EdgeKind::CONTAINS);
                        out_.node_id_to_json_path[branch_node] = stmt_path;
                        out_.graph.add_edge(cond_bb, branch_node, insight::EdgeKind::FLOWS_TO);

                        const insight::NodeId then_entry = add_bb(
                            fn_sym,
                            "if_then_" + std::to_string(block_counter_++),
                            stmt_path + ".then_body");
                        const insight::NodeId else_entry = add_bb(
                            fn_sym,
                            "if_else_" + std::to_string(block_counter_++),
                            stmt_path + ".else_body");

                        insight::Edge true_edge(branch_node, then_entry, insight::EdgeKind::BRANCH_TRUE);
                        true_edge.set_attribute("condition_expr", cond_str);
                        out_.graph.add_edge(true_edge);

                        insight::Edge false_edge(branch_node, else_entry, insight::EdgeKind::BRANCH_FALSE);
                        false_edge.set_attribute("condition_expr", cond_str);
                        out_.graph.add_edge(false_edge);

                        out_.graph.add_edge(branch_node, then_entry, insight::EdgeKind::CONTROLS);
                        out_.graph.add_edge(branch_node, else_entry, insight::EdgeKind::CONTROLS);

                        out_.branches.push_back(BranchRecord{
                            fn.id,
                            fn_entry,
                            branch_node,
                            then_entry,
                            else_entry,
                            cond_str,
                            stmt_path,
                        });

                        const auto pre_versions = var_ssa_version_;

                        scopes.emplace_back();
                        const auto then_tail = lower_stmt_list(
                            node.then_body,
                            stmt_path + ".then_body",
                            then_entry,
                            fn,
                            fn_sym,
                            fn_entry,
                            fn_exit,
                            scopes,
                            depth + 1);
                        scopes.pop_back();
                        const auto then_versions = var_ssa_version_;

                        var_ssa_version_ = pre_versions;

                        scopes.emplace_back();
                        const auto else_tail = lower_stmt_list(
                            node.else_body,
                            stmt_path + ".else_body",
                            else_entry,
                            fn,
                            fn_sym,
                            fn_entry,
                            fn_exit,
                            scopes,
                            depth + 1);
                        scopes.pop_back();
                        const auto else_versions = var_ssa_version_;

                        if (then_tail.has_value() || else_tail.has_value()) {
                            if (then_tail.has_value() && else_tail.has_value()) {
                                var_ssa_version_ = pre_versions;
                                for (const auto& [vid, pre_v] : pre_versions) {
                                    const auto tit = then_versions.find(vid);
                                    const auto eit = else_versions.find(vid);
                                    const uint32_t tv = (tit != then_versions.end()) ? tit->second : pre_v;
                                    const uint32_t ev = (eit != else_versions.end()) ? eit->second : pre_v;
                                    if (tv != pre_v || ev != pre_v) {
                                        uint32_t& next_v = var_next_version_[vid];
                                        if (next_v == 0) {
                                            next_v = 1;
                                        }
                                        var_ssa_version_[vid] = next_v++;
                                    }
                                }
                            } else if (then_tail.has_value()) {
                                var_ssa_version_ = pre_versions;
                                for (const auto& [vid, pre_v] : pre_versions) {
                                    const auto tit = then_versions.find(vid);
                                    if (tit != then_versions.end()) {
                                        var_ssa_version_[vid] = tit->second;
                                    }
                                }
                            } else {
                                var_ssa_version_ = pre_versions;
                                for (const auto& [vid, pre_v] : pre_versions) {
                                    const auto eit = else_versions.find(vid);
                                    if (eit != else_versions.end()) {
                                        var_ssa_version_[vid] = eit->second;
                                    }
                                }
                            }

                            const insight::NodeId merge_bb = add_bb(
                                fn_sym,
                                "if_merge_" + std::to_string(block_counter_++),
                                stmt_path);
                            if (then_tail.has_value()) {
                                out_.graph.add_edge(*then_tail, merge_bb, insight::EdgeKind::FLOWS_TO);
                            }
                            if (else_tail.has_value()) {
                                out_.graph.add_edge(*else_tail, merge_bb, insight::EdgeKind::FLOWS_TO);
                            }
                            curr_tail = merge_bb;
                        } else {
                            var_ssa_version_ = pre_versions;
                            curr_tail = std::nullopt;
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::While>) {
                        std::unordered_set<insight::NodeId> modified_set;
                        collect_assigned_outer_vars(node.body, scopes, modified_set, depth + 1);
                        std::vector<insight::NodeId> modified_vars(modified_set.begin(), modified_set.end());
                        std::sort(modified_vars.begin(), modified_vars.end());

                        // Loop header is a join point: bump SSA versions for loop-modified outer vars.
                        for (insight::NodeId vid : modified_vars) {
                            bump_ssa_version(vid);
                        }

                        const insight::NodeId cond_bb = add_bb(
                            fn_sym,
                            "while_cond_" + std::to_string(block_counter_++),
                            stmt_path);
                        out_.graph.add_edge(*curr_tail, cond_bb, insight::EdgeKind::FLOWS_TO);

                        std::unordered_set<insight::NodeId> seen_uses;
                        std::vector<insight::NodeId> used_nodes;
                        collect_expr_deps(node.cond, cond_bb, scopes, seen_uses, used_nodes, depth + 1);

                        const auto smt_var_resolver = [&](std::string_view vname) -> std::string {
                            if (const auto vid = lookup_var(scopes, std::string(vname)); vid.has_value()) {
                                const auto ver_it = var_ssa_version_.find(*vid);
                                const uint32_t ver = (ver_it != var_ssa_version_.end()) ? ver_it->second : 0U;
                                return sanitize_smt_ident(vname) + "__n" + std::to_string(*vid) +
                                       "_v" + std::to_string(ver);
                            }
                            return sanitize_smt_ident(vname);
                        };

                        const std::string cond_str = format_smt_condition_scoped(node.cond, smt_var_resolver);
                        const insight::NodeId header_node = out_.graph.add_control(
                            insight::ControlKind::LoopHeader,
                            "while_header_" + std::to_string(block_counter_++));
                        out_.graph.set_node_property(header_node, "condition_expr", cond_str);
                        out_.graph.add_edge(fn_sym, header_node, insight::EdgeKind::CONTAINS);
                        out_.node_id_to_json_path[header_node] = stmt_path;
                        out_.graph.add_edge(cond_bb, header_node, insight::EdgeKind::FLOWS_TO);

                        const insight::NodeId body_entry = add_bb(
                            fn_sym,
                            "while_body_" + std::to_string(block_counter_++),
                            stmt_path + ".body");
                        const insight::NodeId exit_node = out_.graph.add_control(
                            insight::ControlKind::LoopExit,
                            "while_exit_" + std::to_string(block_counter_++));
                        out_.graph.add_edge(fn_sym, exit_node, insight::EdgeKind::CONTAINS);
                        out_.node_id_to_json_path[exit_node] = stmt_path;

                        insight::Edge true_edge(header_node, body_entry, insight::EdgeKind::BRANCH_TRUE);
                        true_edge.set_attribute("condition_expr", cond_str);
                        out_.graph.add_edge(true_edge);

                        insight::Edge false_edge(header_node, exit_node, insight::EdgeKind::BRANCH_FALSE);
                        false_edge.set_attribute("condition_expr", cond_str);
                        out_.graph.add_edge(false_edge);

                        out_.graph.add_edge(header_node, body_entry, insight::EdgeKind::CONTROLS);
                        out_.graph.add_edge(header_node, exit_node, insight::EdgeKind::CONTROLS);

                        out_.branches.push_back(BranchRecord{
                            fn.id,
                            fn_entry,
                            header_node,
                            body_entry,
                            exit_node,
                            cond_str,
                            stmt_path,
                        });

                        const auto header_versions = var_ssa_version_;

                        scopes.emplace_back();
                        const auto body_tail = lower_stmt_list(
                            node.body,
                            stmt_path + ".body",
                            body_entry,
                            fn,
                            fn_sym,
                            fn_entry,
                            fn_exit,
                            scopes,
                            depth + 1);
                        scopes.pop_back();

                        if (body_tail.has_value()) {
                            out_.graph.add_edge(*body_tail, cond_bb, insight::EdgeKind::FLOWS_TO);
                        }

                        // Bump SSA versions for loop-modified outer vars at exit_node so post-loop
                        // conditions do not falsely equate pre-loop and post-loop values.
                        var_ssa_version_ = header_versions;
                        for (insight::NodeId vid : modified_vars) {
                            bump_ssa_version(vid);
                        }
                        curr_tail = exit_node;
                    } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                        const insight::NodeId ret_bb = add_bb(
                            fn_sym,
                            "ret_" + std::to_string(block_counter_++),
                            stmt_path);
                        out_.graph.add_edge(*curr_tail, ret_bb, insight::EdgeKind::FLOWS_TO);

                        if (node.value.has_value()) {
                            std::unordered_set<insight::NodeId> seen_uses;
                            std::vector<insight::NodeId> used_nodes;
                            collect_expr_deps(*node.value, ret_bb, scopes, seen_uses, used_nodes, depth + 1);
                            for (insight::NodeId u : used_nodes) {
                                out_.graph.add_edge(u, fn_exit, insight::EdgeKind::DFG);
                            }
                        }
                        out_.graph.add_edge(ret_bb, fn_exit, insight::EdgeKind::FLOWS_TO);
                        curr_tail = std::nullopt;
                    } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                        const insight::NodeId expr_bb = add_bb(
                            fn_sym,
                            "expr_" + std::to_string(block_counter_++),
                            stmt_path);
                        out_.graph.add_edge(*curr_tail, expr_bb, insight::EdgeKind::FLOWS_TO);

                        std::unordered_set<insight::NodeId> seen_uses;
                        std::vector<insight::NodeId> used_nodes;
                        collect_expr_deps(node.expr, expr_bb, scopes, seen_uses, used_nodes, depth + 1);
                        curr_tail = expr_bb;
                    } else {
                        (void)node;
                    }
                },
                stmt.node);
        }
        return curr_tail;
    }

    void pass2_lower_bodies() {
        for (size_t i = 0; i < mod_.functions.size(); ++i) {
            const auto& fn = mod_.functions[i];
            const std::string fn_path = "$.functions[" + std::to_string(i) + "]";
            const insight::NodeId fn_sym = fn_sym_nodes_[i];
            const insight::NodeId fn_entry = fn_entry_by_index_[i];
            const insight::NodeId fn_exit = fn_exit_by_index_[i];

            ScopeStack scopes;
            scopes.push_back(fn_param_scopes_[i]);

            const auto tail = lower_stmt_list(
                fn.body,
                fn_path + ".body",
                fn_entry,
                fn,
                fn_sym,
                fn_entry,
                fn_exit,
                scopes,
                1);

            if (tail.has_value()) {
                out_.graph.add_edge(*tail, fn_exit, insight::EdgeKind::FLOWS_TO);
            }
        }
    }

    const TelosModule& mod_;
    LoweredGraph out_;
    std::unordered_map<std::string, insight::NodeId> fn_exit_nodes_;
    std::vector<insight::NodeId> fn_sym_nodes_;
    std::vector<insight::NodeId> fn_entry_by_index_;
    std::vector<insight::NodeId> fn_exit_by_index_;
    std::vector<ScopeMap> fn_param_scopes_;
    std::unordered_map<insight::NodeId, uint32_t> var_ssa_version_;
    std::unordered_map<insight::NodeId, uint32_t> var_next_version_;
    uint64_t block_counter_ = 0;
    uint64_t callsite_counter_ = 0;
};

}  // namespace

std::string format_smt_condition(const Expr& expr) {
    size_t opaque_counter = 0;
    return format_smt_expr_impl(expr, opaque_counter, 0, {});
}

LoweredGraph lower_to_insight_graph(const TelosModule& mod) {
    GraphLowerer lowerer(mod);
    return lowerer.run();
}

}  // namespace telos
