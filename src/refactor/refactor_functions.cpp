#include "refactor_internal.hpp"

#include "telos/borrow_check.hpp"

#include <algorithm>
#include <functional>
#include <optional>
#include <set>
#include <string>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace telos {

namespace {

using namespace refactor_detail;

bool contains_return_in_stmts(const std::vector<Stmt>& stmts, uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return true;
    for (const auto& s : stmts) {
        if (std::holds_alternative<Stmt::Return>(s.node)) {
            return true;
        }
        if (const auto* ifs = std::get_if<Stmt::If>(&s.node)) {
            if (contains_return_in_stmts(ifs->then_body, depth + 1) ||
                contains_return_in_stmts(ifs->else_body, depth + 1)) {
                return true;
            }
        } else if (const auto* wh = std::get_if<Stmt::While>(&s.node)) {
            if (contains_return_in_stmts(wh->body, depth + 1)) {
                return true;
            }
        } else if (const auto* m = std::get_if<Stmt::Match>(&s.node)) {
            for (const auto& arm : m->arms) {
                if (contains_return_in_stmts(arm.body, depth + 1)) {
                    return true;
                }
            }
        } else if (const auto* wl = std::get_if<Stmt::WithLock>(&s.node)) {
            if (contains_return_in_stmts(wl->body, depth + 1)) {
                return true;
            }
        }
    }
    return false;
}

size_t count_returns_in_stmts(const std::vector<Stmt>& stmts, uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return 999;
    size_t count = 0;
    for (const auto& s : stmts) {
        if (std::holds_alternative<Stmt::Return>(s.node)) {
            ++count;
        } else if (const auto* ifs = std::get_if<Stmt::If>(&s.node)) {
            count += count_returns_in_stmts(ifs->then_body, depth + 1);
            count += count_returns_in_stmts(ifs->else_body, depth + 1);
        } else if (const auto* wh = std::get_if<Stmt::While>(&s.node)) {
            count += count_returns_in_stmts(wh->body, depth + 1);
        } else if (const auto* m = std::get_if<Stmt::Match>(&s.node)) {
            for (const auto& arm : m->arms) {
                count += count_returns_in_stmts(arm.body, depth + 1);
            }
        } else if (const auto* wl = std::get_if<Stmt::WithLock>(&s.node)) {
            count += count_returns_in_stmts(wl->body, depth + 1);
        }
    }
    return count;
}

// Collect all unshadowed variable names used (read or written) in an expression.
void collect_expr_vars(const Expr& expr,
                       const ShadowStack& inner_shadows,
                       std::unordered_set<std::string>& out_vars,
                       uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    auto record = [&](const std::string& v) {
        if (v.find("::") != std::string::npos) return;
        if (!is_shadowed(inner_shadows, v)) {
            out_vars.insert(v);
        }
    };
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Var>) {
                record(node.name);
            } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                 std::is_same_v<T, Expr::BorrowMut> ||
                                 std::is_same_v<T, Expr::BufAsSlice> ||
                                 std::is_same_v<T, Expr::BufAsMutSlice>) {
                record(node.var_name);
            } else if constexpr (std::is_same_v<T, Expr::Join>) {
                record(node.handle_var);
            } else if constexpr (std::is_same_v<T, Expr::Unary> ||
                                 std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                if (node.operand) collect_expr_vars(*node.operand, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) collect_expr_vars(*node.lhs, inner_shadows, out_vars, depth + 1);
                if (node.rhs) collect_expr_vars(*node.rhs, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Call> ||
                                 std::is_same_v<T, Expr::Spawn>) {
                for (const auto& a : node.args) {
                    collect_expr_vars(a, inner_shadows, out_vars, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) {
                    collect_expr_vars(fv, inner_shadows, out_vars, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) collect_expr_vars(*node.base, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.payload) collect_expr_vars(*node.payload, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew>) {
                if (node.value) collect_expr_vars(*node.value, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) collect_expr_vars(*node.slice, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) collect_expr_vars(*node.slice, inner_shadows, out_vars, depth + 1);
                if (node.index) collect_expr_vars(*node.index, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                if (node.slice) collect_expr_vars(*node.slice, inner_shadows, out_vars, depth + 1);
                if (node.offset) collect_expr_vars(*node.offset, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice) collect_expr_vars(*node.slice, inner_shadows, out_vars, depth + 1);
                if (node.start) collect_expr_vars(*node.start, inner_shadows, out_vars, depth + 1);
                if (node.len) collect_expr_vars(*node.len, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                if (node.len) collect_expr_vars(*node.len, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) collect_expr_vars(*node.buf, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                if (node.init) collect_expr_vars(*node.init, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                if (node.target) collect_expr_vars(*node.target, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                if (node.target) collect_expr_vars(*node.target, inner_shadows, out_vars, depth + 1);
                if (node.delta) collect_expr_vars(*node.delta, inner_shadows, out_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                if (node.target) collect_expr_vars(*node.target, inner_shadows, out_vars, depth + 1);
                if (node.expected) collect_expr_vars(*node.expected, inner_shadows, out_vars, depth + 1);
                if (node.desired) collect_expr_vars(*node.desired, inner_shadows, out_vars, depth + 1);
            }
        },
        expr.node);
}

void collect_used_vars_in_stmts(const std::vector<Stmt>& stmts,
                                size_t start_idx,
                                ShadowStack& inner_shadows,
                                std::unordered_set<std::string>& out_vars,
                                uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    inner_shadows.emplace_back();
    auto record = [&](const std::string& v) {
        if (v.find("::") != std::string::npos) return;
        if (!is_shadowed(inner_shadows, v)) {
            out_vars.insert(v);
        }
    };
    for (size_t i = start_idx; i < stmts.size(); ++i) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (node.init) collect_expr_vars(*node.init, inner_shadows, out_vars, depth + 1);
                    inner_shadows.back().insert(node.name);
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    collect_expr_vars(node.value, inner_shadows, out_vars, depth + 1);
                    record(node.name);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    collect_expr_vars(node.cond, inner_shadows, out_vars, depth + 1);
                    collect_used_vars_in_stmts(node.then_body, 0, inner_shadows, out_vars, depth + 1);
                    collect_used_vars_in_stmts(node.else_body, 0, inner_shadows, out_vars, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    collect_expr_vars(node.cond, inner_shadows, out_vars, depth + 1);
                    for (const auto& inv : node.invariants) {
                        collect_expr_vars(inv, inner_shadows, out_vars, depth + 1);
                    }
                    if (node.decreases) {
                        collect_expr_vars(*node.decreases, inner_shadows, out_vars, depth + 1);
                    }
                    collect_used_vars_in_stmts(node.body, 0, inner_shadows, out_vars, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value) collect_expr_vars(*node.value, inner_shadows, out_vars, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    collect_expr_vars(node.expr, inner_shadows, out_vars, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    collect_expr_vars(node.value, inner_shadows, out_vars, depth + 1);
                    record(node.var_name);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    collect_expr_vars(node.scrutinee, inner_shadows, out_vars, depth + 1);
                    for (const auto& arm : node.arms) {
                        inner_shadows.emplace_back();
                        if (arm.bind_name) inner_shadows.back().insert(*arm.bind_name);
                        collect_used_vars_in_stmts(arm.body, 0, inner_shadows, out_vars, depth + 1);
                        inner_shadows.pop_back();
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    collect_expr_vars(node.index, inner_shadows, out_vars, depth + 1);
                    collect_expr_vars(node.value, inner_shadows, out_vars, depth + 1);
                    record(node.var_name);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    collect_expr_vars(node.offset, inner_shadows, out_vars, depth + 1);
                    collect_expr_vars(node.value, inner_shadows, out_vars, depth + 1);
                    record(node.var_name);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    collect_expr_vars(node.dst, inner_shadows, out_vars, depth + 1);
                    collect_expr_vars(node.dst_ofs, inner_shadows, out_vars, depth + 1);
                    collect_expr_vars(node.src, inner_shadows, out_vars, depth + 1);
                    collect_expr_vars(node.src_ofs, inner_shadows, out_vars, depth + 1);
                    collect_expr_vars(node.len, inner_shadows, out_vars, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    collect_expr_vars(node.target, inner_shadows, out_vars, depth + 1);
                    collect_expr_vars(node.value, inner_shadows, out_vars, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    collect_expr_vars(node.mutex_expr, inner_shadows, out_vars, depth + 1);
                    inner_shadows.emplace_back();
                    inner_shadows.back().insert(node.guard_name);
                    collect_used_vars_in_stmts(node.body, 0, inner_shadows, out_vars, depth + 1);
                    inner_shadows.pop_back();
                }
            },
            stmts[i].node);
    }
    inner_shadows.pop_back();
}

struct SliceAnalysis {
    std::unordered_set<std::string> read_before_write_pre;
    std::unordered_set<std::string> overwritten_top_level;
    std::unordered_set<std::string> mutated_pre;
    std::unordered_set<std::string> unknown_vars;
    std::vector<std::pair<std::string, TelosType>> top_level_lets;
    std::unordered_map<std::string, TelosType> top_level_let_types;
    uint32_t effects = EffectBits::Pure;
};

struct EffectLookup {
    const TelosModule* mod = nullptr;
    const ImportedSymbolTable* imports = nullptr;

    uint32_t callee_effects(std::string_view callee_id) const {
        if (mod != nullptr) {
            for (const auto& f : mod->functions) {
                if (f.id == callee_id) return f.effects;
            }
            for (const auto& e : mod->externs) {
                if (e.id == callee_id) return e.effects;
            }
        }
        if (imports != nullptr) {
            if (const auto* ifn = imports->find_func(callee_id); ifn != nullptr) {
                return ifn->effects;
            }
        }
        return EffectBits::Pure;
    }
};

void analyze_slice_expr(const Expr& expr,
                        const std::unordered_map<std::string, TelosType>& pre_env,
                        const std::unordered_set<std::string>& global_names,
                        const ShadowStack& slice_shadows,
                        const EffectLookup& eff_lookup,
                        SliceAnalysis& out,
                        uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    auto note_read = [&](const std::string& v) {
        if (v.find("::") != std::string::npos) return;
        if (is_shadowed(slice_shadows, v)) return;
        if (pre_env.contains(v)) {
            if (!out.overwritten_top_level.contains(v)) {
                out.read_before_write_pre.insert(v);
            }
            return;
        }
        if (global_names.contains(v)) return;
        out.unknown_vars.insert(v);
    };
    auto note_mut_borrow = [&](const std::string& v) {
        note_read(v);
        if (v.find("::") != std::string::npos || is_shadowed(slice_shadows, v)) return;
        if (auto it = pre_env.find(v); it != pre_env.end()) {
            if (it->second.kind != TypeKind::MutRef && it->second.kind != TypeKind::MutSlice) {
                out.mutated_pre.insert(v);
            }
        }
    };

    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Var>) {
                note_read(node.name);
            } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                 std::is_same_v<T, Expr::BufAsSlice>) {
                note_read(node.var_name);
            } else if constexpr (std::is_same_v<T, Expr::BorrowMut> ||
                                 std::is_same_v<T, Expr::BufAsMutSlice>) {
                note_mut_borrow(node.var_name);
            } else if constexpr (std::is_same_v<T, Expr::Join>) {
                out.effects |= EffectBits::Thread;
                note_read(node.handle_var);
            } else if constexpr (std::is_same_v<T, Expr::Unary> ||
                                 std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                if (node.operand) {
                    analyze_slice_expr(*node.operand, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) {
                    analyze_slice_expr(*node.lhs, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                }
                if (node.rhs) {
                    analyze_slice_expr(*node.rhs, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                out.effects |= eff_lookup.callee_effects(node.callee_id);
                for (const auto& a : node.args) {
                    analyze_slice_expr(a, pre_env, global_names, slice_shadows, eff_lookup, out,
                                       depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                out.effects |= EffectBits::Thread | eff_lookup.callee_effects(node.callee_id);
                for (const auto& a : node.args) {
                    analyze_slice_expr(a, pre_env, global_names, slice_shadows, eff_lookup, out,
                                       depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) {
                    analyze_slice_expr(fv, pre_env, global_names, slice_shadows, eff_lookup, out,
                                       depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) {
                    analyze_slice_expr(*node.base, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.payload) {
                    analyze_slice_expr(*node.payload, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                if (node.value) {
                    analyze_slice_expr(*node.value, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                out.effects |= EffectBits::Alloc;
                if (node.value) {
                    analyze_slice_expr(*node.value, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                out.effects |= EffectBits::Alloc;
                if (node.len) {
                    analyze_slice_expr(*node.len, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) {
                    analyze_slice_expr(*node.slice, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) {
                    analyze_slice_expr(*node.slice, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
                if (node.index) {
                    analyze_slice_expr(*node.index, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                if (node.slice) {
                    analyze_slice_expr(*node.slice, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
                if (node.offset) {
                    analyze_slice_expr(*node.offset, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice) {
                    analyze_slice_expr(*node.slice, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
                if (node.start) {
                    analyze_slice_expr(*node.start, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
                if (node.len) {
                    analyze_slice_expr(*node.len, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) {
                    analyze_slice_expr(*node.buf, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                if (node.init) {
                    analyze_slice_expr(*node.init, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                out.effects |= EffectBits::Lock;
                if (node.target) {
                    analyze_slice_expr(*node.target, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                out.effects |= EffectBits::Lock;
                if (node.target) {
                    analyze_slice_expr(*node.target, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
                if (node.delta) {
                    analyze_slice_expr(*node.delta, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                out.effects |= EffectBits::Lock;
                if (node.target) {
                    analyze_slice_expr(*node.target, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
                if (node.expected) {
                    analyze_slice_expr(*node.expected, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
                if (node.desired) {
                    analyze_slice_expr(*node.desired, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                }
            }
        },
        expr.node);
}

void analyze_slice_stmts(const std::vector<Stmt>& stmts,
                         size_t start_idx,
                         size_t end_idx,
                         bool is_top_level,
                         const std::unordered_map<std::string, TelosType>& pre_env,
                         const std::unordered_set<std::string>& global_names,
                         ShadowStack& slice_shadows,
                         std::vector<std::unordered_map<std::string, TelosType>>& local_types,
                         std::unordered_set<std::string>& guard_names,
                         const EffectLookup& eff_lookup,
                         SliceAnalysis& out,
                         uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    slice_shadows.emplace_back();
    local_types.emplace_back();

    auto lookup_type = [&](const std::string& v) -> const TelosType* {
        for (auto it = local_types.rbegin(); it != local_types.rend(); ++it) {
            if (auto fit = it->find(v); fit != it->end()) return &fit->second;
        }
        if (auto pit = pre_env.find(v); pit != pre_env.end()) return &pit->second;
        return nullptr;
    };

    for (size_t i = start_idx; i < end_idx; ++i) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (node.init) {
                        analyze_slice_expr(*node.init, pre_env, global_names, slice_shadows,
                                           eff_lookup, out, depth + 1);
                    }
                    slice_shadows.back().insert(node.name);
                    local_types.back()[node.name] = node.type;
                    if (is_top_level) {
                        out.top_level_lets.emplace_back(node.name, node.type);
                        out.top_level_let_types[node.name] = node.type;
                    }
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    analyze_slice_expr(node.value, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    if (node.name.find("::") == std::string::npos &&
                        !is_shadowed(slice_shadows, node.name)) {
                        if (pre_env.contains(node.name)) {
                            out.mutated_pre.insert(node.name);
                            if (is_top_level) {
                                out.overwritten_top_level.insert(node.name);
                            }
                        } else if (!global_names.contains(node.name)) {
                            out.unknown_vars.insert(node.name);
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    analyze_slice_expr(node.cond, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    analyze_slice_stmts(node.then_body, 0, node.then_body.size(), false, pre_env,
                                        global_names, slice_shadows, local_types, guard_names,
                                        eff_lookup, out, depth + 1);
                    analyze_slice_stmts(node.else_body, 0, node.else_body.size(), false, pre_env,
                                        global_names, slice_shadows, local_types, guard_names,
                                        eff_lookup, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    analyze_slice_expr(node.cond, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    for (const auto& inv : node.invariants) {
                        analyze_slice_expr(inv, pre_env, global_names, slice_shadows, eff_lookup,
                                           out, depth + 1);
                    }
                    if (node.decreases) {
                        analyze_slice_expr(*node.decreases, pre_env, global_names, slice_shadows,
                                           eff_lookup, out, depth + 1);
                    }
                    analyze_slice_stmts(node.body, 0, node.body.size(), false, pre_env,
                                        global_names, slice_shadows, local_types, guard_names,
                                        eff_lookup, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value) {
                        analyze_slice_expr(*node.value, pre_env, global_names, slice_shadows,
                                           eff_lookup, out, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    analyze_slice_expr(node.expr, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                    analyze_slice_expr(node.value, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    if (const TelosType* vt = lookup_type(node.var_name); vt != nullptr) {
                        if (vt->kind == TypeKind::MutRef && !guard_names.contains(node.var_name)) {
                            out.effects |= EffectBits::WriteMem;
                        }
                    }
                    if (node.var_name.find("::") == std::string::npos &&
                        !is_shadowed(slice_shadows, node.var_name)) {
                        if (auto pit = pre_env.find(node.var_name); pit != pre_env.end()) {
                            if (!out.overwritten_top_level.contains(node.var_name)) {
                                out.read_before_write_pre.insert(node.var_name);
                            }
                            if (pit->second.kind != TypeKind::MutRef) {
                                out.mutated_pre.insert(node.var_name);
                            }
                        } else if (!global_names.contains(node.var_name)) {
                            out.unknown_vars.insert(node.var_name);
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                    analyze_slice_expr(node.value, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    if (const TelosType* vt = lookup_type(node.var_name); vt != nullptr) {
                        if (vt->kind == TypeKind::MutRef && !guard_names.contains(node.var_name)) {
                            out.effects |= EffectBits::WriteMem;
                        }
                    }
                    if (node.var_name.find("::") == std::string::npos &&
                        !is_shadowed(slice_shadows, node.var_name)) {
                        if (auto pit = pre_env.find(node.var_name); pit != pre_env.end()) {
                            if (!out.overwritten_top_level.contains(node.var_name)) {
                                out.read_before_write_pre.insert(node.var_name);
                            }
                            if (pit->second.kind != TypeKind::MutRef) {
                                out.mutated_pre.insert(node.var_name);
                            }
                        } else if (!global_names.contains(node.var_name)) {
                            out.unknown_vars.insert(node.var_name);
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    analyze_slice_expr(node.scrutinee, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                    for (const auto& arm : node.arms) {
                        slice_shadows.emplace_back();
                        local_types.emplace_back();
                        if (arm.bind_name) slice_shadows.back().insert(*arm.bind_name);
                        analyze_slice_stmts(arm.body, 0, arm.body.size(), false, pre_env,
                                            global_names, slice_shadows, local_types, guard_names,
                                            eff_lookup, out, depth + 1);
                        local_types.pop_back();
                        slice_shadows.pop_back();
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    analyze_slice_expr(node.index, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    analyze_slice_expr(node.value, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    if (const TelosType* vt = lookup_type(node.var_name); vt != nullptr) {
                        if ((vt->kind == TypeKind::MutSlice || vt->kind == TypeKind::MutRef) &&
                            !guard_names.contains(node.var_name)) {
                            out.effects |= EffectBits::WriteMem;
                        }
                    }
                    if (node.var_name.find("::") == std::string::npos &&
                        !is_shadowed(slice_shadows, node.var_name)) {
                        if (auto pit = pre_env.find(node.var_name); pit != pre_env.end()) {
                            if (!out.overwritten_top_level.contains(node.var_name)) {
                                out.read_before_write_pre.insert(node.var_name);
                            }
                            if (pit->second.kind != TypeKind::MutSlice &&
                                pit->second.kind != TypeKind::MutRef) {
                                out.mutated_pre.insert(node.var_name);
                            }
                        } else if (!global_names.contains(node.var_name)) {
                            out.unknown_vars.insert(node.var_name);
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    analyze_slice_expr(node.offset, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    analyze_slice_expr(node.value, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    if (const TelosType* vt = lookup_type(node.var_name); vt != nullptr) {
                        if ((vt->kind == TypeKind::MutSlice || vt->kind == TypeKind::MutRef) &&
                            !guard_names.contains(node.var_name)) {
                            out.effects |= EffectBits::WriteMem;
                        }
                    }
                    if (node.var_name.find("::") == std::string::npos &&
                        !is_shadowed(slice_shadows, node.var_name)) {
                        if (auto pit = pre_env.find(node.var_name); pit != pre_env.end()) {
                            if (!out.overwritten_top_level.contains(node.var_name)) {
                                out.read_before_write_pre.insert(node.var_name);
                            }
                            if (pit->second.kind != TypeKind::MutSlice &&
                                pit->second.kind != TypeKind::MutRef) {
                                out.mutated_pre.insert(node.var_name);
                            }
                        } else if (!global_names.contains(node.var_name)) {
                            out.unknown_vars.insert(node.var_name);
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    out.effects |= EffectBits::ReadMem | EffectBits::WriteMem;
                    analyze_slice_expr(node.dst, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    analyze_slice_expr(node.dst_ofs, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    analyze_slice_expr(node.src, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    analyze_slice_expr(node.src_ofs, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                    analyze_slice_expr(node.len, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    out.effects |= EffectBits::Lock;
                    analyze_slice_expr(node.target, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                    analyze_slice_expr(node.value, pre_env, global_names, slice_shadows, eff_lookup,
                                       out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    out.effects |= EffectBits::Lock;
                    analyze_slice_expr(node.mutex_expr, pre_env, global_names, slice_shadows,
                                       eff_lookup, out, depth + 1);
                    slice_shadows.emplace_back();
                    local_types.emplace_back();
                    slice_shadows.back().insert(node.guard_name);
                    const bool had_guard = guard_names.contains(node.guard_name);
                    guard_names.insert(node.guard_name);
                    analyze_slice_stmts(node.body, 0, node.body.size(), false, pre_env,
                                        global_names, slice_shadows, local_types, guard_names,
                                        eff_lookup, out, depth + 1);
                    if (!had_guard) guard_names.erase(node.guard_name);
                    local_types.pop_back();
                    slice_shadows.pop_back();
                }
            },
            stmts[i].node);
    }

    local_types.pop_back();
    slice_shadows.pop_back();
}

// ============================================================================
// inline_function helpers
// ============================================================================

void collect_callees_in_expr(const Expr& expr,
                             std::unordered_set<std::string>& out,
                             uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Call> || std::is_same_v<T, Expr::Spawn>) {
                out.insert(node.callee_id);
                for (const auto& a : node.args) collect_callees_in_expr(a, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Unary> ||
                                 std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                if (node.operand) collect_callees_in_expr(*node.operand, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) collect_callees_in_expr(*node.lhs, out, depth + 1);
                if (node.rhs) collect_callees_in_expr(*node.rhs, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) collect_callees_in_expr(fv, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) collect_callees_in_expr(*node.base, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.payload) collect_callees_in_expr(*node.payload, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew>) {
                if (node.value) collect_callees_in_expr(*node.value, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out, depth + 1);
                if (node.index) collect_callees_in_expr(*node.index, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out, depth + 1);
                if (node.offset) collect_callees_in_expr(*node.offset, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out, depth + 1);
                if (node.start) collect_callees_in_expr(*node.start, out, depth + 1);
                if (node.len) collect_callees_in_expr(*node.len, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                if (node.len) collect_callees_in_expr(*node.len, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) collect_callees_in_expr(*node.buf, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                if (node.init) collect_callees_in_expr(*node.init, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                if (node.target) collect_callees_in_expr(*node.target, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                if (node.target) collect_callees_in_expr(*node.target, out, depth + 1);
                if (node.delta) collect_callees_in_expr(*node.delta, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                if (node.target) collect_callees_in_expr(*node.target, out, depth + 1);
                if (node.expected) collect_callees_in_expr(*node.expected, out, depth + 1);
                if (node.desired) collect_callees_in_expr(*node.desired, out, depth + 1);
            }
        },
        expr.node);
}

void collect_callees_in_stmts(const std::vector<Stmt>& stmts,
                              std::unordered_set<std::string>& out,
                              uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    for (const auto& s : stmts) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (node.init) collect_callees_in_expr(*node.init, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                     std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    collect_callees_in_expr(node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    collect_callees_in_expr(node.cond, out, depth + 1);
                    collect_callees_in_stmts(node.then_body, out, depth + 1);
                    collect_callees_in_stmts(node.else_body, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    collect_callees_in_expr(node.cond, out, depth + 1);
                    for (const auto& inv : node.invariants) collect_callees_in_expr(inv, out, depth + 1);
                    if (node.decreases) collect_callees_in_expr(*node.decreases, out, depth + 1);
                    collect_callees_in_stmts(node.body, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value) collect_callees_in_expr(*node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    collect_callees_in_expr(node.expr, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    collect_callees_in_expr(node.scrutinee, out, depth + 1);
                    for (const auto& arm : node.arms) collect_callees_in_stmts(arm.body, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    collect_callees_in_expr(node.index, out, depth + 1);
                    collect_callees_in_expr(node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    collect_callees_in_expr(node.offset, out, depth + 1);
                    collect_callees_in_expr(node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    collect_callees_in_expr(node.dst, out, depth + 1);
                    collect_callees_in_expr(node.dst_ofs, out, depth + 1);
                    collect_callees_in_expr(node.src, out, depth + 1);
                    collect_callees_in_expr(node.src_ofs, out, depth + 1);
                    collect_callees_in_expr(node.len, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    collect_callees_in_expr(node.target, out, depth + 1);
                    collect_callees_in_expr(node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    collect_callees_in_expr(node.mutex_expr, out, depth + 1);
                    collect_callees_in_stmts(node.body, out, depth + 1);
                }
            },
            s.node);
    }
}

bool is_fn_recursive(const TelosModule& mod, const std::string& target_fn_id) {
    std::unordered_map<std::string, std::unordered_set<std::string>> adj;
    for (const auto& f : mod.functions) {
        collect_callees_in_stmts(f.body, adj[f.id]);
    }
    std::unordered_set<std::string> visited;
    std::vector<std::string> stack;
    for (const auto& c : adj[target_fn_id]) {
        if (c == target_fn_id) return true;
        if (adj.contains(c) && visited.insert(c).second) {
            stack.push_back(c);
        }
    }
    while (!stack.empty()) {
        const std::string cur = stack.back();
        stack.pop_back();
        for (const auto& nxt : adj[cur]) {
            if (nxt == target_fn_id) return true;
            if (adj.contains(nxt) && visited.insert(nxt).second) {
                stack.push_back(nxt);
            }
        }
    }
    return false;
}

using RenameMapStack = std::vector<std::unordered_map<std::string, std::string>>;

std::optional<std::string> lookup_alpha(const RenameMapStack& stack, std::string_view name) {
    if (name.find("::") != std::string_view::npos) return std::nullopt;
    for (auto it = stack.rbegin(); it != stack.rend(); ++it) {
        if (auto fit = it->find(std::string(name)); fit != it->end()) {
            return fit->second;
        }
    }
    return std::nullopt;
}

void alpha_rename_expr(Expr& expr, const RenameMapStack& stack, uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    auto remap = [&](std::string& v) {
        if (auto r = lookup_alpha(stack, v); r.has_value()) {
            v = std::move(*r);
        }
    };
    std::visit(
        [&](auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Var>) {
                remap(node.name);
            } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                 std::is_same_v<T, Expr::BorrowMut> ||
                                 std::is_same_v<T, Expr::BufAsSlice> ||
                                 std::is_same_v<T, Expr::BufAsMutSlice>) {
                remap(node.var_name);
            } else if constexpr (std::is_same_v<T, Expr::Join>) {
                remap(node.handle_var);
            } else if constexpr (std::is_same_v<T, Expr::Unary> ||
                                 std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                if (node.operand) alpha_rename_expr(*node.operand, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) alpha_rename_expr(*node.lhs, stack, depth + 1);
                if (node.rhs) alpha_rename_expr(*node.rhs, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Call> ||
                                 std::is_same_v<T, Expr::Spawn>) {
                for (auto& a : node.args) alpha_rename_expr(a, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (auto& fv : node.field_values) alpha_rename_expr(fv, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) alpha_rename_expr(*node.base, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.payload) alpha_rename_expr(*node.payload, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew>) {
                if (node.value) alpha_rename_expr(*node.value, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) alpha_rename_expr(*node.slice, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) alpha_rename_expr(*node.slice, stack, depth + 1);
                if (node.index) alpha_rename_expr(*node.index, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                if (node.slice) alpha_rename_expr(*node.slice, stack, depth + 1);
                if (node.offset) alpha_rename_expr(*node.offset, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice) alpha_rename_expr(*node.slice, stack, depth + 1);
                if (node.start) alpha_rename_expr(*node.start, stack, depth + 1);
                if (node.len) alpha_rename_expr(*node.len, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                if (node.len) alpha_rename_expr(*node.len, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) alpha_rename_expr(*node.buf, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                if (node.init) alpha_rename_expr(*node.init, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                if (node.target) alpha_rename_expr(*node.target, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                if (node.target) alpha_rename_expr(*node.target, stack, depth + 1);
                if (node.delta) alpha_rename_expr(*node.delta, stack, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                if (node.target) alpha_rename_expr(*node.target, stack, depth + 1);
                if (node.expected) alpha_rename_expr(*node.expected, stack, depth + 1);
                if (node.desired) alpha_rename_expr(*node.desired, stack, depth + 1);
            }
        },
        expr.node);
}

void alpha_rename_stmts(std::vector<Stmt>& stmts,
                        const std::string& prefix,
                        RenameMapStack& stack,
                        uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    stack.emplace_back();
    auto remap = [&](std::string& v) {
        if (auto r = lookup_alpha(stack, v); r.has_value()) {
            v = std::move(*r);
        }
    };
    for (auto& s : stmts) {
        std::visit(
            [&](auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (node.init) alpha_rename_expr(*node.init, stack, depth + 1);
                    const std::string fresh = prefix + node.name;
                    stack.back()[node.name] = fresh;
                    node.name = fresh;
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    alpha_rename_expr(node.value, stack, depth + 1);
                    remap(node.name);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    alpha_rename_expr(node.cond, stack, depth + 1);
                    alpha_rename_stmts(node.then_body, prefix, stack, depth + 1);
                    alpha_rename_stmts(node.else_body, prefix, stack, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    alpha_rename_expr(node.cond, stack, depth + 1);
                    for (auto& inv : node.invariants) alpha_rename_expr(inv, stack, depth + 1);
                    if (node.decreases) alpha_rename_expr(*node.decreases, stack, depth + 1);
                    alpha_rename_stmts(node.body, prefix, stack, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value) alpha_rename_expr(*node.value, stack, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    alpha_rename_expr(node.expr, stack, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    alpha_rename_expr(node.value, stack, depth + 1);
                    remap(node.var_name);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    alpha_rename_expr(node.scrutinee, stack, depth + 1);
                    for (auto& arm : node.arms) {
                        stack.emplace_back();
                        if (arm.bind_name) {
                            const std::string fresh = prefix + *arm.bind_name;
                            stack.back()[*arm.bind_name] = fresh;
                            arm.bind_name = fresh;
                        }
                        alpha_rename_stmts(arm.body, prefix, stack, depth + 1);
                        stack.pop_back();
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    alpha_rename_expr(node.index, stack, depth + 1);
                    alpha_rename_expr(node.value, stack, depth + 1);
                    remap(node.var_name);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    alpha_rename_expr(node.offset, stack, depth + 1);
                    alpha_rename_expr(node.value, stack, depth + 1);
                    remap(node.var_name);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    alpha_rename_expr(node.dst, stack, depth + 1);
                    alpha_rename_expr(node.dst_ofs, stack, depth + 1);
                    alpha_rename_expr(node.src, stack, depth + 1);
                    alpha_rename_expr(node.src_ofs, stack, depth + 1);
                    alpha_rename_expr(node.len, stack, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    alpha_rename_expr(node.target, stack, depth + 1);
                    alpha_rename_expr(node.value, stack, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    alpha_rename_expr(node.mutex_expr, stack, depth + 1);
                    stack.emplace_back();
                    const std::string fresh = prefix + node.guard_name;
                    stack.back()[node.guard_name] = fresh;
                    node.guard_name = fresh;
                    alpha_rename_stmts(node.body, prefix, stack, depth + 1);
                    stack.pop_back();
                }
            },
            s.node);
    }
    stack.pop_back();
}

void collect_all_local_names_in_stmts(const std::vector<Stmt>& stmts,
                                      std::unordered_set<std::string>& out,
                                      uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    for (const auto& s : stmts) {
        if (const auto* l = std::get_if<Stmt::Let>(&s.node)) {
            out.insert(l->name);
        } else if (const auto* ifs = std::get_if<Stmt::If>(&s.node)) {
            collect_all_local_names_in_stmts(ifs->then_body, out, depth + 1);
            collect_all_local_names_in_stmts(ifs->else_body, out, depth + 1);
        } else if (const auto* wh = std::get_if<Stmt::While>(&s.node)) {
            collect_all_local_names_in_stmts(wh->body, out, depth + 1);
        } else if (const auto* m = std::get_if<Stmt::Match>(&s.node)) {
            for (const auto& arm : m->arms) {
                if (arm.bind_name) out.insert(*arm.bind_name);
                collect_all_local_names_in_stmts(arm.body, out, depth + 1);
            }
        } else if (const auto* wl = std::get_if<Stmt::WithLock>(&s.node)) {
            out.insert(wl->guard_name);
            collect_all_local_names_in_stmts(wl->body, out, depth + 1);
        }
    }
}

// ============================================================================
// Type classification & definite-initialization helpers
// ============================================================================

bool type_contains_borrow_or_slice_impl(const TelosType& t,
                                        const TelosModule& mod,
                                        const ImportedSymbolTable* imports,
                                        std::unordered_set<std::string>& visited,
                                        uint32_t depth) {
    if (depth > kMaxTypeDepth) return false;
    if (t.kind == TypeKind::Ref || t.kind == TypeKind::MutRef ||
        t.kind == TypeKind::Slice || t.kind == TypeKind::MutSlice) {
        return true;
    }
    if (t.elem && type_contains_borrow_or_slice_impl(*t.elem, mod, imports, visited, depth + 1)) {
        return true;
    }
    if (t.err_type &&
        type_contains_borrow_or_slice_impl(*t.err_type, mod, imports, visited, depth + 1)) {
        return true;
    }
    if (t.kind == TypeKind::Struct) {
        const std::string key = "S:" + t.name;
        if (!visited.insert(key).second) return false;
        const StructDecl* sd = nullptr;
        if (t.name.find("::") == std::string::npos) {
            for (const auto& s : mod.structs) {
                if (s.name == t.name) {
                    sd = &s;
                    break;
                }
            }
        } else if (imports != nullptr) {
            sd = imports->resolve_canonical_struct(t.name, mod.module_name);
        }
        if (sd != nullptr) {
            for (const auto& f : sd->fields) {
                if (type_contains_borrow_or_slice_impl(f.type, mod, imports, visited, depth + 1)) {
                    return true;
                }
            }
        }
    } else if (t.kind == TypeKind::Enum) {
        const std::string key = "E:" + t.name;
        if (!visited.insert(key).second) return false;
        const EnumDecl* ed = nullptr;
        if (t.name.find("::") == std::string::npos) {
            for (const auto& e : mod.enums) {
                if (e.name == t.name) {
                    ed = &e;
                    break;
                }
            }
        } else if (imports != nullptr) {
            ed = imports->resolve_canonical_enum(t.name, mod.module_name);
        }
        if (ed != nullptr) {
            for (const auto& v : ed->variants) {
                if (v.payload &&
                    type_contains_borrow_or_slice_impl(*v.payload, mod, imports, visited, depth + 1)) {
                    return true;
                }
            }
        }
    }
    return false;
}

bool type_contains_borrow_or_slice(const TelosType& t,
                                   const TelosModule& mod,
                                   const ImportedSymbolTable* imports) {
    std::unordered_set<std::string> visited;
    return type_contains_borrow_or_slice_impl(t, mod, imports, visited, 0);
}

bool type_contains_thread_handle_impl(const TelosType& t,
                                      const TelosModule& mod,
                                      const ImportedSymbolTable* imports,
                                      std::unordered_set<std::string>& visited,
                                      uint32_t depth) {
    if (depth > kMaxTypeDepth) return false;
    if (t.kind == TypeKind::ThreadHandle) return true;
    if (t.elem && type_contains_thread_handle_impl(*t.elem, mod, imports, visited, depth + 1)) {
        return true;
    }
    if (t.err_type &&
        type_contains_thread_handle_impl(*t.err_type, mod, imports, visited, depth + 1)) {
        return true;
    }
    if (t.kind == TypeKind::Struct) {
        const std::string key = "S:" + t.name;
        if (!visited.insert(key).second) return false;
        const StructDecl* sd = nullptr;
        if (t.name.find("::") == std::string::npos) {
            for (const auto& s : mod.structs) {
                if (s.name == t.name) {
                    sd = &s;
                    break;
                }
            }
        } else if (imports != nullptr) {
            sd = imports->resolve_canonical_struct(t.name, mod.module_name);
        }
        if (sd != nullptr) {
            for (const auto& f : sd->fields) {
                if (type_contains_thread_handle_impl(f.type, mod, imports, visited, depth + 1)) {
                    return true;
                }
            }
        }
    } else if (t.kind == TypeKind::Enum) {
        const std::string key = "E:" + t.name;
        if (!visited.insert(key).second) return false;
        const EnumDecl* ed = nullptr;
        if (t.name.find("::") == std::string::npos) {
            for (const auto& e : mod.enums) {
                if (e.name == t.name) {
                    ed = &e;
                    break;
                }
            }
        } else if (imports != nullptr) {
            ed = imports->resolve_canonical_enum(t.name, mod.module_name);
        }
        if (ed != nullptr) {
            for (const auto& v : ed->variants) {
                if (v.payload &&
                    type_contains_thread_handle_impl(*v.payload, mod, imports, visited, depth + 1)) {
                    return true;
                }
            }
        }
    }
    return false;
}

bool type_contains_thread_handle(const TelosType& t,
                                 const TelosModule& mod,
                                 const ImportedSymbolTable* imports) {
    std::unordered_set<std::string> visited;
    return type_contains_thread_handle_impl(t, mod, imports, visited, 0);
}

// Compute definite initialization of outer variables across stmts[start_idx .. end_idx).
void compute_def_init_stmts(const std::vector<Stmt>& stmts,
                            size_t start_idx,
                            size_t end_idx,
                            std::unordered_set<std::string>& def_init,
                            uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    std::unordered_set<std::string> inner_declared;
    for (size_t i = start_idx; i < end_idx; ++i) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (depth == 0) {
                        if (node.init.has_value()) {
                            def_init.insert(node.name);
                        } else {
                            def_init.erase(node.name);
                        }
                    } else {
                        inner_declared.insert(node.name);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    if (!inner_declared.contains(node.name)) {
                        def_init.insert(node.name);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    if (!node.else_body.empty()) {
                        auto then_init = def_init;
                        auto else_init = def_init;
                        compute_def_init_stmts(node.then_body, 0, node.then_body.size(), then_init,
                                               depth + 1);
                        compute_def_init_stmts(node.else_body, 0, node.else_body.size(), else_init,
                                               depth + 1);
                        for (const auto& v : then_init) {
                            if (else_init.contains(v) && !inner_declared.contains(v)) {
                                def_init.insert(v);
                            }
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    if (!node.arms.empty()) {
                        std::vector<std::unordered_set<std::string>> arm_inits;
                        arm_inits.reserve(node.arms.size());
                        for (const auto& arm : node.arms) {
                            auto ai = def_init;
                            compute_def_init_stmts(arm.body, 0, arm.body.size(), ai, depth + 1);
                            arm_inits.push_back(std::move(ai));
                        }
                        for (const auto& v : arm_inits[0]) {
                            if (inner_declared.contains(v)) continue;
                            bool all_have = true;
                            for (size_t k = 1; k < arm_inits.size(); ++k) {
                                if (!arm_inits[k].contains(v)) {
                                    all_have = false;
                                    break;
                                }
                            }
                            if (all_have) def_init.insert(v);
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    auto li = def_init;
                    compute_def_init_stmts(node.body, 0, node.body.size(), li, depth + 1);
                    for (const auto& v : li) {
                        if (v != node.guard_name && !inner_declared.contains(v)) {
                            def_init.insert(v);
                        }
                    }
                }
            },
            stmts[i].node);
    }
}

bool expr_is_pure_and_trap_free(const Expr& expr, uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return false;
    return std::visit(
        [&](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool> ||
                          std::is_same_v<T, Expr::LitI32> ||
                          std::is_same_v<T, Expr::LitI64> ||
                          std::is_same_v<T, Expr::LitU32> ||
                          std::is_same_v<T, Expr::LitU64> ||
                          std::is_same_v<T, Expr::LitF32> ||
                          std::is_same_v<T, Expr::LitF64> ||
                          std::is_same_v<T, Expr::LitStrZ> ||
                          std::is_same_v<T, Expr::Var> ||
                          std::is_same_v<T, Expr::Borrow> ||
                          std::is_same_v<T, Expr::BorrowMut> ||
                          std::is_same_v<T, Expr::BufAsSlice> ||
                          std::is_same_v<T, Expr::BufAsMutSlice>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                return node.operand && expr_is_pure_and_trap_free(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                return node.operand && expr_is_pure_and_trap_free(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.op == BinaryOp::Div || node.op == BinaryOp::Rem ||
                    node.op == BinaryOp::Shl || node.op == BinaryOp::Shr) {
                    return false;
                }
                return node.lhs && node.rhs &&
                       expr_is_pure_and_trap_free(*node.lhs, depth + 1) &&
                       expr_is_pure_and_trap_free(*node.rhs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) {
                    if (!expr_is_pure_and_trap_free(fv, depth + 1)) return false;
                }
                return true;
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base && expr_is_pure_and_trap_free(*node.base, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                return !node.payload || expr_is_pure_and_trap_free(*node.payload, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                return node.value && expr_is_pure_and_trap_free(*node.value, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return node.slice && expr_is_pure_and_trap_free(*node.slice, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf && expr_is_pure_and_trap_free(*node.buf, depth + 1);
            } else {
                // Call, Spawn, Join, Deref, SliceIndex, BoxNew, BufAlloc, MutexNew, Atomic*
                return false;
            }
        },
        expr.node);
}

size_t count_calls_in_expr(const Expr& expr,
                           std::string_view target_callee_id,
                           uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return 0;
    return std::visit(
        [&](const auto& node) -> size_t {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Call>) {
                size_t n = (node.callee_id == target_callee_id) ? 1 : 0;
                for (const auto& a : node.args) n += count_calls_in_expr(a, target_callee_id, depth + 1);
                return n;
            } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                size_t n = 0;
                for (const auto& a : node.args) n += count_calls_in_expr(a, target_callee_id, depth + 1);
                return n;
            } else if constexpr (std::is_same_v<T, Expr::Unary> ||
                                 std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                return node.operand ? count_calls_in_expr(*node.operand, target_callee_id, depth + 1) : 0;
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                size_t n = 0;
                if (node.lhs) n += count_calls_in_expr(*node.lhs, target_callee_id, depth + 1);
                if (node.rhs) n += count_calls_in_expr(*node.rhs, target_callee_id, depth + 1);
                return n;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                size_t n = 0;
                for (const auto& fv : node.field_values) {
                    n += count_calls_in_expr(fv, target_callee_id, depth + 1);
                }
                return n;
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base ? count_calls_in_expr(*node.base, target_callee_id, depth + 1) : 0;
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                return node.payload ? count_calls_in_expr(*node.payload, target_callee_id, depth + 1) : 0;
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew>) {
                return node.value ? count_calls_in_expr(*node.value, target_callee_id, depth + 1) : 0;
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return node.slice ? count_calls_in_expr(*node.slice, target_callee_id, depth + 1) : 0;
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                size_t n = 0;
                if (node.slice) n += count_calls_in_expr(*node.slice, target_callee_id, depth + 1);
                if (node.index) n += count_calls_in_expr(*node.index, target_callee_id, depth + 1);
                return n;
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                size_t n = 0;
                if (node.slice) n += count_calls_in_expr(*node.slice, target_callee_id, depth + 1);
                if (node.offset) n += count_calls_in_expr(*node.offset, target_callee_id, depth + 1);
                return n;
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                size_t n = 0;
                if (node.slice) n += count_calls_in_expr(*node.slice, target_callee_id, depth + 1);
                if (node.start) n += count_calls_in_expr(*node.start, target_callee_id, depth + 1);
                if (node.len) n += count_calls_in_expr(*node.len, target_callee_id, depth + 1);
                return n;
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                return node.len ? count_calls_in_expr(*node.len, target_callee_id, depth + 1) : 0;
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf ? count_calls_in_expr(*node.buf, target_callee_id, depth + 1) : 0;
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                return node.init ? count_calls_in_expr(*node.init, target_callee_id, depth + 1) : 0;
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                return node.target ? count_calls_in_expr(*node.target, target_callee_id, depth + 1) : 0;
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                size_t n = 0;
                if (node.target) n += count_calls_in_expr(*node.target, target_callee_id, depth + 1);
                if (node.delta) n += count_calls_in_expr(*node.delta, target_callee_id, depth + 1);
                return n;
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                size_t n = 0;
                if (node.target) n += count_calls_in_expr(*node.target, target_callee_id, depth + 1);
                if (node.expected) n += count_calls_in_expr(*node.expected, target_callee_id, depth + 1);
                if (node.desired) n += count_calls_in_expr(*node.desired, target_callee_id, depth + 1);
                return n;
            } else {
                return 0;
            }
        },
        expr.node);
}

struct InlineExpansion {
    std::string prefix;
    std::vector<Stmt> prelude;
    std::optional<Expr> ret_expr;
};

bool build_inline_expansion(const FuncDecl& callee,
                            const std::unordered_set<std::string>& callee_binding_names,
                            const Expr::Call& call,
                            size_t& inl_seq,
                            std::unordered_set<std::string>& caller_names,
                            InlineExpansion& out,
                            std::string& err) {
    if (call.args.size() != callee.params.size()) {
        err = "Call to '" + callee.id + "' arity mismatch (" + std::to_string(call.args.size()) +
              " vs " + std::to_string(callee.params.size()) + ")";
        return false;
    }
    for (const auto& arg : call.args) {
        if (std::holds_alternative<Expr::Borrow>(arg.node) ||
            std::holds_alternative<Expr::BorrowMut>(arg.node) ||
            std::holds_alternative<Expr::BufAsSlice>(arg.node) ||
            std::holds_alternative<Expr::BufAsMutSlice>(arg.node) ||
            std::holds_alternative<Expr::SubSlice>(arg.node)) {
            err = "Cannot inline call passing second-class borrow/slice argument into let binding";
            return false;
        }
    }

    // Pick a collision-free prefix __inl_<seq>_ checking ALL callee params AND body locals!
    std::string prefix;
    for (;;) {
        prefix = "__inl_" + std::to_string(inl_seq++) + "_";
        bool collides = caller_names.contains(prefix + "ret");
        if (!collides) {
            for (const auto& bname : callee_binding_names) {
                if (caller_names.contains(prefix + bname)) {
                    collides = true;
                    break;
                }
            }
        }
        if (!collides) {
            break;
        }
    }

    // Reserve every generated name in caller_names so sequential inlining never collides!
    for (const auto& bname : callee_binding_names) {
        caller_names.insert(prefix + bname);
    }

    out.prefix = prefix;
    RenameMapStack stack(1);
    for (size_t i = 0; i < callee.params.size(); ++i) {
        const std::string fresh = prefix + callee.params[i].name;
        stack[0][callee.params[i].name] = fresh;
        out.prelude.push_back(Stmt::Let{fresh, callee.params[i].type, call.args[i].clone()});
    }

    std::vector<Stmt> body_copy;
    body_copy.reserve(callee.body.size());
    for (const auto& s : callee.body) {
        body_copy.push_back(s.clone());
    }
    alpha_rename_stmts(body_copy, prefix, stack);

    if (!body_copy.empty() && std::holds_alternative<Stmt::Return>(body_copy.back().node)) {
        auto& ret_s = std::get<Stmt::Return>(body_copy.back().node);
        out.ret_expr = std::move(ret_s.value);
        body_copy.pop_back();
    }

    for (auto& s : body_copy) {
        out.prelude.push_back(std::move(s));
    }
    return true;
}

struct InlinerContext {
    const FuncDecl& callee;
    const std::unordered_set<std::string>& callee_binding_names;
    const std::unordered_set<std::string>& callee_used_globals;
    std::optional<size_t> target_site_idx;
    size_t seen_sites = 0;
    size_t inlined_count = 0;
    size_t inl_seq = 0;
    std::unordered_set<std::string> caller_names;
    ShadowStack caller_shadows;
    std::string error;
    std::string error_code = "RefactorPreconditionFailed";

    bool should_inline_current() {
        const size_t idx = seen_sites++;
        if (!target_site_idx.has_value() || *target_site_idx == idx) {
            return true;
        }
        return false;
    }

    bool check_no_global_capture() {
        for (const auto& gname : callee_used_globals) {
            if (is_shadowed(caller_shadows, gname)) {
                error_code = "SymbolCollision";
                error = "Inlining '" + callee.id + "' would capture module global '" + gname +
                        "' via caller local binding '" + gname + "'";
                return false;
            }
        }
        return true;
    }

    // Hoist nested calls inside an expression into `hoisted_before`.
    // `blocked_by_earlier_effect` is true if an earlier sibling operand is non-trivial/impure
    // (hoisting a call before it would reverse left-to-right evaluation order!).
    void inline_nested_in_expr(Expr& expr,
                               std::vector<Stmt>& hoisted_before,
                               bool in_short_circuit_rhs = false,
                               bool blocked_by_earlier_effect = false,
                               uint32_t depth = 0) {
        if (!error.empty() || depth > kMaxIrDepth) return;

        if (auto* call = std::get_if<Expr::Call>(&expr.node)) {
            bool arg_non_trivial = blocked_by_earlier_effect;
            for (auto& a : call->args) {
                const bool was_non_trivial = !expr_is_pure_and_trap_free(a);
                inline_nested_in_expr(a, hoisted_before, in_short_circuit_rhs, arg_non_trivial,
                                      depth + 1);
                if (!error.empty()) return;
                if (was_non_trivial || !expr_is_pure_and_trap_free(a)) {
                    arg_non_trivial = true;
                }
            }
            if (call->callee_id == callee.id) {
                if (in_short_circuit_rhs) {
                    if (should_inline_current()) {
                        error = "Cannot inline call inside short-circuit &&/|| right-hand operand";
                    }
                    return;
                }
                if (should_inline_current()) {
                    if (blocked_by_earlier_effect) {
                        error = "Cannot hoist nested call to '" + callee.id +
                                "' past earlier non-trivial/side-effecting sibling operand";
                        return;
                    }
                    if (!check_no_global_capture()) return;
                    if (callee.ret_type.kind == TypeKind::Void) {
                        error = "Cannot inline void callee inside value expression";
                        return;
                    }
                    InlineExpansion exp;
                    if (!build_inline_expansion(callee, callee_binding_names, *call, inl_seq,
                                                caller_names, exp, error)) {
                        return;
                    }
                    if (!exp.ret_expr.has_value()) {
                        error = "Cannot inline void callee inside value expression";
                        return;
                    }
                    for (auto& ps : exp.prelude) hoisted_before.push_back(std::move(ps));
                    const std::string ret_var = exp.prefix + "ret";
                    caller_names.insert(ret_var);
                    hoisted_before.push_back(Stmt::Let{ret_var, callee.ret_type, std::move(exp.ret_expr)});
                    expr = Expr::make_var(ret_var);
                    ++inlined_count;
                }
            }
            return;
        }

        std::visit(
            [&](auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::Unary> ||
                              std::is_same_v<T, Expr::Deref> ||
                              std::is_same_v<T, Expr::Cast> ||
                              std::is_same_v<T, Expr::BitCast>) {
                    if (node.operand) {
                        inline_nested_in_expr(*node.operand, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    const bool sc = (node.op == BinaryOp::And || node.op == BinaryOp::Or);
                    bool lhs_non_trivial = blocked_by_earlier_effect;
                    if (node.lhs) {
                        const bool was_nt = !expr_is_pure_and_trap_free(*node.lhs);
                        inline_nested_in_expr(*node.lhs, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                        if (was_nt || !expr_is_pure_and_trap_free(*node.lhs)) {
                            lhs_non_trivial = true;
                        }
                    }
                    if (node.rhs) {
                        inline_nested_in_expr(*node.rhs, hoisted_before,
                                              in_short_circuit_rhs || sc, lhs_non_trivial,
                                              depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                    bool arg_nt = blocked_by_earlier_effect;
                    for (auto& a : node.args) {
                        const bool was_nt = !expr_is_pure_and_trap_free(a);
                        inline_nested_in_expr(a, hoisted_before, in_short_circuit_rhs, arg_nt,
                                              depth + 1);
                        if (was_nt || !expr_is_pure_and_trap_free(a)) arg_nt = true;
                    }
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    bool fv_nt = blocked_by_earlier_effect;
                    for (auto& fv : node.field_values) {
                        const bool was_nt = !expr_is_pure_and_trap_free(fv);
                        inline_nested_in_expr(fv, hoisted_before, in_short_circuit_rhs, fv_nt,
                                              depth + 1);
                        if (was_nt || !expr_is_pure_and_trap_free(fv)) fv_nt = true;
                    }
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (node.base) {
                        inline_nested_in_expr(*node.base, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    if (node.payload) {
                        inline_nested_in_expr(*node.payload, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr> ||
                                     std::is_same_v<T, Expr::BoxNew>) {
                    if (node.value) {
                        inline_nested_in_expr(*node.value, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (node.slice) {
                        inline_nested_in_expr(*node.slice, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    bool sl_nt = blocked_by_earlier_effect;
                    if (node.slice) {
                        const bool was_nt = !expr_is_pure_and_trap_free(*node.slice);
                        inline_nested_in_expr(*node.slice, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                        if (was_nt || !expr_is_pure_and_trap_free(*node.slice)) sl_nt = true;
                    }
                    if (node.index) {
                        inline_nested_in_expr(*node.index, hoisted_before, in_short_circuit_rhs,
                                              sl_nt, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                    bool sl_nt = blocked_by_earlier_effect;
                    if (node.slice) {
                        const bool was_nt = !expr_is_pure_and_trap_free(*node.slice);
                        inline_nested_in_expr(*node.slice, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                        if (was_nt || !expr_is_pure_and_trap_free(*node.slice)) sl_nt = true;
                    }
                    if (node.offset) {
                        inline_nested_in_expr(*node.offset, hoisted_before, in_short_circuit_rhs,
                                              sl_nt, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    bool sub_nt = blocked_by_earlier_effect;
                    if (node.slice) {
                        const bool was_nt = !expr_is_pure_and_trap_free(*node.slice);
                        inline_nested_in_expr(*node.slice, hoisted_before, in_short_circuit_rhs,
                                              sub_nt, depth + 1);
                        if (was_nt || !expr_is_pure_and_trap_free(*node.slice)) sub_nt = true;
                    }
                    if (node.start) {
                        const bool was_nt = !expr_is_pure_and_trap_free(*node.start);
                        inline_nested_in_expr(*node.start, hoisted_before, in_short_circuit_rhs,
                                              sub_nt, depth + 1);
                        if (was_nt || !expr_is_pure_and_trap_free(*node.start)) sub_nt = true;
                    }
                    if (node.len) {
                        inline_nested_in_expr(*node.len, hoisted_before, in_short_circuit_rhs,
                                              sub_nt, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    if (node.len) {
                        inline_nested_in_expr(*node.len, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (node.buf) {
                        inline_nested_in_expr(*node.buf, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                     std::is_same_v<T, Expr::AtomicNew>) {
                    if (node.init) {
                        inline_nested_in_expr(*node.init, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    if (node.target) {
                        inline_nested_in_expr(*node.target, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    bool tgt_nt = blocked_by_earlier_effect;
                    if (node.target) {
                        const bool was_nt = !expr_is_pure_and_trap_free(*node.target);
                        inline_nested_in_expr(*node.target, hoisted_before, in_short_circuit_rhs,
                                              blocked_by_earlier_effect, depth + 1);
                        if (was_nt || !expr_is_pure_and_trap_free(*node.target)) tgt_nt = true;
                    }
                    if (node.delta) {
                        inline_nested_in_expr(*node.delta, hoisted_before, in_short_circuit_rhs,
                                              tgt_nt, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    bool nt = blocked_by_earlier_effect;
                    if (node.target) {
                        const bool was_nt = !expr_is_pure_and_trap_free(*node.target);
                        inline_nested_in_expr(*node.target, hoisted_before, in_short_circuit_rhs,
                                              nt, depth + 1);
                        if (was_nt || !expr_is_pure_and_trap_free(*node.target)) nt = true;
                    }
                    if (node.expected) {
                        const bool was_nt = !expr_is_pure_and_trap_free(*node.expected);
                        inline_nested_in_expr(*node.expected, hoisted_before, in_short_circuit_rhs,
                                              nt, depth + 1);
                        if (was_nt || !expr_is_pure_and_trap_free(*node.expected)) nt = true;
                    }
                    if (node.desired) {
                        inline_nested_in_expr(*node.desired, hoisted_before, in_short_circuit_rhs,
                                              nt, depth + 1);
                    }
                }
            },
            expr.node);
    }

    void inline_direct_call_args(Expr::Call& call, std::vector<Stmt>& out, uint32_t depth) {
        bool arg_nt = false;
        for (auto& a : call.args) {
            const bool was_nt = !expr_is_pure_and_trap_free(a);
            inline_nested_in_expr(a, out, false, arg_nt, depth + 1);
            if (!error.empty()) return;
            if (was_nt || !expr_is_pure_and_trap_free(a)) arg_nt = true;
        }
    }

    void inline_in_stmts(std::vector<Stmt>& stmts, uint32_t depth = 0) {
        if (!error.empty() || depth > kMaxIrDepth) return;
        caller_shadows.emplace_back();
        std::vector<Stmt> out;
        out.reserve(stmts.size());

        for (auto& s : stmts) {
            if (!error.empty()) break;

            // Direct Stmt::ExprStmt(Call)
            if (auto* es = std::get_if<Stmt::ExprStmt>(&s.node)) {
                if (auto* call = std::get_if<Expr::Call>(&es->expr.node);
                    call != nullptr && call->callee_id == callee.id) {
                    inline_direct_call_args(*call, out, depth);
                    if (!error.empty()) break;
                    if (should_inline_current()) {
                        if (!check_no_global_capture()) break;
                        InlineExpansion exp;
                        if (!build_inline_expansion(callee, callee_binding_names, *call, inl_seq,
                                                    caller_names, exp, error)) {
                            break;
                        }
                        for (auto& ps : exp.prelude) out.push_back(std::move(ps));
                        if (exp.ret_expr.has_value()) {
                            out.push_back(Stmt::ExprStmt{std::move(*exp.ret_expr)});
                        }
                        ++inlined_count;
                        continue;
                    }
                } else {
                    inline_nested_in_expr(es->expr, out, false, false, depth + 1);
                }
                out.push_back(std::move(s));
                continue;
            }

            // Direct Stmt::Let(name, type, Call)
            if (auto* ls = std::get_if<Stmt::Let>(&s.node)) {
                const std::string let_name = ls->name;
                if (ls->init.has_value()) {
                    if (auto* call = std::get_if<Expr::Call>(&ls->init->node);
                        call != nullptr && call->callee_id == callee.id) {
                        inline_direct_call_args(*call, out, depth);
                        if (!error.empty()) break;
                        if (should_inline_current()) {
                            if (!check_no_global_capture()) break;
                            InlineExpansion exp;
                            if (!build_inline_expansion(callee, callee_binding_names, *call,
                                                        inl_seq, caller_names, exp, error)) {
                                break;
                            }
                            if (!exp.ret_expr.has_value()) {
                                error = "Cannot bind result of void callee '" + callee.id + "'";
                                break;
                            }
                            for (auto& ps : exp.prelude) out.push_back(std::move(ps));
                            ls->init = std::move(exp.ret_expr);
                            out.push_back(std::move(s));
                            caller_shadows.back().insert(let_name);
                            ++inlined_count;
                            continue;
                        }
                    } else {
                        inline_nested_in_expr(*ls->init, out, false, false, depth + 1);
                    }
                }
                out.push_back(std::move(s));
                caller_shadows.back().insert(let_name);
                continue;
            }

            // Direct Stmt::Assign(name, Call)
            if (auto* as = std::get_if<Stmt::Assign>(&s.node)) {
                if (auto* call = std::get_if<Expr::Call>(&as->value.node);
                    call != nullptr && call->callee_id == callee.id) {
                    inline_direct_call_args(*call, out, depth);
                    if (!error.empty()) break;
                    if (should_inline_current()) {
                        if (!check_no_global_capture()) break;
                        InlineExpansion exp;
                        if (!build_inline_expansion(callee, callee_binding_names, *call, inl_seq,
                                                    caller_names, exp, error)) {
                            break;
                        }
                        if (!exp.ret_expr.has_value()) {
                            error = "Cannot assign result of void callee '" + callee.id + "'";
                            break;
                        }
                        for (auto& ps : exp.prelude) out.push_back(std::move(ps));
                        as->value = std::move(*exp.ret_expr);
                        out.push_back(std::move(s));
                        ++inlined_count;
                        continue;
                    }
                } else {
                    inline_nested_in_expr(as->value, out, false, false, depth + 1);
                }
                out.push_back(std::move(s));
                continue;
            }

            // Direct Stmt::Return(Call)
            if (auto* rs = std::get_if<Stmt::Return>(&s.node)) {
                if (rs->value.has_value()) {
                    if (auto* call = std::get_if<Expr::Call>(&rs->value->node);
                        call != nullptr && call->callee_id == callee.id) {
                        inline_direct_call_args(*call, out, depth);
                        if (!error.empty()) break;
                        if (should_inline_current()) {
                            if (!check_no_global_capture()) break;
                            InlineExpansion exp;
                            if (!build_inline_expansion(callee, callee_binding_names, *call,
                                                        inl_seq, caller_names, exp, error)) {
                                break;
                            }
                            for (auto& ps : exp.prelude) out.push_back(std::move(ps));
                            rs->value = std::move(exp.ret_expr);
                            out.push_back(std::move(s));
                            ++inlined_count;
                            continue;
                        }
                    } else {
                        inline_nested_in_expr(*rs->value, out, false, false, depth + 1);
                    }
                }
                out.push_back(std::move(s));
                continue;
            }

            // Remaining statement kinds: recurse into sub-expressions and nested blocks
            if (auto* ifs = std::get_if<Stmt::If>(&s.node)) {
                inline_nested_in_expr(ifs->cond, out, false, false, depth + 1);
                inline_in_stmts(ifs->then_body, depth + 1);
                inline_in_stmts(ifs->else_body, depth + 1);
            } else if (auto* wh = std::get_if<Stmt::While>(&s.node)) {
                // Count EVERY occurrence of callee in while cond / invariants / decreases so
                // call_site_index stays exact!
                size_t cond_occ = count_calls_in_expr(wh->cond, callee.id);
                for (const auto& inv : wh->invariants) {
                    cond_occ += count_calls_in_expr(inv, callee.id);
                }
                if (wh->decreases.has_value()) {
                    cond_occ += count_calls_in_expr(*wh->decreases, callee.id);
                }
                for (size_t k = 0; k < cond_occ; ++k) {
                    if (should_inline_current()) {
                        error = "Cannot inline call inside while loop condition or loop clause";
                        break;
                    }
                }
                if (!error.empty()) break;
                inline_in_stmts(wh->body, depth + 1);
            } else if (auto* fs = std::get_if<Stmt::FieldSet>(&s.node)) {
                inline_nested_in_expr(fs->value, out, false, false, depth + 1);
            } else if (auto* da = std::get_if<Stmt::DerefAssign>(&s.node)) {
                inline_nested_in_expr(da->value, out, false, false, depth + 1);
            } else if (auto* m = std::get_if<Stmt::Match>(&s.node)) {
                inline_nested_in_expr(m->scrutinee, out, false, false, depth + 1);
                for (auto& arm : m->arms) {
                    caller_shadows.emplace_back();
                    if (arm.bind_name) caller_shadows.back().insert(*arm.bind_name);
                    inline_in_stmts(arm.body, depth + 1);
                    caller_shadows.pop_back();
                }
            } else if (auto* ss = std::get_if<Stmt::SliceSet>(&s.node)) {
                const bool idx_nt = !expr_is_pure_and_trap_free(ss->index);
                inline_nested_in_expr(ss->index, out, false, false, depth + 1);
                inline_nested_in_expr(ss->value, out, false,
                                      idx_nt || !expr_is_pure_and_trap_free(ss->index), depth + 1);
            } else if (auto* sl = std::get_if<Stmt::SliceStoreLe>(&s.node)) {
                const bool ofs_nt = !expr_is_pure_and_trap_free(sl->offset);
                inline_nested_in_expr(sl->offset, out, false, false, depth + 1);
                inline_nested_in_expr(sl->value, out, false,
                                      ofs_nt || !expr_is_pure_and_trap_free(sl->offset), depth + 1);
            } else if (auto* sc = std::get_if<Stmt::SliceCopy>(&s.node)) {
                bool nt = false;
                auto step = [&](Expr& e) {
                    const bool was_nt = !expr_is_pure_and_trap_free(e);
                    inline_nested_in_expr(e, out, false, nt, depth + 1);
                    if (was_nt || !expr_is_pure_and_trap_free(e)) nt = true;
                };
                step(sc->dst);
                step(sc->dst_ofs);
                step(sc->src);
                step(sc->src_ofs);
                step(sc->len);
            } else if (auto* ast = std::get_if<Stmt::AtomicStore>(&s.node)) {
                const bool tgt_nt = !expr_is_pure_and_trap_free(ast->target);
                inline_nested_in_expr(ast->target, out, false, false, depth + 1);
                inline_nested_in_expr(ast->value, out, false,
                                      tgt_nt || !expr_is_pure_and_trap_free(ast->target),
                                      depth + 1);
            } else if (auto* wl = std::get_if<Stmt::WithLock>(&s.node)) {
                inline_nested_in_expr(wl->mutex_expr, out, false, false, depth + 1);
                caller_shadows.emplace_back();
                caller_shadows.back().insert(wl->guard_name);
                inline_in_stmts(wl->body, depth + 1);
                caller_shadows.pop_back();
            }
            out.push_back(std::move(s));
        }

        caller_shadows.pop_back();
        stmts = std::move(out);
    }
};

}  // namespace

// ============================================================================
// TelosRefactorEngine::extract_function
// ============================================================================

RefactorResult TelosRefactorEngine::extract_function(const std::vector<TelosModule>& mods,
                                                     const ExtractFunctionRequest& req) {
    using namespace refactor_detail;
    RefactorResult res;

    const TelosModule* mod = find_module(mods, req.module_name);
    if (mod == nullptr) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.module_name",
            "Unknown module '" + req.module_name + "'",
            "existing workspace module",
            req.module_name));
        return res;
    }

    const FuncDecl* fn = nullptr;
    for (const auto& f : mod->functions) {
        if (f.id == req.fn_id || f.name == req.fn_id) {
            fn = &f;
            break;
        }
    }
    if (fn == nullptr) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.fn_id",
            "Function '" + req.fn_id + "' not found in module '" + req.module_name + "'",
            "existing function id",
            req.fn_id));
        return res;
    }

    if (req.stmt_start >= req.stmt_end || req.stmt_end > fn->body.size()) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.stmt_start",
            "Invalid statement range [" + std::to_string(req.stmt_start) + ", " +
                std::to_string(req.stmt_end) + ") for function '" + fn->id + "' of length " +
                std::to_string(fn->body.size()),
            "0 <= stmt_start < stmt_end <= body.size()",
            "[" + std::to_string(req.stmt_start) + ", " + std::to_string(req.stmt_end) + ")"));
        return res;
    }

    if (!is_valid_identifier(req.new_fn_name)) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.new_fn_name",
            "Invalid extracted function name '" + req.new_fn_name + "'",
            "valid identifier [A-Za-z_][A-Za-z0-9_]*",
            req.new_fn_name));
        return res;
    }
    const std::string new_id = req.new_fn_id.empty() ? ("fn:" + req.new_fn_name) : req.new_fn_id;
    if (!is_valid_symbol_id(new_id)) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.new_fn_id",
            "Invalid extracted function id '" + new_id + "'",
            "non-empty symbol id without '::' or whitespace",
            new_id));
        return res;
    }

    // Check collisions in module
    for (const auto& f : mod->functions) {
        if (f.id == new_id || f.name == req.new_fn_name) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DuplicateDefinition,
                "SymbolCollision",
                "$.new_fn_name",
                "Extracted function '" + new_id + "' / '" + req.new_fn_name +
                    "' collides with existing function '" + f.id + "'",
                "distinct function id and name",
                new_id));
            return res;
        }
    }
    for (const auto& e : mod->externs) {
        if (e.id == new_id || e.c_name == req.new_fn_name) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DuplicateDefinition,
                "SymbolCollision",
                "$.new_fn_name",
                "Extracted function '" + new_id + "' collides with existing extern '" + e.id + "'",
                "distinct symbol id and name",
                new_id));
            return res;
        }
    }
    for (const auto& g : mod->globals) {
        if (g.id == new_id || g.name == req.new_fn_name) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DuplicateDefinition,
                "SymbolCollision",
                "$.new_fn_name",
                "Extracted function '" + new_id + "' collides with existing global '" + g.id + "'",
                "distinct symbol id and name",
                new_id));
            return res;
        }
    }

    // Reject if any Stmt::Return appears inside [stmt_start, stmt_end)
    std::vector<Stmt> slice_stmts;
    slice_stmts.reserve(req.stmt_end - req.stmt_start);
    for (size_t i = req.stmt_start; i < req.stmt_end; ++i) {
        slice_stmts.push_back(fn->body[i].clone());
    }
    if (contains_return_in_stmts(slice_stmts)) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.stmt_start",
            "Cannot extract statement slice containing a return statement",
            "statement range without return statements",
            "contains return"));
        return res;
    }

    // Build pre-slice type environment (declaration order preserved) and definite-initialization set
    std::vector<std::string> pre_order;
    std::unordered_map<std::string, TelosType> pre_env;
    std::unordered_set<std::string> def_init_before_slice;
    for (const auto& p : fn->params) {
        if (!pre_env.contains(p.name)) pre_order.push_back(p.name);
        pre_env[p.name] = p.type;
        def_init_before_slice.insert(p.name);
    }
    for (size_t i = 0; i < req.stmt_start; ++i) {
        if (const auto* ls = std::get_if<Stmt::Let>(&fn->body[i].node)) {
            if (!pre_env.contains(ls->name)) pre_order.push_back(ls->name);
            pre_env[ls->name] = ls->type;
        }
    }
    compute_def_init_stmts(fn->body, 0, req.stmt_start, def_init_before_slice);

    std::unordered_set<std::string> global_names;
    for (const auto& g : mod->globals) {
        global_names.insert(g.name);
        global_names.insert(g.id);
    }

    // Build ImportedSymbolTable for effect lookup of imported callees
    std::unordered_map<std::string, const TelosModule*> avail;
    for (const auto& m : mods) avail[m.module_name] = &m;
    const ImportBuildResult imp_res = build_imported_symbol_table(*mod, avail);
    EffectLookup eff_lookup{mod, imp_res.ok ? &imp_res.table : nullptr};

    // Analyze slice
    SliceAnalysis analysis;
    ShadowStack slice_shadows;
    std::vector<std::unordered_map<std::string, TelosType>> local_types;
    std::unordered_set<std::string> guard_names;
    analyze_slice_stmts(fn->body, req.stmt_start, req.stmt_end, /*is_top_level=*/true, pre_env,
                        global_names, slice_shadows, local_types, guard_names, eff_lookup,
                        analysis);

    if (!analysis.unknown_vars.empty()) {
        std::string first_unknown = *analysis.unknown_vars.begin();
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.stmt_start",
            "Statement slice references variable '" + first_unknown +
                "' with unknown enclosing scope/type",
            "variables declared in enclosing function body before stmt_start",
            first_unknown));
        return res;
    }

    // Analyze post-slice liveness: which pre-slice or slice-declared variables are used after stmt_end?
    ShadowStack post_shadows;
    std::unordered_set<std::string> used_after;
    collect_used_vars_in_stmts(fn->body, req.stmt_end, post_shadows, used_after);

    struct LiveOutVar {
        std::string name;
        TelosType type;
        bool from_pre = false;
    };
    std::vector<LiveOutVar> live_outs;
    std::unordered_set<std::string> live_out_seen;

    for (const auto& v : pre_order) {
        if (analysis.mutated_pre.contains(v) && used_after.contains(v) &&
            !analysis.top_level_let_types.contains(v)) {
            if (live_out_seen.insert(v).second) {
                live_outs.push_back(LiveOutVar{v, pre_env.at(v), /*from_pre=*/true});
            }
        }
    }
    for (const auto& [name, ty] : analysis.top_level_lets) {
        if (used_after.contains(name)) {
            if (live_out_seen.insert(name).second) {
                live_outs.push_back(LiveOutVar{name, ty, /*from_pre=*/false});
            }
        }
    }

    if (live_outs.size() >= 2) {
        std::string names;
        for (size_t i = 0; i < live_outs.size(); ++i) {
            if (i > 0) names += ", ";
            names += live_outs[i].name;
        }
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.stmt_start",
            "Cannot extract slice with " + std::to_string(live_outs.size()) +
                " live-out variables (" + names + "); at most 1 live-out variable is supported",
            "0 or 1 live-out variable",
            names));
        return res;
    }

    // Any live-out variable declared before stmt_start that was NOT unconditionally overwritten at
    // top-level (e.g., mutated only inside an `if` branch or `while` loop) MUST also be passed in
    // as a parameter so paths that don't overwrite it preserve its pre-slice value!
    for (const auto& lo : live_outs) {
        if (lo.from_pre && !analysis.overwritten_top_level.contains(lo.name)) {
            analysis.read_before_write_pre.insert(lo.name);
        }
    }

    const ImportedSymbolTable* imp_ptr = imp_res.ok ? &imp_res.table : nullptr;

    // Soundness guards on input parameters crossing [stmt_start, stmt_end):
    // 1. Definite initialization (never pass an uninitialized pre-slice local as an input param)
    // 2. ThreadHandle cannot cross extraction boundary
    // 3. Affine (non-Copy) input used after stmt_end would be moved unless it is the sole returned live-out!
    for (const auto& v : pre_order) {
        if (!analysis.read_before_write_pre.contains(v)) continue;
        const TelosType& ty = pre_env.at(v);
        if (!def_init_before_slice.contains(v)) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DomainValidationFailed,
                "RefactorPreconditionFailed",
                "$.stmt_start",
                "Cannot extract slice passing potentially uninitialized variable '" + v +
                    "' as input parameter",
                "definitely initialized variable before stmt_start",
                v));
            return res;
        }
        if (type_contains_thread_handle(ty, *mod, imp_ptr)) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DomainValidationFailed,
                "RefactorPreconditionFailed",
                "$.stmt_start",
                "Cannot extract slice with thread_handle variable '" + v +
                    "' crossing extraction boundary",
                "non-thread_handle boundary variable",
                type_to_string(ty)));
            return res;
        }
        if (!is_copy_type(ty, *mod, imp_ptr) && used_after.contains(v)) {
            const bool returned_back =
                (live_outs.size() == 1 && live_outs[0].from_pre && live_outs[0].name == v);
            if (!returned_back) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DomainValidationFailed,
                    "RefactorPreconditionFailed",
                    "$.stmt_start",
                    "Cannot extract slice: non-Copy variable '" + v + "' of type '" +
                        type_to_string(ty) + "' would be moved into helper but is still used after stmt_end",
                    "Copy type or returned live-out variable",
                    v));
                return res;
            }
        }
    }

    // Soundness guards on live-out return value:
    // Cannot return Ref/MutRef/Slice/MutSlice/slice-bearing aggregate or ThreadHandle!
    for (const auto& lo : live_outs) {
        if (type_contains_borrow_or_slice(lo.type, *mod, imp_ptr)) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DomainValidationFailed,
                "RefactorPreconditionFailed",
                "$.stmt_start",
                "Cannot extract slice returning borrowed/slice type '" + type_to_string(lo.type) +
                    "' for live-out variable '" + lo.name + "'",
                "owned or Copy non-borrowed return type",
                type_to_string(lo.type)));
            return res;
        }
        if (type_contains_thread_handle(lo.type, *mod, imp_ptr)) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DomainValidationFailed,
                "RefactorPreconditionFailed",
                "$.stmt_start",
                "Cannot extract slice returning thread_handle type '" + type_to_string(lo.type) +
                    "' for live-out variable '" + lo.name + "'",
                "non-thread_handle return type",
                type_to_string(lo.type)));
            return res;
        }
    }

    // Build helper FuncDecl
    FuncDecl helper;
    helper.id = new_id;
    helper.name = req.new_fn_name;
    helper.export_c = false;
    helper.visibility = Visibility::Private;
    helper.visibility_explicit = (mod->ir_version >= 5);
    helper.effects = analysis.effects;

    std::vector<Expr> call_args;
    for (const auto& v : pre_order) {
        if (analysis.read_before_write_pre.contains(v)) {
            helper.params.push_back(ParamDecl{v, pre_env.at(v)});
            call_args.push_back(Expr::make_var(v));
        }
    }

    // Declare local storage in helper for EVERY pre-slice variable mutated in slice that is NOT
    // an input parameter (covers BOTH dead mutated locals and unconditionally overwritten live-outs!).
    for (const auto& v : pre_order) {
        if (analysis.mutated_pre.contains(v) && !analysis.read_before_write_pre.contains(v)) {
            helper.body.push_back(Stmt::Let{v, pre_env.at(v), std::nullopt});
        }
    }
    for (auto& s : slice_stmts) {
        helper.body.push_back(std::move(s));
    }

    Expr call_expr = Expr::make_call(new_id, std::move(call_args));
    Stmt replacement_stmt;
    if (live_outs.empty()) {
        helper.ret_type = TelosType{TypeKind::Void};
        replacement_stmt = Stmt::ExprStmt{std::move(call_expr)};
    } else {
        helper.ret_type = live_outs[0].type;
        helper.body.push_back(Stmt::Return{Expr::make_var(live_outs[0].name)});
        if (live_outs[0].from_pre) {
            replacement_stmt = Stmt::Assign{live_outs[0].name, std::move(call_expr)};
        } else {
            replacement_stmt = Stmt::Let{live_outs[0].name, live_outs[0].type, std::move(call_expr)};
        }
    }

    // Build updated caller
    FuncDecl updated_caller = *fn;
    std::vector<Stmt> new_body;
    new_body.reserve(fn->body.size() - (req.stmt_end - req.stmt_start) + 1);
    for (size_t i = 0; i < req.stmt_start; ++i) {
        new_body.push_back(fn->body[i].clone());
    }
    new_body.push_back(std::move(replacement_stmt));
    for (size_t i = req.stmt_end; i < fn->body.size(); ++i) {
        new_body.push_back(fn->body[i].clone());
    }
    updated_caller.body = std::move(new_body);

    TelosPatch mp;
    mp.upsert_functions.push_back(std::move(helper));
    mp.upsert_functions.push_back(std::move(updated_caller));
    res.patch.module_patches.emplace(mod->module_name, std::move(mp));
    res.ok = true;
    res.summary.push_back("Extracted " + mod->module_name + "::" + new_id + " from " + fn->id +
                          "[" + std::to_string(req.stmt_start) + ".." +
                          std::to_string(req.stmt_end) + ")");
    return res;
}

// ============================================================================
// TelosRefactorEngine::inline_function
// ============================================================================

RefactorResult TelosRefactorEngine::inline_function(const std::vector<TelosModule>& mods,
                                                    const InlineFunctionRequest& req) {
    using namespace refactor_detail;
    RefactorResult res;

    const TelosModule* mod_orig = find_module(mods, req.module_name);
    if (mod_orig == nullptr) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.module_name",
            "Unknown module '" + req.module_name + "'",
            "existing workspace module",
            req.module_name));
        return res;
    }

    // Reject extern functions explicitly
    for (const auto& ext : mod_orig->externs) {
        if (ext.id == req.target_fn_id || ext.c_name == req.target_fn_id) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DomainValidationFailed,
                "RefactorPreconditionFailed",
                "$.target_fn_id",
                "Cannot inline extern function '" + ext.id + "'",
                "internal FuncDecl",
                ext.id));
            return res;
        }
    }

    const FuncDecl* target_fn = nullptr;
    for (const auto& f : mod_orig->functions) {
        if (f.id == req.target_fn_id) {
            target_fn = &f;
            break;
        }
    }
    if (target_fn == nullptr) {
        for (const auto& f : mod_orig->functions) {
            if (f.name == req.target_fn_id) {
                target_fn = &f;
                break;
            }
        }
    }
    if (target_fn == nullptr) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.target_fn_id",
            "Target function '" + req.target_fn_id + "' not found in module '" + req.module_name +
                "'",
            "existing internal FuncDecl",
            req.target_fn_id));
        return res;
    }

    // Reject self or mutually recursive functions
    if (is_fn_recursive(*mod_orig, target_fn->id)) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.target_fn_id",
            "Cannot inline recursive function '" + target_fn->id + "'",
            "non-recursive FuncDecl",
            target_fn->id));
        return res;
    }

    // Reject non-tail or multiple return statements
    const size_t ret_count = count_returns_in_stmts(target_fn->body);
    const bool valid_returns =
        (ret_count == 0 && target_fn->ret_type.kind == TypeKind::Void) ||
        (ret_count == 1 && !target_fn->body.empty() &&
         std::holds_alternative<Stmt::Return>(target_fn->body.back().node));
    if (!valid_returns) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.target_fn_id",
            "Cannot inline function '" + target_fn->id +
                "' with multiple or non-tail return statements",
            "single tail return or void body without returns",
            "return_count=" + std::to_string(ret_count)));
        return res;
    }

    // Reject callees with second-class borrow/slice parameters (cannot bind in Stmt::Let safely!)
    std::unordered_map<std::string, const TelosModule*> avail_mods;
    for (const auto& m : mods) avail_mods[m.module_name] = &m;
    const ImportBuildResult imp_res = build_imported_symbol_table(*mod_orig, avail_mods);
    const ImportedSymbolTable* imp_ptr = imp_res.ok ? &imp_res.table : nullptr;

    for (const auto& p : target_fn->params) {
        if (type_contains_borrow_or_slice(p.type, *mod_orig, imp_ptr)) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DomainValidationFailed,
                "RefactorPreconditionFailed",
                "$.target_fn_id",
                "Cannot inline function '" + target_fn->id + "' with borrowed/slice parameter '" +
                    p.name + "' of type '" + type_to_string(p.type) + "'",
                "non-borrowed/non-slice parameter types",
                type_to_string(p.type)));
            return res;
        }
    }

    std::vector<TelosModule> staged = mods;
    TelosModule* mod = nullptr;
    for (auto& m : staged) {
        if (m.module_name == req.module_name) {
            mod = &m;
            break;
        }
    }

    // Identify caller function indices
    std::vector<size_t> caller_indices;
    if (!req.caller_fn_id.empty()) {
        for (size_t i = 0; i < mod->functions.size(); ++i) {
            if (mod->functions[i].id == req.caller_fn_id ||
                mod->functions[i].name == req.caller_fn_id) {
                caller_indices.push_back(i);
                break;
            }
        }
        if (caller_indices.empty()) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DomainValidationFailed,
                "RefactorPreconditionFailed",
                "$.caller_fn_id",
                "Caller function '" + req.caller_fn_id + "' not found in module '" +
                    req.module_name + "'",
                "existing caller function",
                req.caller_fn_id));
            return res;
        }
    } else {
        for (size_t i = 0; i < mod->functions.size(); ++i) {
            if (mod->functions[i].id != target_fn->id) {
                caller_indices.push_back(i);
            }
        }
    }

    const FuncDecl callee_copy = *target_fn;

    // Collect ALL binding names in callee (params + Let + MatchArm + WithLock) for prefix collision checks
    std::unordered_set<std::string> callee_binding_names;
    for (const auto& p : callee_copy.params) callee_binding_names.insert(p.name);
    collect_all_local_names_in_stmts(callee_copy.body, callee_binding_names);

    // Collect ALL unshadowed local module globals referenced in callee.body for capture guards!
    std::unordered_set<std::string> mod_global_names;
    for (const auto& g : mod_orig->globals) {
        mod_global_names.insert(g.name);
        mod_global_names.insert(g.id);
    }
    std::unordered_set<std::string> callee_free_vars;
    {
        ShadowStack callee_param_shadows(1);
        for (const auto& p : callee_copy.params) callee_param_shadows[0].insert(p.name);
        collect_used_vars_in_stmts(callee_copy.body, 0, callee_param_shadows, callee_free_vars);
    }
    std::unordered_set<std::string> callee_used_globals;
    for (const auto& v : callee_free_vars) {
        if (mod_global_names.contains(v)) {
            callee_used_globals.insert(v);
        }
    }

    size_t total_inlined = 0;
    size_t total_seen = 0;

    for (size_t idx : caller_indices) {
        auto& caller = mod->functions[idx];
        InlinerContext ctx{callee_copy,
                           callee_binding_names,
                           callee_used_globals,
                           req.call_site_index,
                           total_seen,
                           0,
                           0,
                           {},
                           {},
                           {},
                           "RefactorPreconditionFailed"};
        ctx.caller_shadows.emplace_back();
        for (const auto& p : caller.params) {
            ctx.caller_names.insert(p.name);
            ctx.caller_shadows[0].insert(p.name);
        }
        collect_all_local_names_in_stmts(caller.body, ctx.caller_names);
        ctx.inline_in_stmts(caller.body);
        if (!ctx.error.empty()) {
            res.diagnostics.push_back(make_diag(
                ctx.error_code == "SymbolCollision"
                    ? dendron::ErrorCode::DuplicateDefinition
                    : dendron::ErrorCode::DomainValidationFailed,
                ctx.error_code,
                "$.target_fn_id",
                ctx.error,
                "inlinable call site",
                callee_copy.id));
            return res;
        }
        total_inlined += ctx.inlined_count;
        total_seen = ctx.seen_sites;
    }

    if (total_inlined == 0) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            req.call_site_index.has_value() ? "$.call_site_index" : "$.target_fn_id",
            "No matching call site for '" + callee_copy.id + "' found to inline (seen " +
                std::to_string(total_seen) + " site(s))",
            "at least one matching call site",
            callee_copy.id));
        return res;
    }

    // Optionally remove target_fn if unused across the entire workspace (never remove export_c or main!)
    bool removed_callee = false;
    if (req.remove_if_unused && !callee_copy.export_c && callee_copy.name != "main") {
        bool still_referenced = false;

        auto collect_fn_and_contract_callees = [](const FuncDecl& f,
                                                  std::unordered_set<std::string>& out) {
            collect_callees_in_stmts(f.body, out);
            for (const auto& r : f.requires_exprs) collect_callees_in_expr(r, out);
            for (const auto& e : f.ensures_exprs) collect_callees_in_expr(e, out);
        };
        auto collect_extern_contract_callees = [](const ExternFuncDecl& ext,
                                                  std::unordered_set<std::string>& out) {
            for (const auto& r : ext.requires_exprs) collect_callees_in_expr(r, out);
            for (const auto& e : ext.ensures_exprs) collect_callees_in_expr(e, out);
        };

        // Check local calls, spawns, contracts (functions + externs), and tests in `mod`
        for (const auto& f : mod->functions) {
            if (f.id == callee_copy.id) continue;
            std::unordered_set<std::string> callees;
            collect_fn_and_contract_callees(f, callees);
            if (callees.contains(callee_copy.id)) {
                still_referenced = true;
                break;
            }
        }
        if (!still_referenced) {
            for (const auto& ext : mod->externs) {
                std::unordered_set<std::string> callees;
                collect_extern_contract_callees(ext, callees);
                if (callees.contains(callee_copy.id)) {
                    still_referenced = true;
                    break;
                }
            }
        }
        if (!still_referenced) {
            for (const auto& t : mod->tests) {
                if (t.target_fn_id == callee_copy.id) {
                    still_referenced = true;
                    break;
                }
            }
        }

        // Check cross-module calls, spawns, contracts (functions + externs), and tests
        if (!still_referenced) {
            for (const auto& other : staged) {
                if (other.module_name == mod->module_name) continue;
                std::unordered_set<std::string> aliases;
                for (const auto& imp : other.imports) {
                    if (imp.module_name == mod->module_name) {
                        aliases.emplace(imp.effective_alias());
                    }
                }
                if (aliases.empty()) continue;

                auto matches_target = [&](std::string_view qid) {
                    const auto q = split_qualified_name(qid);
                    return q.has_value() && aliases.contains(std::string(q->alias)) &&
                           (q->local == callee_copy.id || q->local == callee_copy.name);
                };

                for (const auto& f : other.functions) {
                    std::unordered_set<std::string> callees;
                    collect_fn_and_contract_callees(f, callees);
                    for (const auto& c : callees) {
                        if (matches_target(c)) {
                            still_referenced = true;
                            break;
                        }
                    }
                    if (still_referenced) break;
                }
                if (still_referenced) break;

                for (const auto& ext : other.externs) {
                    std::unordered_set<std::string> callees;
                    collect_extern_contract_callees(ext, callees);
                    for (const auto& c : callees) {
                        if (matches_target(c)) {
                            still_referenced = true;
                            break;
                        }
                    }
                    if (still_referenced) break;
                }
                if (still_referenced) break;

                for (const auto& t : other.tests) {
                    if (matches_target(t.target_fn_id)) {
                        still_referenced = true;
                        break;
                    }
                }
                if (still_referenced) break;
            }
        }

        if (!still_referenced) {
            mod->functions.erase(
                std::remove_if(mod->functions.begin(), mod->functions.end(),
                               [&](const FuncDecl& f) { return f.id == callee_copy.id; }),
                mod->functions.end());
            removed_callee = true;

            // Prune any selective ImportDecl::symbols entry in other modules naming removed callee
            for (auto& other : staged) {
                if (other.module_name == mod->module_name) continue;
                for (auto it = other.imports.begin(); it != other.imports.end();) {
                    if (it->module_name == mod->module_name && !it->symbols.empty()) {
                        it->symbols.erase(
                            std::remove_if(it->symbols.begin(), it->symbols.end(),
                                           [&](const std::string& sym) {
                                               return import_symbol_matches(sym, SymbolKindTag::Func,
                                                                            callee_copy.id,
                                                                            callee_copy.name);
                                           }),
                            it->symbols.end());
                        if (it->symbols.empty()) {
                            it = other.imports.erase(it);
                            continue;
                        }
                    }
                    ++it;
                }
            }
        }
    }

    for (size_t i = 0; i < mods.size(); ++i) {
        if (auto p = diff_module_to_patch(mods[i], staged[i]); p.has_value()) {
            res.patch.module_patches.emplace(mods[i].module_name, std::move(*p));
        }
    }

    res.ok = true;
    res.summary.push_back("Inlined " + std::to_string(total_inlined) + " call site(s) of " +
                          req.module_name + "::" + callee_copy.id +
                          (removed_callee ? " and removed unused callee" : ""));
    return res;
}

}  // namespace telos
