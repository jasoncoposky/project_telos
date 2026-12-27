#include "telos/vc_prover.hpp"

#include "telos/codec.hpp"
#include "telos/graph_gates.hpp"
#include "telos/invariant_synth.hpp"
#include "z3_common.hpp"

#include <nlohmann/json.hpp>
#include <z3++.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <map>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <tuple>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace telos {

namespace {

using dendron::synth::ProofCheckResult;
using dendron::synth::ProofCheckStatus;
using detail::CalleeContract;
using detail::build_callee_table;
using detail::collect_modified_outer_vars_block;
using detail::collect_mut_borrowed_outer_vars_expr;
using detail::elapsed_ms_since;
using detail::int_bit_width;
using detail::is_float_kind;
using detail::is_signed_int;
using detail::is_unsigned_int;
using detail::make_formal_diag;
using detail::sanitize_ident;
using detail::z3_scalar_const;
using detail::z3_val_to_witness_json;

// ============================================================================
// AST Inspection Helpers
// ============================================================================

bool block_contains_while(const std::vector<Stmt>& stmts);

bool stmt_contains_while(const Stmt& stmt) {
    if (std::holds_alternative<Stmt::While>(stmt.node)) {
        return true;
    }
    if (const auto* if_s = std::get_if<Stmt::If>(&stmt.node)) {
        return block_contains_while(if_s->then_body) || block_contains_while(if_s->else_body);
    }
    if (const auto* m_s = std::get_if<Stmt::Match>(&stmt.node)) {
        for (const auto& arm : m_s->arms) {
            if (block_contains_while(arm.body)) {
                return true;
            }
        }
    }
    if (const auto* wl_s = std::get_if<Stmt::WithLock>(&stmt.node)) {
        return block_contains_while(wl_s->body);
    }
    if (const auto* wr_s = std::get_if<Stmt::WithReadLock>(&stmt.node)) {
        return block_contains_while(wr_s->body);
    }
    if (const auto* ww_s = std::get_if<Stmt::WithWriteLock>(&stmt.node)) {
        return block_contains_while(ww_s->body);
    }
    return false;
}

bool block_contains_while(const std::vector<Stmt>& stmts) {
    for (const auto& s : stmts) {
        if (stmt_contains_while(s)) {
            return true;
        }
    }
    return false;
}

bool fn_contains_while(const FuncDecl& fn) {
    return block_contains_while(fn.body);
}

bool expr_contains_signed_arith(const Expr& expr);
bool block_contains_signed_arith(const std::vector<Stmt>& stmts);

bool expr_contains_signed_arith(const Expr& expr) {
    return std::visit(
        [](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (node.op == UnaryOp::Neg) {
                    return true;
                }
                return node.operand != nullptr && expr_contains_signed_arith(*node.operand);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.op == BinaryOp::Add || node.op == BinaryOp::Sub ||
                    node.op == BinaryOp::Mul || node.op == BinaryOp::Div ||
                    node.op == BinaryOp::Rem) {
                    return true;
                }
                return (node.lhs != nullptr && expr_contains_signed_arith(*node.lhs)) ||
                       (node.rhs != nullptr && expr_contains_signed_arith(*node.rhs));
            } else if constexpr (std::is_same_v<T, Expr::Call> ||
                                 std::is_same_v<T, Expr::Spawn>) {
                for (const auto& a : node.args) {
                    if (expr_contains_signed_arith(a)) {
                        return true;
                    }
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) {
                    if (expr_contains_signed_arith(fv)) {
                        return true;
                    }
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base != nullptr && expr_contains_signed_arith(*node.base);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                return node.payload != nullptr && expr_contains_signed_arith(*node.payload);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew>) {
                return node.value != nullptr && expr_contains_signed_arith(*node.value);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return node.slice != nullptr && expr_contains_signed_arith(*node.slice);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                return (node.slice != nullptr && expr_contains_signed_arith(*node.slice)) ||
                       (node.index != nullptr && expr_contains_signed_arith(*node.index));
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                return (node.slice != nullptr && expr_contains_signed_arith(*node.slice)) ||
                       (node.offset != nullptr && expr_contains_signed_arith(*node.offset));
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                return (node.slice != nullptr && expr_contains_signed_arith(*node.slice)) ||
                       (node.start != nullptr && expr_contains_signed_arith(*node.start)) ||
                       (node.len != nullptr && expr_contains_signed_arith(*node.len));
            } else if constexpr (std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                return node.operand != nullptr && expr_contains_signed_arith(*node.operand);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                return node.len != nullptr && expr_contains_signed_arith(*node.len);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf != nullptr && expr_contains_signed_arith(*node.buf);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                return node.init != nullptr && expr_contains_signed_arith(*node.init);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                return node.target != nullptr && expr_contains_signed_arith(*node.target);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                return (node.target != nullptr && expr_contains_signed_arith(*node.target)) ||
                       (node.delta != nullptr && expr_contains_signed_arith(*node.delta));
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                return (node.target != nullptr && expr_contains_signed_arith(*node.target)) ||
                       (node.expected != nullptr && expr_contains_signed_arith(*node.expected)) ||
                       (node.desired != nullptr && expr_contains_signed_arith(*node.desired));
            } else {
                return false;
            }
        },
        expr.node);
}

bool block_contains_signed_arith(const std::vector<Stmt>& stmts) {
    for (const auto& s : stmts) {
        const bool found = std::visit(
            [](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    return node.init.has_value() && expr_contains_signed_arith(*node.init);
                } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                     std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    return expr_contains_signed_arith(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    return expr_contains_signed_arith(node.cond) ||
                           block_contains_signed_arith(node.then_body) ||
                           block_contains_signed_arith(node.else_body);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    if (expr_contains_signed_arith(node.cond)) {
                        return true;
                    }
                    for (const auto& inv : node.invariants) {
                        if (expr_contains_signed_arith(inv)) {
                            return true;
                        }
                    }
                    if (node.decreases.has_value() &&
                        expr_contains_signed_arith(*node.decreases)) {
                        return true;
                    }
                    return block_contains_signed_arith(node.body);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    return node.value.has_value() && expr_contains_signed_arith(*node.value);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    return expr_contains_signed_arith(node.expr);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    if (expr_contains_signed_arith(node.scrutinee)) {
                        return true;
                    }
                    for (const auto& arm : node.arms) {
                        if (block_contains_signed_arith(arm.body)) {
                            return true;
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    return expr_contains_signed_arith(node.index) ||
                           expr_contains_signed_arith(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    return expr_contains_signed_arith(node.offset) ||
                           expr_contains_signed_arith(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    return expr_contains_signed_arith(node.dst) ||
                           expr_contains_signed_arith(node.dst_ofs) ||
                           expr_contains_signed_arith(node.src) ||
                           expr_contains_signed_arith(node.src_ofs) ||
                           expr_contains_signed_arith(node.len);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    return expr_contains_signed_arith(node.target) ||
                           expr_contains_signed_arith(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    return expr_contains_signed_arith(node.mutex_expr) ||
                           block_contains_signed_arith(node.body);
                } else {
                    return false;
                }
            },
            s.node);
        if (found) {
            return true;
        }
    }
    return false;
}

bool fn_contains_signed_arith(const FuncDecl& fn) {
    for (const auto& r : fn.requires_exprs) {
        if (expr_contains_signed_arith(r)) {
            return true;
        }
    }
    for (const auto& e : fn.ensures_exprs) {
        if (expr_contains_signed_arith(e)) {
            return true;
        }
    }
    return block_contains_signed_arith(fn.body);
}

struct CallEdge {
    size_t callee_idx = 0;
    std::string call_path;
};

void collect_calls_in_expr(const Expr& expr,
                           const std::string& path,
                           const std::unordered_map<std::string, size_t>& fn_id_to_idx,
                           std::vector<CallEdge>& out) {
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (node.operand != nullptr) {
                    collect_calls_in_expr(*node.operand, path + ".operand", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs != nullptr) {
                    collect_calls_in_expr(*node.lhs, path + ".lhs", fn_id_to_idx, out);
                }
                if (node.rhs != nullptr) {
                    collect_calls_in_expr(*node.rhs, path + ".rhs", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::Call> ||
                                 std::is_same_v<T, Expr::Spawn>) {
                auto it = fn_id_to_idx.find(node.callee_id);
                if (it != fn_id_to_idx.end()) {
                    out.push_back(CallEdge{it->second, path});
                }
                for (size_t i = 0; i < node.args.size(); ++i) {
                    collect_calls_in_expr(
                        node.args[i], path + ".args[" + std::to_string(i) + "]", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (size_t i = 0; i < node.field_values.size(); ++i) {
                    collect_calls_in_expr(
                        node.field_values[i],
                        path + ".field_values[" + std::to_string(i) + "]",
                        fn_id_to_idx,
                        out);
                }
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base != nullptr) {
                    collect_calls_in_expr(*node.base, path + ".base", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.payload != nullptr) {
                    collect_calls_in_expr(*node.payload, path + ".payload", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew>) {
                if (node.value != nullptr) {
                    collect_calls_in_expr(*node.value, path + ".value", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice != nullptr) {
                    collect_calls_in_expr(*node.slice, path + ".slice", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice != nullptr) {
                    collect_calls_in_expr(*node.slice, path + ".slice", fn_id_to_idx, out);
                }
                if (node.index != nullptr) {
                    collect_calls_in_expr(*node.index, path + ".index", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe> ||
                                 std::is_same_v<T, Expr::SliceLoadBe> ||
                                 std::is_same_v<T, Expr::SliceLoadU16>) {
                if (node.slice != nullptr) {
                    collect_calls_in_expr(*node.slice, path + ".slice", fn_id_to_idx, out);
                }
                if (node.offset != nullptr) {
                    collect_calls_in_expr(*node.offset, path + ".offset", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                if (node.operand != nullptr) collect_calls_in_expr(*node.operand, path + ".operand", fn_id_to_idx, out);
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp> || std::is_same_v<T, Expr::SliceEq>) {
                if (node.a != nullptr) collect_calls_in_expr(*node.a, path + ".a", fn_id_to_idx, out);
                if (node.b != nullptr) collect_calls_in_expr(*node.b, path + ".b", fn_id_to_idx, out);
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                if (node.slice != nullptr) collect_calls_in_expr(*node.slice, path + ".slice", fn_id_to_idx, out);
                if (node.needle != nullptr) collect_calls_in_expr(*node.needle, path + ".needle", fn_id_to_idx, out);
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                if (node.vec != nullptr) collect_calls_in_expr(*node.vec, path + ".vec", fn_id_to_idx, out);
                if (node.additional != nullptr) collect_calls_in_expr(*node.additional, path + ".additional", fn_id_to_idx, out);
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                if (node.vec != nullptr) collect_calls_in_expr(*node.vec, path + ".vec", fn_id_to_idx, out);
                if (node.src != nullptr) collect_calls_in_expr(*node.src, path + ".src", fn_id_to_idx, out);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice != nullptr) {
                    collect_calls_in_expr(*node.slice, path + ".slice", fn_id_to_idx, out);
                }
                if (node.start != nullptr) {
                    collect_calls_in_expr(*node.start, path + ".start", fn_id_to_idx, out);
                }
                if (node.len != nullptr) {
                    collect_calls_in_expr(*node.len, path + ".len", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                if (node.operand != nullptr) {
                    collect_calls_in_expr(*node.operand, path + ".operand", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                if (node.len != nullptr) {
                    collect_calls_in_expr(*node.len, path + ".len", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf != nullptr) {
                    collect_calls_in_expr(*node.buf, path + ".buf", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                if (node.init != nullptr) {
                    collect_calls_in_expr(*node.init, path + ".init", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                if (node.target != nullptr) {
                    collect_calls_in_expr(*node.target, path + ".target", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                if (node.target != nullptr) {
                    collect_calls_in_expr(*node.target, path + ".target", fn_id_to_idx, out);
                }
                if (node.delta != nullptr) {
                    collect_calls_in_expr(*node.delta, path + ".delta", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                if (node.target != nullptr) {
                    collect_calls_in_expr(*node.target, path + ".target", fn_id_to_idx, out);
                }
                if (node.expected != nullptr) {
                    collect_calls_in_expr(*node.expected, path + ".expected", fn_id_to_idx, out);
                }
                if (node.desired != nullptr) {
                    collect_calls_in_expr(*node.desired, path + ".desired", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                if (node.ptr != nullptr) collect_calls_in_expr(*node.ptr, path + ".ptr", fn_id_to_idx, out);
                if (node.byte_offset != nullptr) collect_calls_in_expr(*node.byte_offset, path + ".byte_offset", fn_id_to_idx, out);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr> || std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                if (node.ptr != nullptr) collect_calls_in_expr(*node.ptr, path + ".ptr", fn_id_to_idx, out);
            }
        },
        expr.node);
}

void collect_calls_in_block(const std::vector<Stmt>& stmts,
                            const std::string& base_path,
                            const std::unordered_map<std::string, size_t>& fn_id_to_idx,
                            std::vector<CallEdge>& out) {
    for (size_t i = 0; i < stmts.size(); ++i) {
        const std::string p = base_path + "[" + std::to_string(i) + "]";
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (node.init.has_value()) {
                        collect_calls_in_expr(*node.init, p + ".init", fn_id_to_idx, out);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                     std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    collect_calls_in_expr(node.value, p + ".value", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    collect_calls_in_expr(node.cond, p + ".cond", fn_id_to_idx, out);
                    collect_calls_in_block(node.then_body, p + ".then_body", fn_id_to_idx, out);
                    collect_calls_in_block(node.else_body, p + ".else_body", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    collect_calls_in_expr(node.cond, p + ".cond", fn_id_to_idx, out);
                    for (size_t k = 0; k < node.invariants.size(); ++k) {
                        collect_calls_in_expr(
                            node.invariants[k],
                            p + ".invariants[" + std::to_string(k) + "]",
                            fn_id_to_idx,
                            out);
                    }
                    if (node.decreases.has_value()) {
                        collect_calls_in_expr(*node.decreases, p + ".decreases", fn_id_to_idx, out);
                    }
                    collect_calls_in_block(node.body, p + ".body", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value.has_value()) {
                        collect_calls_in_expr(*node.value, p + ".value", fn_id_to_idx, out);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    collect_calls_in_expr(node.expr, p + ".expr", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    collect_calls_in_expr(node.scrutinee, p + ".scrutinee", fn_id_to_idx, out);
                    for (size_t a = 0; a < node.arms.size(); ++a) {
                        collect_calls_in_block(
                            node.arms[a].body,
                            p + ".arms[" + std::to_string(a) + "].body",
                            fn_id_to_idx,
                            out);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    collect_calls_in_expr(node.index, p + ".index", fn_id_to_idx, out);
                    collect_calls_in_expr(node.value, p + ".value", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe> ||
                                     std::is_same_v<T, Stmt::SliceStoreBe> ||
                                     std::is_same_v<T, Stmt::SliceStoreU16>) {
                    collect_calls_in_expr(node.offset, p + ".offset", fn_id_to_idx, out);
                    collect_calls_in_expr(node.value, p + ".value", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    collect_calls_in_expr(node.dst, p + ".dst", fn_id_to_idx, out);
                    collect_calls_in_expr(node.value, p + ".value", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    collect_calls_in_expr(node.vec, p + ".vec", fn_id_to_idx, out);
                    collect_calls_in_expr(node.new_len, p + ".new_len", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    collect_calls_in_expr(node.ns, p + ".ns", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                     std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    collect_calls_in_expr(node.ptr, p + ".ptr", fn_id_to_idx, out);
                    collect_calls_in_expr(node.value, p + ".value", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    collect_calls_in_expr(node.dst, p + ".dst", fn_id_to_idx, out);
                    collect_calls_in_expr(node.dst_ofs, p + ".dst_ofs", fn_id_to_idx, out);
                    collect_calls_in_expr(node.src, p + ".src", fn_id_to_idx, out);
                    collect_calls_in_expr(node.src_ofs, p + ".src_ofs", fn_id_to_idx, out);
                    collect_calls_in_expr(node.len, p + ".len", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    collect_calls_in_expr(node.target, p + ".target", fn_id_to_idx, out);
                    collect_calls_in_expr(node.value, p + ".value", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    collect_calls_in_expr(node.mutex_expr, p + ".mutex_expr", fn_id_to_idx, out);
                    collect_calls_in_block(node.body, p + ".body", fn_id_to_idx, out);
                }
            },
            stmts[i].node);
    }
}

// ============================================================================
// Tarjan SCC Recursion Detection
// ============================================================================

struct CyclicSite {
    std::string symbol_id;
    std::string symbol_name;
    std::string call_path;
};

struct RecursionCheckResult {
    std::unordered_set<size_t> cyclic_fn_indices;
    std::unordered_set<std::string> cyclic_symbol_ids;
    std::vector<CyclicSite> cyclic_sites;
    std::unordered_map<std::string, int> bounded_scc_by_id;
};

RecursionCheckResult detect_recursion(const TelosModule& mod) {
    const size_t fn_count = mod.functions.size();
    const size_t ext_count = mod.externs.size();
    const size_t total = fn_count + ext_count;

    std::unordered_map<std::string, size_t> sym_id_to_idx;
    sym_id_to_idx.reserve(total);
    for (size_t i = 0; i < fn_count; ++i) {
        sym_id_to_idx.emplace(mod.functions[i].id, i);
    }
    for (size_t j = 0; j < ext_count; ++j) {
        sym_id_to_idx.emplace(mod.externs[j].id, fn_count + j);
    }

    std::vector<std::vector<CallEdge>> adj(total);
    for (size_t i = 0; i < fn_count; ++i) {
        const auto& fn = mod.functions[i];
        const std::string fn_path = "$.functions[" + std::to_string(i) + "]";
        for (size_t k = 0; k < fn.requires_exprs.size(); ++k) {
            collect_calls_in_expr(
                fn.requires_exprs[k],
                fn_path + ".requires[" + std::to_string(k) + "]",
                sym_id_to_idx,
                adj[i]);
        }
        for (size_t k = 0; k < fn.ensures_exprs.size(); ++k) {
            collect_calls_in_expr(
                fn.ensures_exprs[k],
                fn_path + ".ensures[" + std::to_string(k) + "]",
                sym_id_to_idx,
                adj[i]);
        }
        if (fn.decreases_expr.has_value()) {
            collect_calls_in_expr(
                *fn.decreases_expr,
                fn_path + ".decreases",
                sym_id_to_idx,
                adj[i]);
        }
        collect_calls_in_block(fn.body, fn_path + ".body", sym_id_to_idx, adj[i]);
    }
    for (size_t j = 0; j < ext_count; ++j) {
        const auto& ext = mod.externs[j];
        const size_t node_idx = fn_count + j;
        const std::string ext_path = "$.externs[" + std::to_string(j) + "]";
        for (size_t k = 0; k < ext.requires_exprs.size(); ++k) {
            collect_calls_in_expr(
                ext.requires_exprs[k],
                ext_path + ".requires[" + std::to_string(k) + "]",
                sym_id_to_idx,
                adj[node_idx]);
        }
        for (size_t k = 0; k < ext.ensures_exprs.size(); ++k) {
            collect_calls_in_expr(
                ext.ensures_exprs[k],
                ext_path + ".ensures[" + std::to_string(k) + "]",
                sym_id_to_idx,
                adj[node_idx]);
        }
    }

    std::vector<int> index(total, -1);
    std::vector<int> lowlink(total, -1);
    std::vector<bool> on_stack(total, false);
    std::vector<size_t> st;
    std::vector<int> scc_id(total, -1);
    std::vector<size_t> scc_size;
    int next_index = 0;

    auto strongconnect = [&](auto& self, size_t v) -> void {
        index[v] = next_index;
        lowlink[v] = next_index;
        ++next_index;
        st.push_back(v);
        on_stack[v] = true;

        for (const auto& edge : adj[v]) {
            const size_t w = edge.callee_idx;
            if (index[w] == -1) {
                self(self, w);
                lowlink[v] = std::min(lowlink[v], lowlink[w]);
            } else if (on_stack[w]) {
                lowlink[v] = std::min(lowlink[v], index[w]);
            }
        }

        if (lowlink[v] == index[v]) {
            const int cid = static_cast<int>(scc_size.size());
            size_t count = 0;
            while (true) {
                const size_t w = st.back();
                st.pop_back();
                on_stack[w] = false;
                scc_id[w] = cid;
                ++count;
                if (w == v) {
                    break;
                }
            }
            scc_size.push_back(count);
        }
    };

    for (size_t i = 0; i < total; ++i) {
        if (index[i] == -1) {
            strongconnect(strongconnect, i);
        }
    }

    const size_t num_sccs = scc_size.size();
    std::vector<bool> scc_has_cycle(num_sccs, false);
    std::vector<bool> scc_bounded_ok(num_sccs, true);
    for (size_t u = 0; u < total; ++u) {
        const size_t cid = static_cast<size_t>(scc_id[u]);
        if (scc_size[cid] > 1) scc_has_cycle[cid] = true;
        if (u >= fn_count || !mod.functions[u].decreases_expr.has_value()) {
            scc_bounded_ok[cid] = false;
        }
        for (const auto& edge : adj[u]) {
            if (scc_id[edge.callee_idx] == scc_id[u]) {
                scc_has_cycle[cid] = true;
                if (edge.call_path.find(".body") == std::string::npos) {
                    scc_bounded_ok[cid] = false;
                }
            }
        }
    }

    RecursionCheckResult res;
    for (size_t u = 0; u < total; ++u) {
        const size_t cid = static_cast<size_t>(scc_id[u]);
        if (!scc_has_cycle[cid]) continue;
        if (scc_bounded_ok[cid] && u < fn_count) {
            res.bounded_scc_by_id.emplace(mod.functions[u].id, scc_id[u]);
            continue;
        }
        std::string rec_path;
        for (const auto& edge : adj[u]) {
            if (edge.callee_idx == u || scc_id[edge.callee_idx] == scc_id[u]) {
                if (rec_path.empty()) {
                    rec_path = edge.call_path;
                }
            }
        }
        if (u < fn_count) {
            const auto& fn = mod.functions[u];
            res.cyclic_fn_indices.insert(u);
            res.cyclic_symbol_ids.insert(fn.id);
            if (rec_path.empty()) {
                rec_path = "$.functions[" + std::to_string(u) + "]";
            }
            res.cyclic_sites.push_back(CyclicSite{fn.id, fn.name, std::move(rec_path)});
        } else {
            const size_t ext_idx = u - fn_count;
            const auto& ext = mod.externs[ext_idx];
            res.cyclic_symbol_ids.insert(ext.id);
            if (rec_path.empty()) {
                rec_path = "$.externs[" + std::to_string(ext_idx) + "]";
            }
            res.cyclic_sites.push_back(CyclicSite{ext.id, ext.c_name, std::move(rec_path)});
        }
    }

    return res;
}

// ============================================================================
// Per-Function Symbolic VC Prover
// ============================================================================

struct SymVal {
    TelosType type{TypeKind::Void};
    // Scalar (Bool, I32, I64, U8) or opaque bv64 (StrZ, Handle)
    std::optional<z3::expr> expr;
    // Struct: flattened field_name -> SymVal
    std::map<std::string, SymVal> fields;
    // Enum / Result: tag (bv32, 0..N-1; Ok=0, Err=1) + variant_idx -> payload SymVal
    std::optional<z3::expr> tag;
    std::map<int32_t, SymVal> payloads;
    // Slice<T>: len (bv64 >= 0) + data (Array<bv64, elem_sort>) + optional subslice base offset
    std::optional<z3::expr> slice_len;
    std::optional<z3::expr> slice_data;
    std::optional<z3::expr> slice_data_offset;
    // Arena: cap (bv64 >= 0) + used (0 <= used <= cap)
    std::optional<z3::expr> arena_cap;
    std::optional<z3::expr> arena_used;
    // FnPtr: non-null proof boolean
    std::optional<z3::expr> fn_ptr_nonnull;

    SymVal() = default;
    SymVal(TelosType t, std::optional<z3::expr> e)
        : type(std::move(t)), expr(std::move(e)) {}
};

struct SymEnv {
    std::vector<std::unordered_map<std::string, SymVal>> scopes;

    void push_scope() { scopes.emplace_back(); }
    void pop_scope() { scopes.pop_back(); }

    const SymVal* lookup(const std::string& name) const {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) {
                return &found->second;
            }
        }
        return nullptr;
    }

    SymVal* lookup_mut(const std::string& name) {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) {
                return &found->second;
            }
        }
        return nullptr;
    }

    bool assign(const std::string& name, SymVal val) {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) {
                found->second = std::move(val);
                return true;
            }
        }
        return false;
    }

    std::unordered_set<std::string> all_names() const {
        std::unordered_set<std::string> out;
        for (const auto& sc : scopes) {
            for (const auto& [k, _] : sc) {
                out.insert(k);
            }
        }
        return out;
    }

    std::map<std::string, SymVal> snapshot_visible() const {
        std::map<std::string, SymVal> out;
        for (const auto& sc : scopes) {
            for (const auto& [k, v] : sc) {
                out[k] = v;
            }
        }
        return out;
    }
};

const std::unordered_set<std::string>* lookup_non_aliased_locals(
    const GraphGateVcHints* vc_hints,
    const std::string& mod_name,
    const std::string& fn_id) {
    if (vc_hints == nullptr) {
        return nullptr;
    }
    if (!mod_name.empty()) {
        if (const auto it = vc_hints->vc_non_aliased_locals.find(mod_name + "::" + fn_id);
            it != vc_hints->vc_non_aliased_locals.end()) {
            return &it->second;
        }
    }
    if (const auto it = vc_hints->vc_non_aliased_locals.find(fn_id);
        it != vc_hints->vc_non_aliased_locals.end()) {
        return &it->second;
    }
    return nullptr;
}

const std::unordered_map<std::string, const FuncDecl*>* lookup_mutual_peers(
    const GraphGateVcHints* vc_hints,
    const std::string& mod_name,
    const std::string& fn_id) {
    if (vc_hints == nullptr) {
        return nullptr;
    }
    if (!mod_name.empty()) {
        if (const auto it = vc_hints->mutual_recursion_peers.find(mod_name + "::" + fn_id);
            it != vc_hints->mutual_recursion_peers.end()) {
            return &it->second;
        }
    }
    if (const auto it = vc_hints->mutual_recursion_peers.find(fn_id);
        it != vc_hints->mutual_recursion_peers.end()) {
        return &it->second;
    }
    return nullptr;
}

const std::unordered_map<std::string, std::unordered_set<std::string>>* lookup_ptr_disjoint_vars(
    const GraphGateVcHints* vc_hints,
    const std::string& mod_name,
    const std::string& fn_id) {
    if (vc_hints == nullptr) {
        return nullptr;
    }
    if (!mod_name.empty()) {
        if (const auto it = vc_hints->vc_ptr_disjoint_vars.find(mod_name + "::" + fn_id);
            it != vc_hints->vc_ptr_disjoint_vars.end()) {
            return &it->second;
        }
    }
    if (const auto it = vc_hints->vc_ptr_disjoint_vars.find(fn_id);
        it != vc_hints->vc_ptr_disjoint_vars.end()) {
        return &it->second;
    }
    return nullptr;
}

std::optional<std::string> extract_root_ptr_var(const Expr& e, uint32_t depth = 0) {
    if (depth > 32) {
        return std::nullopt;
    }
    if (const auto* v = std::get_if<Expr::Var>(&e.node)) {
        return v->name;
    }
    if (const auto* ofs = std::get_if<Expr::RawPtrOffset>(&e.node)) {
        if (ofs->ptr) {
            return extract_root_ptr_var(*ofs->ptr, depth + 1);
        }
    }
    return std::nullopt;
}

std::string extract_slice_root_var(const Expr& e, uint32_t depth = 0) {
    if (depth > 32) {
        return {};
    }
    return std::visit(
        [&](const auto& node) -> std::string {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Var>) {
                return node.name;
            } else if constexpr (std::is_same_v<T, Expr::BufAsSlice> ||
                                 std::is_same_v<T, Expr::BufAsMutSlice> ||
                                 std::is_same_v<T, Expr::Borrow> ||
                                 std::is_same_v<T, Expr::BorrowMut>) {
                return node.var_name;
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                return node.slice ? extract_slice_root_var(*node.slice, depth + 1) : std::string{};
            } else if constexpr (std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice>) {
                return node.vec ? extract_slice_root_var(*node.vec, depth + 1) : std::string{};
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base ? extract_slice_root_var(*node.base, depth + 1) : std::string{};
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                return node.operand ? extract_slice_root_var(*node.operand, depth + 1)
                                    : std::string{};
            } else {
                return {};
            }
        },
        e.node);
}

void collect_address_taken_in_expr(const Expr& expr,
                                   std::unordered_set<std::string>& addr_taken,
                                   std::unordered_set<std::string>& slice_ptr_taken,
                                   uint32_t depth = 0) {
    if (depth > 256) {
        return;
    }
    auto rec = [&](const Expr& child) {
        collect_address_taken_in_expr(child, addr_taken, slice_ptr_taken, depth + 1);
    };
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::VarAddrMut>) {
                addr_taken.insert(node.var_name);
            } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                if (node.slice) {
                    const std::string rv = extract_slice_root_var(*node.slice);
                    if (!rv.empty()) {
                        slice_ptr_taken.insert(rv);
                    }
                    rec(*node.slice);
                }
            } else if constexpr (std::is_same_v<T, Expr::Unary> || std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast> || std::is_same_v<T, Expr::BitCast> ||
                                 std::is_same_v<T, Expr::FnPtrIsNull> ||
                                 std::is_same_v<T, Expr::HandleIsNull> ||
                                 std::is_same_v<T, Expr::StrzAsSlice>) {
                if (node.operand) rec(*node.operand);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) rec(*node.lhs);
                if (node.rhs) rec(*node.rhs);
            } else if constexpr (std::is_same_v<T, Expr::Call> || std::is_same_v<T, Expr::Spawn>) {
                for (const auto& a : node.args) rec(a);
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                if (node.callee) rec(*node.callee);
                for (const auto& a : node.args) rec(a);
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) rec(fv);
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) rec(*node.base);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.payload) rec(*node.payload);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew> ||
                                 std::is_same_v<T, Expr::ArcNew>) {
                if (node.value) rec(*node.value);
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                if (node.value) rec(*node.value);
                if (node.drop_fn) rec(*node.drop_fn);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) rec(*node.slice);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) rec(*node.slice);
                if (node.index) rec(*node.index);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice) rec(*node.slice);
                if (node.start) rec(*node.start);
                if (node.len) rec(*node.len);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe> ||
                                 std::is_same_v<T, Expr::SliceLoadBe> ||
                                 std::is_same_v<T, Expr::SliceLoadU16>) {
                if (node.slice) rec(*node.slice);
                if (node.offset) rec(*node.offset);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc> ||
                                 std::is_same_v<T, Expr::ArenaAlloc>) {
                if (node.len) rec(*node.len);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                if (node.cap) rec(*node.cap);
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                 std::is_same_v<T, Expr::ArenaCap>) {
                if (node.arena) rec(*node.arena);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) rec(*node.buf);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew> ||
                                 std::is_same_v<T, Expr::RwLockNew>) {
                if (node.init) rec(*node.init);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                if (node.target) rec(*node.target);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd> ||
                                 std::is_same_v<T, Expr::AtomicFetchSub>) {
                if (node.target) rec(*node.target);
                if (node.delta) rec(*node.delta);
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                if (node.target) rec(*node.target);
                if (node.value) rec(*node.value);
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                if (node.target) rec(*node.target);
                if (node.expected) rec(*node.expected);
                if (node.desired) rec(*node.desired);
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                if (node.condvar) rec(*node.condvar);
                if (node.mutex) rec(*node.mutex);
                if (node.timeout_ns) rec(*node.timeout_ns);
            } else if constexpr (std::is_same_v<T, Expr::ArcClone> ||
                                 std::is_same_v<T, Expr::ArcDeref> ||
                                 std::is_same_v<T, Expr::ArcStrongCount> ||
                                 std::is_same_v<T, Expr::ArcIntoRaw>) {
                if (node.arc) rec(*node.arc);
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> ||
                                 std::is_same_v<T, Expr::ArcBorrowRaw> ||
                                 std::is_same_v<T, Expr::ArcCloneRaw>) {
                if (node.raw) rec(*node.raw);
            } else if constexpr (std::is_same_v<T, Expr::VecLen> ||
                                 std::is_same_v<T, Expr::VecCap> ||
                                 std::is_same_v<T, Expr::VecPop> ||
                                 std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice>) {
                if (node.vec) rec(*node.vec);
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                if (node.vec) rec(*node.vec);
                if (node.value) rec(*node.value);
            } else if constexpr (std::is_same_v<T, Expr::VecGet> ||
                                 std::is_same_v<T, Expr::VecBorrow> ||
                                 std::is_same_v<T, Expr::VecBorrowMut> ||
                                 std::is_same_v<T, Expr::VecRemove>) {
                if (node.vec) rec(*node.vec);
                if (node.index) rec(*node.index);
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                if (node.vec) rec(*node.vec);
                if (node.additional) rec(*node.additional);
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                if (node.vec) rec(*node.vec);
                if (node.src) rec(*node.src);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> ||
                                 std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                if (node.ptr) rec(*node.ptr);
                if (node.len) rec(*node.len);
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                if (node.align) rec(*node.align);
                if (node.size) rec(*node.size);
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp> ||
                                 std::is_same_v<T, Expr::SliceEq>) {
                if (node.a) rec(*node.a);
                if (node.b) rec(*node.b);
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                if (node.slice) rec(*node.slice);
                if (node.needle) rec(*node.needle);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                if (node.ptr) rec(*node.ptr);
                if (node.byte_offset) rec(*node.byte_offset);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr> ||
                                 std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                if (node.ptr) rec(*node.ptr);
            }
        },
        expr.node);
}

void collect_address_taken_in_block(const std::vector<Stmt>& stmts,
                                    std::unordered_set<std::string>& addr_taken,
                                    std::unordered_set<std::string>& slice_ptr_taken,
                                    uint32_t depth = 0) {
    if (depth > 256) {
        return;
    }
    auto rec_e = [&](const Expr& e) {
        collect_address_taken_in_expr(e, addr_taken, slice_ptr_taken, depth + 1);
    };
    auto rec_b = [&](const std::vector<Stmt>& b) {
        collect_address_taken_in_block(b, addr_taken, slice_ptr_taken, depth + 1);
    };
    for (const auto& stmt : stmts) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (node.init.has_value()) rec_e(*node.init);
                } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                     std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign> ||
                                     std::is_same_v<T, Stmt::OsErrnoSet>) {
                    rec_e(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    rec_e(node.cond);
                    rec_b(node.then_body);
                    rec_b(node.else_body);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    rec_e(node.cond);
                    rec_b(node.body);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value.has_value()) rec_e(*node.value);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    rec_e(node.expr);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    rec_e(node.scrutinee);
                    for (const auto& arm : node.arms) rec_b(arm.body);
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    rec_e(node.index);
                    rec_e(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    rec_e(node.dst);
                    rec_e(node.dst_ofs);
                    rec_e(node.src);
                    rec_e(node.src_ofs);
                    rec_e(node.len);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe> ||
                                     std::is_same_v<T, Stmt::SliceStoreBe> ||
                                     std::is_same_v<T, Stmt::SliceStoreU16>) {
                    rec_e(node.offset);
                    rec_e(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    rec_e(node.target);
                    rec_e(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    rec_e(node.mutex_expr);
                    rec_b(node.body);
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    rec_e(node.rwlock_expr);
                    rec_b(node.body);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    rec_e(node.condvar);
                    rec_e(node.mutex);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                    rec_e(node.condvar);
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    rec_e(node.vec);
                    rec_e(node.index);
                    rec_e(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    rec_e(node.vec);
                } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    rec_e(node.ptr);
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    rec_e(node.dst);
                    rec_e(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    rec_e(node.vec);
                    rec_e(node.new_len);
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    rec_e(node.ns);
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                     std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    rec_e(node.ptr);
                    rec_e(node.value);
                }
            },
            stmt.node);
    }
}

class FunctionVcProver {
public:
    FunctionVcProver(const TelosModule& mod,
                     const FuncDecl& fn,
                     size_t fn_idx,
                     const std::unordered_map<std::string, CalleeContract>& callees,
                     const std::unordered_set<std::string>& cyclic_symbol_ids,
                     const std::unordered_map<std::string, int>& bounded_scc_by_id,
                     const VcProofOptions& opts,
                     VcProofSummary& summary,
                     const ImportedSymbolTable* imports = nullptr,
                     const GraphGateVcHints* vc_hints = nullptr)
        : mod_(mod),
          fn_(fn),
          fn_idx_(fn_idx),
          fn_path_("$.functions[" + std::to_string(fn_idx) + "]"),
          callees_(callees),
          cyclic_symbol_ids_(cyclic_symbol_ids),
          bounded_scc_by_id_(bounded_scc_by_id),
          opts_(opts),
          summary_(summary),
          imports_(imports),
          vc_hints_(vc_hints),
          non_aliased_locals_(lookup_non_aliased_locals(vc_hints, mod.module_name, fn.id)),
          ptr_disjoint_vars_(lookup_ptr_disjoint_vars(vc_hints, mod.module_name, fn.id)),
          mutual_peers_(lookup_mutual_peers(vc_hints, mod.module_name, fn.id)),
          ctx_(),
          solver_(ctx_),
          check_fn_overflow_(opts.check_overflow &&
                             (opts.check_all_functions_overflow ||
                              !fn.requires_exprs.empty() ||
                              !fn.ensures_exprs.empty() ||
                              fn.decreases_expr.has_value() ||
                              fn_contains_while(fn))) {
        collect_address_taken_in_block(fn_.body, address_taken_vars_, slice_ptr_taken_vars_);
        if (auto sit = bounded_scc_by_id_.find(fn_.id); sit != bounded_scc_by_id_.end()) {
            my_bounded_scc_ = sit->second;
        }
        z3::params p(ctx_);
        p.set("timeout", opts_.timeout_ms);
        solver_.set(p);

        local_and_alias_structs_.reserve(mod_.structs.size() * 2 +
                                         (imports_ != nullptr ? imports_->modules_by_alias.size() * 4 : 0));
        for (const auto& s : mod_.structs) {
            local_and_alias_structs_.emplace(s.name, &s);
            if (!mod_.module_name.empty()) {
                local_and_alias_structs_.emplace(mod_.module_name + "::" + s.name, &s);
            }
        }
        local_and_alias_enums_.reserve(mod_.enums.size() * 2 +
                                       (imports_ != nullptr ? imports_->modules_by_alias.size() * 4 : 0));
        for (const auto& e : mod_.enums) {
            local_and_alias_enums_.emplace(e.name, &e);
            if (!mod_.module_name.empty()) {
                local_and_alias_enums_.emplace(mod_.module_name + "::" + e.name, &e);
            }
        }
        if (imports_ != nullptr) {
            canonical_structs_.reserve(imports_->canonical_structs.size() * 2);
            for (const auto& [ckey, sd] : imports_->canonical_structs) {
                canonical_structs_.emplace(ckey, &sd);
                if (const auto pos = ckey.rfind("::"); pos != std::string::npos) {
                    struct_owner_info_.emplace(
                        &sd, StructOwnerInfo{ckey.substr(0, pos), "", nullptr});
                }
            }
            canonical_enums_.reserve(imports_->canonical_enums.size() * 2);
            for (const auto& [ckey, ed] : imports_->canonical_enums) {
                canonical_enums_.emplace(ckey, &ed);
            }
            for (const auto& [alias, view] : imports_->modules_by_alias) {
                for (const auto& s : view.structs) {
                    const std::string ckey = view.module_name + "::" + s.name;
                    const StructDecl* ptr = &s;
                    if (const auto it = imports_->canonical_structs.find(ckey);
                        it != imports_->canonical_structs.end()) {
                        ptr = &it->second;
                    }
                    local_and_alias_structs_.insert_or_assign(alias + "::" + s.name, ptr);
                    canonical_structs_.try_emplace(ckey, ptr);
                    struct_owner_info_.insert_or_assign(
                        ptr, StructOwnerInfo{view.module_name, alias, &view});
                }
                for (const auto& e : view.enums) {
                    const std::string ckey = view.module_name + "::" + e.name;
                    const EnumDecl* ptr = &e;
                    if (const auto it = imports_->canonical_enums.find(ckey);
                        it != imports_->canonical_enums.end()) {
                        ptr = &it->second;
                    }
                    local_and_alias_enums_.insert_or_assign(alias + "::" + e.name, ptr);
                    canonical_enums_.try_emplace(ckey, ptr);
                }
            }
        }
    }

    [[nodiscard]] bool overflow_proved() const noexcept { return fn_overflow_proved_; }
    [[nodiscard]] bool skipped_cyclic_callee() const noexcept { return skipped_cyclic_callee_; }

    // Non-vacuity gate for local StructDecl refinement invariants: checks SAT(conj(sd.invariants))
    // over symbolic struct fields (including slice/vec/buf non-negativity and transitive nested
    // struct invariants up to bounded depth 4). Emits StructInvariantVacuous on UNSAT,
    // ProofTimeout on UNKNOWN, and records a passed VC check on SAT.
    void verify_struct_decl(size_t struct_idx) {
        const StructDecl& sd = mod_.structs[struct_idx];
        if (sd.invariants.empty() || !sd.type_params.empty()) {
            return;
        }
        const std::string spath = "$.structs[" + std::to_string(struct_idx) + "]";
        z3::expr inv_pc = ctx_.bool_val(true);

        // Scope 0: module & imported globals
        entry_env_.push_scope();
        for (const auto& g : mod_.globals) {
            SymVal gsv = make_fresh_sym("global_" + sanitize_ident(g.name), g.type, &inv_pc);
            assume_struct_invariants(gsv, g.type, inv_pc, nullptr, "$.globals." + g.name, 0);
            entry_env_.scopes.back().emplace(g.name, std::move(gsv));
        }
        if (imports_ != nullptr) {
            for (const auto& [alias, view] : imports_->modules_by_alias) {
                for (const auto& g : view.globals) {
                    SymVal gsv = make_fresh_sym(
                        "imp_global_" + sanitize_ident(alias) + "_" + sanitize_ident(g.name),
                        g.type,
                        &inv_pc);
                    assume_struct_invariants(
                        gsv, g.type, inv_pc, nullptr,
                        "$.imported_globals." + alias + "." + g.name, 0);
                    if (!g.name.empty()) {
                        entry_env_.scopes.back().emplace(alias + "::" + g.name, gsv);
                    }
                    if (!g.id.empty() && g.id != g.name) {
                        entry_env_.scopes.back().emplace(alias + "::" + g.id, gsv);
                    }
                }
            }
        }

        // Scope 1: symbolic fields of sd (with transitive nested struct invariants)
        SymEnv senv = entry_env_;
        senv.push_scope();
        for (const auto& f : sd.fields) {
            SymVal fsv = make_fresh_sym("field_" + sanitize_ident(f.name), f.type, &inv_pc);
            assume_struct_invariants(
                fsv, f.type, inv_pc, nullptr, spath + ".fields." + f.name, 0);
            senv.scopes.back().emplace(f.name, std::move(fsv));
        }

        // Evaluate conj(sd.invariants)
        for (size_t k = 0; k < sd.invariants.size(); ++k) {
            const std::string inv_path = spath + ".invariants[" + std::to_string(k) + "]";
            z3::expr inv_extra = ctx_.bool_val(true);
            const SymVal iv = eval_expr(
                sd.invariants[k],
                senv,
                inv_pc,
                inv_extra,
                inv_path,
                /*check_safety=*/false,
                /*havoc_mut_borrows=*/false);
            if (iv.expr.has_value()) {
                inv_pc = inv_pc && *iv.expr;
            } else {
                fail_incomplete(
                    "ProofIncomplete",
                    inv_path,
                    "Failed to construct symbolic boolean formula for struct '" + sd.name +
                        "' invariant[" + std::to_string(k) + "]");
                return;
            }
        }

        const auto t0 = std::chrono::steady_clock::now();
        solver_.push();
        solver_.add(inv_pc);
        const z3::check_result cr = solver_.check();
        solver_.pop();
        const uint64_t elapsed = elapsed_ms_since(t0);

        if (cr == z3::unsat) {
            ++summary_.checks_failed;
            const std::string msg =
                "Invariant(s) of struct '" + sd.name + "' are unsatisfiable (vacuous)";
            summary_.proof_checks.push_back(ProofCheckResult{
                spath + ".invariants:StructInvariantVacuous",
                ProofCheckStatus::Counterexample,
                elapsed,
                msg,
                "",
            });
            summary_.diagnostics.push_back(make_formal_diag(
                "StructInvariantVacuous",
                spath + ".invariants",
                msg,
                "satisfiable struct invariant conjunction",
                "unsatisfiable struct invariants"));
            return;
        }
        if (cr == z3::unknown) {
            ++summary_.checks_failed;
            const std::string msg =
                "Z3 solver returned unknown while checking invariant satisfiability of struct '" +
                sd.name + "'";
            summary_.proof_checks.push_back(ProofCheckResult{
                spath + ".invariants:ProofTimeout",
                ProofCheckStatus::Unknown,
                elapsed,
                msg,
                "",
            });
            summary_.diagnostics.push_back(make_formal_diag(
                "ProofTimeout",
                spath + ".invariants",
                msg,
                "decidable struct invariant satisfiability",
                "unknown"));
            return;
        }
        ++summary_.checks_passed;
        summary_.proof_checks.push_back(ProofCheckResult{
            spath + ".invariants:StructInvariantNonVacuous",
            ProofCheckStatus::Proven,
            elapsed,
            "Invariants of struct '" + sd.name + "' are satisfiable",
            "",
        });
    }

    void verify() {
        const size_t failed_before = summary_.checks_failed;

        // 1. Initialize symbolic entry environment: Scope 0 = module & imported globals (fresh
        //    symbolic values accounting for concurrent thread modifications), Scope 1 = params
        z3::expr req_pc = ctx_.bool_val(true);
        z3::expr req_extra = ctx_.bool_val(true);
        entry_env_.push_scope();
        for (const auto& g : mod_.globals) {
            SymVal gsv = make_fresh_sym("global_" + sanitize_ident(g.name), g.type, &req_pc);
            assume_struct_invariants(gsv, g.type, req_pc, nullptr, "$.globals." + g.name, 0);
            entry_env_.scopes.back().emplace(g.name, std::move(gsv));
        }
        if (imports_ != nullptr) {
            for (const auto& [alias, view] : imports_->modules_by_alias) {
                for (const auto& g : view.globals) {
                    SymVal gsv = make_fresh_sym(
                        "imp_global_" + sanitize_ident(alias) + "_" + sanitize_ident(g.name),
                        g.type,
                        &req_pc);
                    assume_struct_invariants(
                        gsv, g.type, req_pc, nullptr,
                        "$.imported_globals." + alias + "." + g.name, 0);
                    if (!g.name.empty()) {
                        entry_env_.scopes.back().emplace(alias + "::" + g.name, gsv);
                    }
                    if (!g.id.empty() && g.id != g.name) {
                        entry_env_.scopes.back().emplace(alias + "::" + g.id, gsv);
                    }
                }
            }
        }
        entry_env_.push_scope();
        for (const auto& param : fn_.params) {
            SymVal psv = make_fresh_sym("param_" + sanitize_ident(param.name), param.type, &req_pc);
            assume_struct_invariants(
                psv, param.type, req_pc, nullptr, fn_path_ + ".params." + param.name, 0);
            entry_env_.scopes.back().emplace(param.name, std::move(psv));
        }

        // 2. Evaluate & verify requires preconditions sequentially
        for (size_t k = 0; k < fn_.requires_exprs.size(); ++k) {
            const std::string r_path = fn_path_ + ".requires[" + std::to_string(k) + "]";
            const SymVal rv = eval_expr(
                fn_.requires_exprs[k],
                entry_env_,
                req_pc,
                req_extra,
                r_path,
                /*check_safety=*/true,
                /*havoc_mut_borrows=*/false);
            if (rv.expr.has_value()) {
                req_pc = req_pc && *rv.expr;
            } else {
                fail_incomplete(
                    "ProofIncomplete",
                    r_path,
                    "Failed to construct symbolic boolean formula for requires[" +
                        std::to_string(k) + "]");
            }
        }

        // 3. Check requires non-vacuity: SAT(conj(requires))
        if (!fn_.requires_exprs.empty()) {
            const auto t0 = std::chrono::steady_clock::now();
            solver_.push();
            solver_.add(req_pc);
            const z3::check_result cr = solver_.check();
            solver_.pop();
            const uint64_t elapsed = elapsed_ms_since(t0);

            if (cr == z3::unsat) {
                ++summary_.checks_failed;
                const std::string msg =
                    "Precondition(s) of function '" + fn_.name + "' are unsatisfiable (vacuous)";
                summary_.proof_checks.push_back(ProofCheckResult{
                    fn_path_ + ".requires:VacuousPrecondition",
                    ProofCheckStatus::Counterexample,
                    elapsed,
                    msg,
                    "",
                });
                summary_.diagnostics.push_back(make_formal_diag(
                    "VacuousPrecondition",
                    fn_path_ + ".requires",
                    msg,
                    "satisfiable precondition conjunction",
                    "unsatisfiable requires"));
                return;
            }
            if (cr == z3::unknown) {
                ++summary_.checks_failed;
                const std::string msg =
                    "Z3 solver returned unknown while checking precondition satisfiability of '" +
                    fn_.name + "'";
                summary_.proof_checks.push_back(ProofCheckResult{
                    fn_path_ + ".requires:ProofTimeout",
                    ProofCheckStatus::Unknown,
                    elapsed,
                    msg,
                    "",
                });
                summary_.diagnostics.push_back(make_formal_diag(
                    "ProofTimeout",
                    fn_path_ + ".requires",
                    msg,
                    "decidable precondition satisfiability",
                    "unknown"));
                return;
            }
            ++summary_.checks_passed;
            summary_.proof_checks.push_back(ProofCheckResult{
                fn_path_ + ".requires:NonVacuous",
                ProofCheckStatus::Proven,
                elapsed,
                "Preconditions of '" + fn_.name + "' are satisfiable",
                "",
            });
        }

        // 4. Check ensures non-tautology: SAT(conj(requires) && !conj(ensures))
        //    Note: Do NOT run overflow safety checks here against an unconstrained `result`;
        //    overflow safety of `ensures` is checked at each Return site against the actual result!
        if (!fn_.ensures_exprs.empty() && opts_.strict_tautological_ensures) {
            SymEnv taut_env = entry_env_;
            z3::expr taut_pc = req_pc;
            z3::expr taut_extra = ctx_.bool_val(true);
            // Refresh MutRef and MutSlice params to fresh post-state values (matching
            // verify_postconditions and `result`) so valid postconditions like
            // `requires *r > 0; ensures *r > 0` are not falsely flagged as tautological!
            const size_t param_scope_idx = taut_env.scopes.size() - 1;
            for (const auto& param : fn_.params) {
                if (param.type.kind == TypeKind::MutRef) {
                    taut_env.scopes[param_scope_idx].insert_or_assign(
                        param.name,
                        make_fresh_sym("taut_" + sanitize_ident(param.name), param.type, &taut_pc));
                } else if (param.type.kind == TypeKind::MutSlice) {
                    if (auto it = taut_env.scopes[param_scope_idx].find(param.name);
                        it != taut_env.scopes[param_scope_idx].end() &&
                        it->second.slice_data.has_value()) {
                        const std::string arr_name =
                            "taut_" + sanitize_ident(param.name) + "_data_f" +
                            std::to_string(fn_idx_) + "_" + std::to_string(++fresh_counter_);
                        it->second.slice_data =
                            ctx_.constant(arr_name.c_str(), it->second.slice_data->get_sort());
                    }
                }
            }
            if (fn_.ret_type.kind != TypeKind::Void) {
                taut_env.scopes.back().emplace(
                    "result", make_fresh_sym("taut_result", fn_.ret_type, &taut_pc));
            }
            z3::expr ens_conj = ctx_.bool_val(true);
            for (size_t k = 0; k < fn_.ensures_exprs.size(); ++k) {
                const std::string e_path = fn_path_ + ".ensures[" + std::to_string(k) + "]";
                const SymVal ev = eval_expr(
                    fn_.ensures_exprs[k],
                    taut_env,
                    taut_pc,
                    taut_extra,
                    e_path,
                    /*check_safety=*/false,
                    /*havoc_mut_borrows=*/false);
                if (ev.expr.has_value()) {
                    ens_conj = ens_conj && *ev.expr;
                } else {
                    fail_incomplete(
                        "ProofIncomplete",
                        e_path,
                        "Failed to construct symbolic boolean formula for ensures[" +
                            std::to_string(k) + "]");
                }
            }

            const auto t0 = std::chrono::steady_clock::now();
            solver_.push();
            solver_.add(taut_pc);
            solver_.add(!ens_conj);
            const z3::check_result cr = solver_.check();
            solver_.pop();
            const uint64_t elapsed = elapsed_ms_since(t0);

            if (cr == z3::unsat) {
                ++summary_.checks_failed;
                const std::string msg =
                    "Postcondition(s) of function '" + fn_.name +
                    "' are tautologically true for every possible return value";
                summary_.proof_checks.push_back(ProofCheckResult{
                    fn_path_ + ".ensures:TautologicalPostcondition",
                    ProofCheckStatus::Counterexample,
                    elapsed,
                    msg,
                    "",
                });
                summary_.diagnostics.push_back(make_formal_diag(
                    "TautologicalPostcondition",
                    fn_path_ + ".ensures",
                    msg,
                    "non-tautological postcondition constraining result",
                    "tautological ensures"));
            } else if (cr == z3::unknown) {
                ++summary_.checks_failed;
                const std::string msg =
                    "Z3 solver returned unknown while checking ensures non-tautology of '" +
                    fn_.name + "'";
                summary_.proof_checks.push_back(ProofCheckResult{
                    fn_path_ + ".ensures:ProofTimeout",
                    ProofCheckStatus::Unknown,
                    elapsed,
                    msg,
                    "",
                });
                summary_.diagnostics.push_back(make_formal_diag(
                    "ProofTimeout",
                    fn_path_ + ".ensures",
                    msg,
                    "decidable ensures non-tautology check",
                    "unknown"));
            } else {
                ++summary_.checks_passed;
                summary_.proof_checks.push_back(ProofCheckResult{
                    fn_path_ + ".ensures:NonTautological",
                    ProofCheckStatus::Proven,
                    elapsed,
                    "Postconditions of '" + fn_.name + "' are non-tautological",
                    "",
                });
            }
        }

        // 4b. Evaluate optional function decreases termination measure at entry
        if (fn_.decreases_expr.has_value()) {
            z3::expr dec_pc = req_pc;
            z3::expr dec_extra = ctx_.bool_val(true);
            const SymVal dv = eval_expr(
                *fn_.decreases_expr,
                entry_env_,
                dec_pc,
                dec_extra,
                fn_path_ + ".decreases",
                /*check_safety=*/true,
                /*havoc_mut_borrows=*/false);
            if (dv.expr.has_value()) {
                const z3::expr d64 =
                    (dv.type.kind == TypeKind::I32) ? z3::sext(*dv.expr, 32) : *dv.expr;
                entry_decreases_ = d64;
                (void)prove_obligation(
                    dec_pc,
                    z3::sge(d64, ctx_.bv_val(0, 64)),
                    entry_env_.snapshot_visible(),
                    "FnDecreasesNonNegative",
                    fn_path_ + ".decreases",
                    "Function decreases measure of '" + fn_.name +
                        "' may be negative on entry (must satisfy decreases >= 0 under requires)",
                    "decreases >= 0",
                    "decreases");
            } else {
                fail_incomplete(
                    "ProofIncomplete",
                    fn_path_ + ".decreases",
                    "Failed to evaluate symbolic decreases measure for '" + fn_.name + "'");
            }
        }

        // 5. Symbolically execute function body
        SymEnv body_env = entry_env_;
        z3::expr pc = req_pc;
        z3::expr extra_pc = ctx_.bool_val(true);
        const bool terminated = exec_block(fn_.body, fn_path_ + ".body", body_env, pc, extra_pc);

        // Implicit fallthrough check for Void functions with ensures
        if (!terminated && fn_.ret_type.kind == TypeKind::Void && !fn_.ensures_exprs.empty()) {
            verify_postconditions(std::nullopt, body_env, pc, fn_path_ + ".body");
        }

        const bool fn_clean = (summary_.checks_failed == failed_before);
        if (fn_clean) {
            ++summary_.functions_proved;
            summary_.loops_proved_fn_ids.push_back(fn_.id);
        }
        if (opts_.check_overflow && fn_clean && !fn_overflow_failed_ &&
            (check_fn_overflow_ || !fn_contains_signed_arith(fn_))) {
            fn_overflow_proved_ = true;
            summary_.overflow_proved_fn_ids.push_back(fn_.id);
        }
    }

private:
    void fail_incomplete(const std::string& code,
                         const std::string& json_path,
                         const std::string& message) {
        fn_overflow_failed_ = true;
        ++summary_.checks_failed;
        summary_.proof_checks.push_back(ProofCheckResult{
            json_path + ":" + code,
            ProofCheckStatus::Unknown,
            0,
            message,
            "",
        });
        summary_.diagnostics.push_back(make_formal_diag(
            code,
            json_path,
            message,
            "complete symbolic verification condition",
            code));
    }
    struct StructOwnerInfo {
        std::string owner_module;
        std::string import_alias;
        const ImportedModuleView* owner_view = nullptr;
    };

    static constexpr uint32_t kMaxStructInvDepth = 4;

    const TelosType* unwrap_struct_wrapper(const TelosType& type) const {
        const TelosType* cur = &type;
        uint32_t hops = 0;
        while ((cur->kind == TypeKind::Own || cur->kind == TypeKind::Ref ||
                cur->kind == TypeKind::MutRef || cur->kind == TypeKind::Box ||
                cur->kind == TypeKind::Arc) &&
               cur->elem != nullptr && hops < kMaxTypeDepth) {
            cur = cur->elem.get();
            ++hops;
        }
        return cur;
    }

    const StructDecl* resolve_struct_decl_for_type(const TelosType& type) const {
        const TelosType* cur = unwrap_struct_wrapper(type);
        if (cur == nullptr || cur->kind != TypeKind::Struct) {
            return nullptr;
        }
        return find_struct(cur->name);
    }

    SymEnv build_struct_invariant_env(const StructDecl& sd,
                                      const SymVal& sv,
                                      const StructOwnerInfo* owner,
                                      bool& all_fields_bound) const {
        SymEnv inv_env;
        inv_env.push_scope();  // Scope 0: globals visible in struct's defining module
        if (!entry_env_.scopes.empty()) {
            if (owner != nullptr && owner->owner_view != nullptr && !owner->import_alias.empty()) {
                const std::string prefix = owner->import_alias + "::";
                for (const auto& g : owner->owner_view->globals) {
                    if (const auto it = entry_env_.scopes[0].find(prefix + g.name);
                        it != entry_env_.scopes[0].end()) {
                        if (!g.name.empty()) {
                            inv_env.scopes.back().emplace(g.name, it->second);
                        }
                        if (!g.id.empty() && g.id != g.name) {
                            inv_env.scopes.back().emplace(g.id, it->second);
                        }
                    }
                }
            } else if (owner == nullptr) {
                inv_env.scopes.back() = entry_env_.scopes[0];
            }
        }
        inv_env.push_scope();  // Scope 1: struct fields bound by field name
        all_fields_bound = true;
        for (const auto& f : sd.fields) {
            if (const auto fit = sv.fields.find(f.name); fit != sv.fields.end()) {
                inv_env.scopes.back().emplace(f.name, fit->second);
            } else {
                all_fields_bound = false;
            }
        }
        return inv_env;
    }

    void assume_struct_invariants(const SymVal& sv,
                                  const TelosType& type,
                                  z3::expr& pc,
                                  z3::expr* extra_pc,
                                  const std::string& path_prefix,
                                  uint32_t depth = 0) {
        if (depth > kMaxStructInvDepth) {
            return;
        }
        const TelosType* cur = unwrap_struct_wrapper(type);
        if (cur == nullptr) {
            return;
        }
        if (cur->kind == TypeKind::Result) {
            if (sv.tag.has_value()) {
                if (cur->elem != nullptr) {
                    if (const auto pit = sv.payloads.find(0); pit != sv.payloads.end()) {
                        z3::expr ok_inv = ctx_.bool_val(true);
                        assume_struct_invariants(
                            pit->second, *cur->elem, ok_inv, nullptr, path_prefix + ".ok", depth + 1);
                        if (!ok_inv.is_true()) {
                            const z3::expr cond_inv = z3::implies(*sv.tag == ctx_.bv_val(0, 32), ok_inv);
                            pc = pc && cond_inv;
                            if (extra_pc != nullptr) {
                                *extra_pc = *extra_pc && cond_inv;
                            }
                        }
                    }
                }
                if (cur->err_type != nullptr) {
                    if (const auto pit = sv.payloads.find(1); pit != sv.payloads.end()) {
                        z3::expr err_inv = ctx_.bool_val(true);
                        assume_struct_invariants(
                            pit->second, *cur->err_type, err_inv, nullptr, path_prefix + ".err", depth + 1);
                        if (!err_inv.is_true()) {
                            const z3::expr cond_inv = z3::implies(*sv.tag == ctx_.bv_val(1, 32), err_inv);
                            pc = pc && cond_inv;
                            if (extra_pc != nullptr) {
                                *extra_pc = *extra_pc && cond_inv;
                            }
                        }
                    }
                }
            }
            return;
        }
        if (cur->kind == TypeKind::Enum) {
            if (sv.tag.has_value()) {
                if (const EnumDecl* ed = find_enum(cur->name)) {
                    for (size_t vi = 0; vi < ed->variants.size(); ++vi) {
                        if (!ed->variants[vi].payload.has_value()) {
                            continue;
                        }
                        if (const auto pit = sv.payloads.find(static_cast<int32_t>(vi));
                            pit != sv.payloads.end()) {
                            z3::expr v_inv = ctx_.bool_val(true);
                            assume_struct_invariants(
                                pit->second,
                                *ed->variants[vi].payload,
                                v_inv,
                                nullptr,
                                path_prefix + "." + ed->variants[vi].name,
                                depth + 1);
                            if (!v_inv.is_true()) {
                                const z3::expr cond_inv = z3::implies(
                                    *sv.tag == ctx_.bv_val(static_cast<int32_t>(vi), 32), v_inv);
                                pc = pc && cond_inv;
                                if (extra_pc != nullptr) {
                                    *extra_pc = *extra_pc && cond_inv;
                                }
                            }
                        }
                    }
                }
            }
            return;
        }
        if (cur->kind != TypeKind::Struct) {
            return;
        }
        const StructDecl* sd = find_struct(cur->name);
        if (sd == nullptr || active_struct_invariants_.contains(sd)) {
            return;
        }

        struct ActiveStructInvGuard {
            std::unordered_set<const StructDecl*>& set;
            const StructDecl* ptr;
            ~ActiveStructInvGuard() { set.erase(ptr); }
        };
        active_struct_invariants_.insert(sd);
        ActiveStructInvGuard active_guard{active_struct_invariants_, sd};

        const StructOwnerInfo* owner = nullptr;
        if (const auto oit = struct_owner_info_.find(sd); oit != struct_owner_info_.end()) {
            owner = &oit->second;
        }
        TypeNamespaceGuard ns_guard(
            active_type_namespace_,
            active_import_alias_,
            owner != nullptr ? owner->owner_module : std::string{},
            owner != nullptr ? owner->import_alias : std::string{});

        // 1. Recurse into nested struct fields (up to bounded depth 4)
        for (const auto& f : sd->fields) {
            if (const auto fit = sv.fields.find(f.name); fit != sv.fields.end()) {
                assume_struct_invariants(
                    fit->second, f.type, pc, extra_pc, path_prefix + "." + f.name, depth + 1);
            }
        }

        // 2. Assume conj(sd->invariants)
        if (sd->invariants.empty()) {
            return;
        }
        bool all_fields_bound = true;
        SymEnv inv_env = build_struct_invariant_env(*sd, sv, owner, all_fields_bound);
        if (!all_fields_bound) {
            return;
        }
        for (size_t k = 0; k < sd->invariants.size(); ++k) {
            z3::expr inv_eval_pc = pc;
            z3::expr inv_eval_extra = ctx_.bool_val(true);
            const SymVal iv = eval_expr(
                sd->invariants[k],
                inv_env,
                inv_eval_pc,
                inv_eval_extra,
                path_prefix + ".invariant[" + std::to_string(k) + "]",
                /*check_safety=*/false,
                /*havoc_mut_borrows=*/false);
            if (!inv_eval_extra.is_true()) {
                pc = pc && inv_eval_extra;
                if (extra_pc != nullptr) {
                    *extra_pc = *extra_pc && inv_eval_extra;
                }
            }
            if (iv.expr.has_value()) {
                pc = pc && *iv.expr;
                if (extra_pc != nullptr) {
                    *extra_pc = *extra_pc && *iv.expr;
                }
            }
        }
    }

    void verify_struct_invariants(const StructDecl& sd,
                                  const SymVal& sv,
                                  const SymEnv& caller_env,
                                  const z3::expr& pc,
                                  const std::string& json_path,
                                  const std::string& site_desc) {
        if (sd.invariants.empty()) {
            return;
        }
        const StructOwnerInfo* owner = nullptr;
        if (const auto oit = struct_owner_info_.find(&sd); oit != struct_owner_info_.end()) {
            owner = &oit->second;
        }
        bool all_fields_bound = true;
        SymEnv inv_env = build_struct_invariant_env(sd, sv, owner, all_fields_bound);
        if (!all_fields_bound) {
            fail_incomplete(
                "ProofIncomplete",
                json_path,
                "Missing symbolic field value(s) while verifying struct '" + sd.name +
                    "' invariant at " + site_desc);
            return;
        }

        z3::expr inv_eval_pc = pc;
        z3::expr inv_eval_extra = ctx_.bool_val(true);
        z3::expr conj = ctx_.bool_val(true);
        {
            TypeNamespaceGuard ns_guard(
                active_type_namespace_,
                active_import_alias_,
                owner != nullptr ? owner->owner_module : std::string{},
                owner != nullptr ? owner->import_alias : std::string{});
            for (size_t k = 0; k < sd.invariants.size(); ++k) {
                const SymVal iv = eval_expr(
                    sd.invariants[k],
                    inv_env,
                    inv_eval_pc,
                    inv_eval_extra,
                    json_path + ".invariant[" + std::to_string(k) + "]",
                    /*check_safety=*/false,
                    /*havoc_mut_borrows=*/false);
                if (!iv.expr.has_value()) {
                    fail_incomplete(
                        "ProofIncomplete",
                        json_path,
                        "Failed to construct symbolic boolean formula for struct '" + sd.name +
                            "' invariant[" + std::to_string(k) + "] at " + site_desc);
                    return;
                }
                conj = conj && *iv.expr;
            }
        }

        std::map<std::string, SymVal> tracked = caller_env.snapshot_visible();
        if (!tracked.contains(sd.name)) {
            tracked.emplace(sd.name, sv);
        } else {
            tracked.insert_or_assign("__struct_" + sd.name, sv);
        }

        (void)prove_obligation(
            inv_eval_pc,
            conj,
            tracked,
            "StructInvariantViolation",
            json_path,
            "Struct '" + sd.name + "' invariant is violated at " + site_desc,
            "struct '" + sd.name + "' invariants hold",
            site_desc);
    }

    const StructDecl* find_struct(const std::string& name) const {
        if (!active_type_namespace_.empty()) {
            // Strict fail-closed namespace isolation inside an imported callee's contract:
            // NEVER fall through to caller-local structs or caller alias bindings.
            if (name.find("::") == std::string::npos) {
                if (auto it = canonical_structs_.find(active_type_namespace_ + "::" + name);
                    it != canonical_structs_.end()) {
                    return it->second;
                }
                return nullptr;
            }
            if (auto it = canonical_structs_.find(name); it != canonical_structs_.end()) {
                return it->second;
            }
            return nullptr;
        }
        if (auto it = local_and_alias_structs_.find(name); it != local_and_alias_structs_.end()) {
            return it->second;
        }
        if (auto it = canonical_structs_.find(name); it != canonical_structs_.end()) {
            return it->second;
        }
        return nullptr;
    }

    const EnumDecl* find_enum(const std::string& name) const {
        if (!active_type_namespace_.empty()) {
            // Strict fail-closed namespace isolation inside an imported callee's contract:
            // NEVER fall through to caller-local enums or caller alias bindings.
            if (name.find("::") == std::string::npos) {
                if (auto it = canonical_enums_.find(active_type_namespace_ + "::" + name);
                    it != canonical_enums_.end()) {
                    return it->second;
                }
                return nullptr;
            }
            if (auto it = canonical_enums_.find(name); it != canonical_enums_.end()) {
                return it->second;
            }
            return nullptr;
        }
        if (auto it = local_and_alias_enums_.find(name); it != local_and_alias_enums_.end()) {
            return it->second;
        }
        if (auto it = canonical_enums_.find(name); it != canonical_enums_.end()) {
            return it->second;
        }
        return nullptr;
    }

    const CalleeContract* lookup_callee(const std::string& callee_id) const {
        if (!active_import_alias_.empty()) {
            // Strict fail-closed namespace isolation inside an imported callee's contract:
            // unqualified IDs resolve ONLY within the callee's own imported module view;
            // qualified IDs inside an imported contract fail closed (never resolved in caller's alias map).
            if (callee_id.find("::") != std::string::npos) {
                return nullptr;
            }
            if (auto it = callees_.find(active_import_alias_ + "::" + callee_id);
                it != callees_.end()) {
                return &it->second;
            }
            return nullptr;
        }
        if (auto it = callees_.find(callee_id); it != callees_.end()) {
            return &it->second;
        }
        return nullptr;
    }

    struct TypeNamespaceGuard {
        std::string& ns_ref;
        std::string& alias_ref;
        std::string saved_ns;
        std::string saved_alias;
        TypeNamespaceGuard(std::string& ns,
                           std::string& al,
                           std::string next_ns,
                           std::string next_al)
            : ns_ref(ns),
              alias_ref(al),
              saved_ns(std::move(ns)),
              saved_alias(std::move(al)) {
            ns_ref = std::move(next_ns);
            alias_ref = std::move(next_al);
        }
        ~TypeNamespaceGuard() {
            ns_ref = std::move(saved_ns);
            alias_ref = std::move(saved_alias);
        }
    };

    void populate_callee_globals(const CalleeContract& callee,
                                 const std::string& prefix,
                                 SymEnv& callee_env,
                                 z3::expr& pc,
                                 z3::expr& extra_pc) {
        if (callee.owner_view != nullptr) {
            for (const auto& g : callee.owner_view->globals) {
                z3::expr g_assump = ctx_.bool_val(true);
                const SymVal gsv = make_fresh_sym(
                    prefix + sanitize_ident(callee.owner_module) + "_" + sanitize_ident(g.name),
                    g.type,
                    &g_assump);
                if (!g_assump.is_true()) {
                    pc = pc && g_assump;
                    extra_pc = extra_pc && g_assump;
                }
                if (!g.name.empty()) {
                    callee_env.scopes.back().emplace(g.name, gsv);
                }
                if (!g.id.empty() && g.id != g.name) {
                    callee_env.scopes.back().emplace(g.id, gsv);
                }
            }
            return;
        }
        for (const auto& g : mod_.globals) {
            z3::expr g_assump = ctx_.bool_val(true);
            callee_env.scopes.back().emplace(
                g.name,
                make_fresh_sym(prefix + sanitize_ident(g.name), g.type, &g_assump));
            if (!g_assump.is_true()) {
                pc = pc && g_assump;
                extra_pc = extra_pc && g_assump;
            }
        }
        if (imports_ != nullptr) {
            for (const auto& [alias, view] : imports_->modules_by_alias) {
                for (const auto& g : view.globals) {
                    z3::expr g_assump = ctx_.bool_val(true);
                    const SymVal gsv = make_fresh_sym(
                        prefix + sanitize_ident(alias) + "_" + sanitize_ident(g.name),
                        g.type,
                        &g_assump);
                    if (!g_assump.is_true()) {
                        pc = pc && g_assump;
                        extra_pc = extra_pc && g_assump;
                    }
                    if (!g.name.empty()) {
                        callee_env.scopes.back().emplace(alias + "::" + g.name, gsv);
                    }
                    if (!g.id.empty() && g.id != g.name) {
                        callee_env.scopes.back().emplace(alias + "::" + g.id, gsv);
                    }
                }
            }
        }
    }

    std::optional<z3::sort> scalar_z3_sort(const TelosType& type, uint32_t depth = 0) {
        if (depth > kMaxTypeDepth) {
            return std::nullopt;
        }
        switch (type.kind) {
            case TypeKind::Bool:
                return ctx_.bool_sort();
            case TypeKind::I32:
            case TypeKind::U32:
                return ctx_.bv_sort(32);
            case TypeKind::I64:
            case TypeKind::U64:
            case TypeKind::StrZ:
            case TypeKind::Handle:
                return ctx_.bv_sort(64);
            case TypeKind::U8:
                return ctx_.bv_sort(8);
            case TypeKind::F32:
                return ctx_.fpa_sort(8, 24);
            case TypeKind::F64:
                return ctx_.fpa_sort(11, 53);
            case TypeKind::Own:
            case TypeKind::Ref:
            case TypeKind::MutRef:
            case TypeKind::Box:
                return type.elem ? scalar_z3_sort(*type.elem, depth + 1) : std::nullopt;
            default:
                return std::nullopt;
        }
    }

    SymVal make_fresh_sym(const std::string& prefix,
                          const TelosType& type,
                          z3::expr* assumptions = nullptr,
                          uint32_t depth = 0) {
        if (depth > kMaxTypeDepth) {
            fail_incomplete(
                "DepthLimitExceeded",
                fn_path_,
                "Symbolic type nesting depth exceeded kMaxTypeDepth (" +
                    std::to_string(kMaxTypeDepth) + ") while verifying '" + fn_.name + "'");
            return SymVal{};
        }
        const std::string sym_name =
            prefix + "_f" + std::to_string(fn_idx_) + "_" + std::to_string(++fresh_counter_);

        switch (type.kind) {
            case TypeKind::Void:
                return SymVal{};
            case TypeKind::Bool:
            case TypeKind::I32:
            case TypeKind::I64:
            case TypeKind::U8:
            case TypeKind::U32:
            case TypeKind::U64:
            case TypeKind::F32:
            case TypeKind::F64:
            case TypeKind::StrZ: {
                auto sym = z3_scalar_const(ctx_, sym_name, type.kind);
                if (!sym.has_value()) {
                    return SymVal{};
                }
                SymVal sv;
                sv.type = type;
                sv.expr = std::move(*sym);
                return sv;
            }
            case TypeKind::Handle: {
                SymVal sv;
                sv.type = type;
                sv.expr = ctx_.bv_const(sym_name.c_str(), 64);
                return sv;
            }
            case TypeKind::Own:
            case TypeKind::Ref:
            case TypeKind::MutRef:
            case TypeKind::Box:
            case TypeKind::Mutex:
            case TypeKind::RwLock:
            case TypeKind::Arc:
            case TypeKind::Atomic: {
                if (!type.elem) {
                    return SymVal{};
                }
                SymVal inner = make_fresh_sym(prefix, *type.elem, assumptions, depth + 1);
                inner.type = type;
                return inner;
            }
            case TypeKind::CondVar: {
                SymVal sv;
                sv.type = type;
                return sv;
            }
            case TypeKind::FnPtr: {
                SymVal sv;
                sv.type = type;
                sv.fn_ptr_nonnull = ctx_.bool_const((sym_name + "_nonnull").c_str());
                return sv;
            }
            case TypeKind::ThreadHandle: {
                if (type.elem && type.elem->kind != TypeKind::Void) {
                    SymVal inner = make_fresh_sym(prefix, *type.elem, assumptions, depth + 1);
                    inner.type = type;
                    return inner;
                }
                SymVal sv;
                sv.type = type;
                return sv;
            }
            case TypeKind::TypeParam:
            case TypeKind::TypeApp:
                return SymVal{};
            case TypeKind::Struct: {
                SymVal sv;
                sv.type = type;
                if (const StructDecl* decl = find_struct(type.name)) {
                    for (const auto& f : decl->fields) {
                        sv.fields.emplace(
                            f.name,
                            make_fresh_sym(
                                prefix + "_" + sanitize_ident(f.name), f.type, assumptions, depth + 1));
                    }
                }
                return sv;
            }
            case TypeKind::Enum: {
                SymVal sv;
                sv.type = type;
                z3::expr tag = ctx_.bv_const((sym_name + "_tag").c_str(), 32);
                sv.tag = tag;
                if (const EnumDecl* decl = find_enum(type.name)) {
                    if (assumptions != nullptr && !decl->variants.empty()) {
                        *assumptions =
                            *assumptions &&
                            z3::sge(tag, ctx_.bv_val(0, 32)) &&
                            z3::slt(tag, ctx_.bv_val(static_cast<int32_t>(decl->variants.size()), 32));
                    }
                    for (size_t vi = 0; vi < decl->variants.size(); ++vi) {
                        if (decl->variants[vi].payload.has_value()) {
                            sv.payloads.emplace(
                                static_cast<int32_t>(vi),
                                make_fresh_sym(
                                    prefix + "_" + sanitize_ident(decl->variants[vi].name),
                                    *decl->variants[vi].payload,
                                    assumptions,
                                    depth + 1));
                        }
                    }
                }
                return sv;
            }
            case TypeKind::Result: {
                SymVal sv;
                sv.type = type;
                z3::expr tag = ctx_.bv_const((sym_name + "_tag").c_str(), 32);
                sv.tag = tag;
                if (assumptions != nullptr) {
                    *assumptions =
                        *assumptions &&
                        ((tag == ctx_.bv_val(0, 32)) || (tag == ctx_.bv_val(1, 32)));
                }
                if (type.elem) {
                    sv.payloads.emplace(
                        0, make_fresh_sym(prefix + "_ok", *type.elem, assumptions, depth + 1));
                }
                if (type.err_type) {
                    sv.payloads.emplace(
                        1, make_fresh_sym(prefix + "_err", *type.err_type, assumptions, depth + 1));
                }
                return sv;
            }
            case TypeKind::Slice:
            case TypeKind::MutSlice:
            case TypeKind::Buf:
            case TypeKind::Vec: {
                SymVal sv;
                sv.type = type;
                z3::expr len = ctx_.bv_const((sym_name + "_len").c_str(), 64);
                sv.slice_len = len;
                if (assumptions != nullptr) {
                    *assumptions = *assumptions && z3::sge(len, ctx_.bv_val(0, 64));
                }
                if (type.elem) {
                    if (auto elem_sort = scalar_z3_sort(*type.elem, depth + 1); elem_sort.has_value()) {
                        const z3::sort arr_sort = ctx_.array_sort(ctx_.bv_sort(64), *elem_sort);
                        sv.slice_data = ctx_.constant((sym_name + "_data").c_str(), arr_sort);
                    }
                }
                return sv;
            }
            case TypeKind::StackBuf: {
                SymVal sv;
                sv.type = type;
                sv.slice_len = ctx_.bv_val(static_cast<uint64_t>(type.array_len), 64);
                if (type.elem) {
                    if (auto elem_sort = scalar_z3_sort(*type.elem, depth + 1); elem_sort.has_value()) {
                        const z3::sort arr_sort = ctx_.array_sort(ctx_.bv_sort(64), *elem_sort);
                        sv.slice_data = ctx_.constant((sym_name + "_data").c_str(), arr_sort);
                    }
                }
                return sv;
            }
            case TypeKind::Arena: {
                SymVal sv;
                sv.type = type;
                z3::expr cap = ctx_.bv_const((sym_name + "_cap").c_str(), 64);
                z3::expr used = ctx_.bv_const((sym_name + "_used").c_str(), 64);
                sv.arena_cap = cap;
                sv.arena_used = used;
                if (assumptions != nullptr) {
                    const z3::expr zero = ctx_.bv_val(0, 64);
                    *assumptions = *assumptions && z3::sge(cap, zero) &&
                                   z3::sge(used, zero) && z3::sle(used, cap);
                }
                return sv;
            }
        }
        return SymVal{};
    }

    static std::optional<z3::expr> ite_opt_expr(const z3::expr& cond,
                                                const std::optional<z3::expr>& a,
                                                const std::optional<z3::expr>& b) {
        if (a.has_value() && b.has_value()) {
            if (static_cast<Z3_ast>(*a) == static_cast<Z3_ast>(*b)) {
                return *a;
            }
            return z3::ite(cond, *a, *b);
        }
        if (a.has_value()) {
            return *a;
        }
        if (b.has_value()) {
            return *b;
        }
        return std::nullopt;
    }

    static const Expr* unwrap_subslice_root(const Expr* expr) noexcept {
        const Expr* cur = expr;
        uint32_t hops = 0;
        while (cur != nullptr && hops < kMaxIrDepth) {
            if (const auto* ss = std::get_if<Expr::SubSlice>(&cur->node)) {
                cur = ss->slice.get();
                ++hops;
            } else {
                break;
            }
        }
        return cur;
    }

    static std::optional<std::string> resolve_mut_slice_root_var(const Expr& expr,
                                                                 const SymEnv& env) {
        const Expr* root = unwrap_subslice_root(&expr);
        if (root == nullptr) {
            return std::nullopt;
        }
        if (const auto* bms = std::get_if<Expr::BufAsMutSlice>(&root->node)) {
            return bms->var_name;
        }
        if (const auto* v = std::get_if<Expr::Var>(&root->node)) {
            if (const SymVal* cur = env.lookup(v->name);
                cur != nullptr && cur->type.kind == TypeKind::MutSlice) {
                return v->name;
            }
        }
        return std::nullopt;
    }

    static SymVal ite_symval(const z3::expr& cond, const SymVal& a, const SymVal& b) {
        SymVal out;
        out.type = (a.type.kind != TypeKind::Void) ? a.type : b.type;
        out.expr = ite_opt_expr(cond, a.expr, b.expr);
        out.tag = ite_opt_expr(cond, a.tag, b.tag);
        out.slice_len = ite_opt_expr(cond, a.slice_len, b.slice_len);
        out.slice_data = ite_opt_expr(cond, a.slice_data, b.slice_data);
        out.arena_cap = ite_opt_expr(cond, a.arena_cap, b.arena_cap);
        out.arena_used = ite_opt_expr(cond, a.arena_used, b.arena_used);
        out.fn_ptr_nonnull = ite_opt_expr(cond, a.fn_ptr_nonnull, b.fn_ptr_nonnull);
        if (a.slice_data_offset.has_value() || b.slice_data_offset.has_value()) {
            const z3::expr zero = cond.ctx().bv_val(0, 64);
            const z3::expr oa = a.slice_data_offset.value_or(zero);
            const z3::expr ob = b.slice_data_offset.value_or(zero);
            out.slice_data_offset = z3::ite(cond, oa, ob);
        }

        for (const auto& [fname, fa] : a.fields) {
            if (auto it = b.fields.find(fname); it != b.fields.end()) {
                out.fields.emplace(fname, ite_symval(cond, fa, it->second));
            } else {
                out.fields.emplace(fname, fa);
            }
        }
        for (const auto& [fname, fb] : b.fields) {
            if (!out.fields.contains(fname)) {
                out.fields.emplace(fname, fb);
            }
        }

        for (const auto& [vidx, pa] : a.payloads) {
            if (auto it = b.payloads.find(vidx); it != b.payloads.end()) {
                out.payloads.emplace(vidx, ite_symval(cond, pa, it->second));
            } else {
                out.payloads.emplace(vidx, pa);
            }
        }
        for (const auto& [vidx, pb] : b.payloads) {
            if (!out.payloads.contains(vidx)) {
                out.payloads.emplace(vidx, pb);
            }
        }
        return out;
    }

    z3::expr intern_str_lit(const std::string& s) {
        auto it = str_handles_.find(s);
        if (it != str_handles_.end()) {
            return ctx_.bv_val(it->second, 64);
        }
        const uint64_t handle = ++next_str_handle_;
        str_handles_.emplace(s, handle);
        return ctx_.bv_val(handle, 64);
    }

    static nlohmann::ordered_json symval_to_witness_json(const z3::model& m,
                                                         const SymVal& sv,
                                                         uint32_t depth = 0) {
        if (depth > kMaxTypeDepth) {
            return nullptr;
        }
        const TelosType* eff = &sv.type;
        uint32_t hops = 0;
        while ((eff->kind == TypeKind::Own || eff->kind == TypeKind::Ref ||
                eff->kind == TypeKind::MutRef || eff->kind == TypeKind::Box ||
                eff->kind == TypeKind::Mutex || eff->kind == TypeKind::Atomic ||
                eff->kind == TypeKind::ThreadHandle) &&
               eff->elem != nullptr && hops < kMaxTypeDepth) {
            eff = eff->elem.get();
            ++hops;
        }
        const TypeKind effective_kind = eff->kind;

        if (sv.expr.has_value()) {
            const z3::expr val = m.eval(*sv.expr, /*model_completion=*/true);
            if (effective_kind == TypeKind::Handle) {
                uint64_t u = 0;
                return val.is_numeral_u64(u) ? nlohmann::ordered_json(u)
                                             : nlohmann::ordered_json(val.to_string());
            }
            return z3_val_to_witness_json(val, effective_kind);
        }
        if (!sv.fields.empty()) {
            nlohmann::ordered_json obj = nlohmann::ordered_json::object();
            for (const auto& [fname, fsv] : sv.fields) {
                nlohmann::ordered_json fval = symval_to_witness_json(m, fsv, depth + 1);
                if (!fval.is_null()) {
                    obj[fname] = std::move(fval);
                }
            }
            return obj.empty() ? nlohmann::ordered_json(nullptr) : obj;
        }
        if (sv.slice_len.has_value()) {
            const z3::expr lval = m.eval(*sv.slice_len, /*model_completion=*/true);
            nlohmann::ordered_json jl = z3_val_to_witness_json(lval, TypeKind::I64);
            if (!jl.is_null()) {
                nlohmann::ordered_json obj = nlohmann::ordered_json::object();
                obj["len"] = std::move(jl);
                return obj;
            }
        }
        if (sv.tag.has_value()) {
            nlohmann::ordered_json obj = nlohmann::ordered_json::object();
            const z3::expr tval = m.eval(*sv.tag, /*model_completion=*/true);
            uint64_t tag_u = 0;
            if (tval.is_numeral_u64(tag_u)) {
                const int32_t tag_i = static_cast<int32_t>(static_cast<uint32_t>(tag_u));
                obj["tag"] = tag_i;
                if (auto pit = sv.payloads.find(tag_i); pit != sv.payloads.end()) {
                    nlohmann::ordered_json pval = symval_to_witness_json(m, pit->second, depth + 1);
                    if (!pval.is_null()) {
                        obj["payload"] = std::move(pval);
                    }
                }
            }
            return obj.empty() ? nlohmann::ordered_json(nullptr) : obj;
        }
        return nullptr;
    }

    std::string extract_witness_json(const z3::model& m,
                                     const std::map<std::string, SymVal>& tracked) const {
        nlohmann::ordered_json j = nlohmann::ordered_json::object();
        for (const auto& [name, sv] : tracked) {
            if (sv.slice_len.has_value()) {
                const z3::expr lval = m.eval(*sv.slice_len, /*model_completion=*/true);
                nlohmann::ordered_json jl = z3_val_to_witness_json(lval, TypeKind::I64);
                if (!jl.is_null()) {
                    j[name + "_len"] = std::move(jl);
                }
                continue;
            }
            nlohmann::ordered_json jval = symval_to_witness_json(m, sv);
            if (!jval.is_null()) {
                j[name] = std::move(jval);
            }
        }
        return j.dump();
    }

    bool prove_obligation(const z3::expr& pc,
                          const z3::expr& obligation,
                          const std::map<std::string, SymVal>& tracked,
                          const std::string& diag_code,
                          const std::string& json_path,
                          const std::string& message,
                          const std::string& expected,
                          const std::string& actual) {
        const auto t0 = std::chrono::steady_clock::now();
        solver_.push();
        solver_.add(pc);
        solver_.add(!obligation);
        const z3::check_result cr = solver_.check();
        const uint64_t elapsed = elapsed_ms_since(t0);

        if (cr == z3::unsat) {
            solver_.pop();
            ++summary_.checks_passed;
            summary_.proof_checks.push_back(ProofCheckResult{
                json_path + ":" + diag_code,
                ProofCheckStatus::Proven,
                elapsed,
                "Proved " + diag_code + " at " + json_path,
                "",
            });
            return true;
        }

        if (diag_code == "SignedOverflow") {
            fn_overflow_failed_ = true;
        }

        if (cr == z3::sat) {
            const std::string witness = extract_witness_json(solver_.get_model(), tracked);
            solver_.pop();
            ++summary_.checks_failed;
            summary_.proof_checks.push_back(ProofCheckResult{
                json_path + ":" + diag_code,
                ProofCheckStatus::Counterexample,
                elapsed,
                message,
                witness,
            });
            summary_.diagnostics.push_back(
                make_formal_diag(diag_code, json_path, message, expected, actual, witness));
            return false;
        }

        // Fail closed on z3::unknown
        solver_.pop();
        ++summary_.checks_failed;
        const std::string timeout_msg =
            "Z3 solver returned unknown (timeout or incomplete) while verifying " + diag_code +
            " at " + json_path;
        summary_.proof_checks.push_back(ProofCheckResult{
            json_path + ":" + diag_code,
            ProofCheckStatus::Unknown,
            elapsed,
            timeout_msg,
            "",
        });
        summary_.diagnostics.push_back(
            make_formal_diag("ProofTimeout", json_path, timeout_msg, expected, "unknown"));
        return false;
    }

    static void merge_env_ite(const z3::expr& cond,
                              SymEnv& target,
                              const SymEnv& then_env,
                              const SymEnv& else_env) {
        const size_t n_scopes =
            std::min({target.scopes.size(), then_env.scopes.size(), else_env.scopes.size()});
        for (size_t s = 0; s < n_scopes; ++s) {
            for (auto& [name, val] : target.scopes[s]) {
                auto tit = then_env.scopes[s].find(name);
                auto eit = else_env.scopes[s].find(name);
                if (tit != then_env.scopes[s].end() && eit != else_env.scopes[s].end()) {
                    val = ite_symval(cond, tit->second, eit->second);
                }
            }
        }
    }

    SymVal eval_expr(const Expr& expr,
                     SymEnv& env,
                     z3::expr& pc,
                     z3::expr& extra_pc,
                     const std::string& path,
                     bool check_safety,
                     bool havoc_mut_borrows = true) {
        return std::visit(
            [&](const auto& node) -> SymVal {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool>) {
                    return SymVal{TelosType{TypeKind::Bool}, ctx_.bool_val(node.value)};
                } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                    return SymVal{TelosType{TypeKind::I32},
                                  ctx_.bv_val(static_cast<int>(node.value), 32)};
                } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                    return SymVal{TelosType{TypeKind::I64},
                                  ctx_.bv_val(static_cast<int64_t>(node.value), 64)};
                } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                    return SymVal{TelosType{TypeKind::U32}, ctx_.bv_val(node.value, 32)};
                } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                    return SymVal{TelosType{TypeKind::U64}, ctx_.bv_val(node.value, 64)};
                } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                    return SymVal{TelosType{TypeKind::F32}, ctx_.fpa_val(node.value)};
                } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                    return SymVal{TelosType{TypeKind::F64}, ctx_.fpa_val(node.value)};
                } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                    return SymVal{TelosType{TypeKind::StrZ}, intern_str_lit(node.value)};
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    const SymVal* found = env.lookup(node.name);
                    if (found != nullptr) {
                        return *found;
                    }
                    return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (node.operand == nullptr) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    const SymVal op = eval_expr(
                        *node.operand,
                        env,
                        pc,
                        extra_pc,
                        path + ".operand",
                        check_safety,
                        havoc_mut_borrows);
                    if (!op.expr.has_value()) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    if (node.op == UnaryOp::Not) {
                        return SymVal{TelosType{TypeKind::Bool}, !(*op.expr)};
                    }
                    if (node.op == UnaryOp::BitNot) {
                        return SymVal{op.type, ~(*op.expr)};
                    }
                    if (node.op == UnaryOp::BitCtz || node.op == UnaryOp::BitClz ||
                        node.op == UnaryOp::BitPopcnt || node.op == UnaryOp::BitBswap) {
                        const unsigned bw = (op.type.kind == TypeKind::U64) ? 64u : 32u;
                        z3::expr fresh = ctx_.bv_const(
                            ("bitop_" + std::to_string(++fresh_counter_)).c_str(), bw);
                        if (node.op != UnaryOp::BitBswap) {
                            const z3::expr le_w = z3::ule(fresh, ctx_.bv_val(bw, bw));
                            pc = pc && le_w;
                            extra_pc = extra_pc && le_w;
                        }
                        return SymVal{op.type, fresh};
                    }
                    // UnaryOp::Neg
                    if (is_float_kind(op.type.kind)) {
                        return SymVal{op.type, z3::expr(ctx_, Z3_mk_fpa_neg(ctx_, *op.expr))};
                    }
                    if (check_safety && check_fn_overflow_ && is_signed_int(op.type.kind)) {
                        prove_obligation(
                            pc,
                            z3::bvneg_no_overflow(*op.expr),
                            env.snapshot_visible(),
                            "SignedOverflow",
                            path,
                            "Signed negation may overflow (operand can equal INT_MIN)",
                            "operand > INT_MIN",
                            "neg");
                    }
                    return SymVal{op.type, -(*op.expr)};
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (node.lhs == nullptr || node.rhs == nullptr) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }

                    // Short-circuit boolean operators (merge any BorrowMut side-effects via ite)
                    if (node.op == BinaryOp::And) {
                        const SymVal lhs = eval_expr(
                            *node.lhs, env, pc, extra_pc, path + ".lhs", check_safety, havoc_mut_borrows);
                        if (!lhs.expr.has_value()) {
                            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                        SymEnv rhs_env = env;
                        z3::expr rhs_pc = pc && *lhs.expr;
                        z3::expr rhs_extra = ctx_.bool_val(true);
                        const SymVal rhs = eval_expr(
                            *node.rhs,
                            rhs_env,
                            rhs_pc,
                            rhs_extra,
                            path + ".rhs",
                            check_safety,
                            havoc_mut_borrows);
                        if (!rhs.expr.has_value()) {
                            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                        if (havoc_mut_borrows) {
                            const SymEnv pre_rhs_env = env;
                            merge_env_ite(*lhs.expr, env, rhs_env, pre_rhs_env);
                        }
                        if (!rhs_extra.is_true()) {
                            z3::expr guarded = z3::implies(*lhs.expr, rhs_extra);
                            pc = pc && guarded;
                            extra_pc = extra_pc && guarded;
                        }
                        return SymVal{TelosType{TypeKind::Bool}, (*lhs.expr) && (*rhs.expr)};
                    }

                    if (node.op == BinaryOp::Or) {
                        const SymVal lhs = eval_expr(
                            *node.lhs, env, pc, extra_pc, path + ".lhs", check_safety, havoc_mut_borrows);
                        if (!lhs.expr.has_value()) {
                            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                        SymEnv rhs_env = env;
                        z3::expr rhs_pc = pc && !(*lhs.expr);
                        z3::expr rhs_extra = ctx_.bool_val(true);
                        const SymVal rhs = eval_expr(
                            *node.rhs,
                            rhs_env,
                            rhs_pc,
                            rhs_extra,
                            path + ".rhs",
                            check_safety,
                            havoc_mut_borrows);
                        if (!rhs.expr.has_value()) {
                            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                        if (havoc_mut_borrows) {
                            const SymEnv pre_rhs_env = env;
                            merge_env_ite(*lhs.expr, env, pre_rhs_env, rhs_env);
                        }
                        if (!rhs_extra.is_true()) {
                            z3::expr guarded = z3::implies(!(*lhs.expr), rhs_extra);
                            pc = pc && guarded;
                            extra_pc = extra_pc && guarded;
                        }
                        return SymVal{TelosType{TypeKind::Bool}, (*lhs.expr) || (*rhs.expr)};
                    }

                    const SymVal lhs = eval_expr(
                        *node.lhs, env, pc, extra_pc, path + ".lhs", check_safety, havoc_mut_borrows);
                    const SymVal rhs = eval_expr(
                        *node.rhs, env, pc, extra_pc, path + ".rhs", check_safety, havoc_mut_borrows);
                    if (!lhs.expr.has_value() || !rhs.expr.has_value()) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }

                    const z3::expr& a = *lhs.expr;
                    const z3::expr& b = *rhs.expr;

                    if (is_float_kind(lhs.type.kind)) {
                        const z3::expr rm = ctx_.fpa_rounding_mode();
                        switch (node.op) {
                            case BinaryOp::Add:
                                return SymVal{lhs.type, z3::expr(ctx_, Z3_mk_fpa_add(ctx_, rm, a, b))};
                            case BinaryOp::Sub:
                                return SymVal{lhs.type, z3::expr(ctx_, Z3_mk_fpa_sub(ctx_, rm, a, b))};
                            case BinaryOp::Mul:
                                return SymVal{lhs.type, z3::expr(ctx_, Z3_mk_fpa_mul(ctx_, rm, a, b))};
                            case BinaryOp::Div:
                                return SymVal{lhs.type, z3::expr(ctx_, Z3_mk_fpa_div(ctx_, rm, a, b))};
                            case BinaryOp::Eq:
                                return SymVal{TelosType{TypeKind::Bool},
                                              z3::expr(ctx_, Z3_mk_fpa_eq(ctx_, a, b))};
                            case BinaryOp::Neq:
                                return SymVal{TelosType{TypeKind::Bool},
                                              !z3::expr(ctx_, Z3_mk_fpa_eq(ctx_, a, b))};
                            case BinaryOp::Lt:
                                return SymVal{TelosType{TypeKind::Bool},
                                              z3::expr(ctx_, Z3_mk_fpa_lt(ctx_, a, b))};
                            case BinaryOp::Lte:
                                return SymVal{TelosType{TypeKind::Bool},
                                              z3::expr(ctx_, Z3_mk_fpa_leq(ctx_, a, b))};
                            case BinaryOp::Gt:
                                return SymVal{TelosType{TypeKind::Bool},
                                              z3::expr(ctx_, Z3_mk_fpa_gt(ctx_, a, b))};
                            case BinaryOp::Gte:
                                return SymVal{TelosType{TypeKind::Bool},
                                              z3::expr(ctx_, Z3_mk_fpa_geq(ctx_, a, b))};
                            default:
                                return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                    }

                    const bool is_unsigned = is_unsigned_int(lhs.type.kind);
                    const unsigned width = int_bit_width(lhs.type.kind);

                    switch (node.op) {
                        case BinaryOp::Add:
                            if (check_safety && check_fn_overflow_ && is_signed_int(lhs.type.kind)) {
                                prove_obligation(
                                    pc,
                                    z3::bvadd_no_overflow(a, b, /*is_signed=*/true) &&
                                        z3::bvadd_no_underflow(a, b),
                                    env.snapshot_visible(),
                                    "SignedOverflow",
                                    path,
                                    "Signed addition may overflow or underflow",
                                    "no signed overflow/underflow",
                                    "add");
                            }
                            return SymVal{lhs.type, a + b};

                        case BinaryOp::Sub:
                            if (check_safety && check_fn_overflow_ && is_signed_int(lhs.type.kind)) {
                                prove_obligation(
                                    pc,
                                    z3::bvsub_no_overflow(a, b) &&
                                        z3::bvsub_no_underflow(a, b, /*is_signed=*/true),
                                    env.snapshot_visible(),
                                    "SignedOverflow",
                                    path,
                                    "Signed subtraction may overflow or underflow",
                                    "no signed overflow/underflow",
                                    "sub");
                            }
                            return SymVal{lhs.type, a - b};

                        case BinaryOp::Mul:
                            if (check_safety && check_fn_overflow_ && is_signed_int(lhs.type.kind)) {
                                prove_obligation(
                                    pc,
                                    z3::bvmul_no_overflow(a, b, /*is_signed=*/true) &&
                                        z3::bvmul_no_underflow(a, b),
                                    env.snapshot_visible(),
                                    "SignedOverflow",
                                    path,
                                    "Signed multiplication may overflow or underflow",
                                    "no signed overflow/underflow",
                                    "mul");
                            }
                            return SymVal{lhs.type, a * b};

                        case BinaryOp::Div: {
                            const unsigned bw = width > 0 ? width : 32u;
                            const z3::expr zero = ctx_.bv_val(0, bw);
                            if (check_safety) {
                                // DivByZero is ALWAYS checked on ALL functions!
                                prove_obligation(
                                    pc,
                                    b != zero,
                                    env.snapshot_visible(),
                                    "DivByZero",
                                    path,
                                    "Division by zero is possible",
                                    "divisor != 0",
                                    "div");
                                if (check_fn_overflow_ && is_signed_int(lhs.type.kind)) {
                                    prove_obligation(
                                        pc && (b != zero),
                                        z3::bvsdiv_no_overflow(a, b),
                                        env.snapshot_visible(),
                                        "SignedOverflow",
                                        path,
                                        "Signed division may overflow (INT_MIN / -1)",
                                        "!(dividend == INT_MIN && divisor == -1)",
                                        "div");
                                }
                            }
                            if (is_unsigned) {
                                return SymVal{lhs.type,
                                              z3::expr(ctx_, Z3_mk_bvudiv(ctx_, a, b))};
                            }
                            return SymVal{lhs.type, z3::expr(ctx_, Z3_mk_bvsdiv(ctx_, a, b))};
                        }

                        case BinaryOp::Rem: {
                            const unsigned bw = width > 0 ? width : 32u;
                            const z3::expr zero = ctx_.bv_val(0, bw);
                            if (check_safety) {
                                prove_obligation(
                                    pc,
                                    b != zero,
                                    env.snapshot_visible(),
                                    "DivByZero",
                                    path,
                                    "Remainder by zero is possible",
                                    "divisor != 0",
                                    "rem");
                                if (check_fn_overflow_ && is_signed_int(lhs.type.kind)) {
                                    prove_obligation(
                                        pc && (b != zero),
                                        z3::bvsdiv_no_overflow(a, b),
                                        env.snapshot_visible(),
                                        "SignedOverflow",
                                        path,
                                        "Signed remainder may overflow (INT_MIN % -1)",
                                        "!(dividend == INT_MIN && divisor == -1)",
                                        "rem");
                                }
                            }
                            if (is_unsigned) {
                                return SymVal{lhs.type,
                                              z3::expr(ctx_, Z3_mk_bvurem(ctx_, a, b))};
                            }
                            return SymVal{lhs.type, z3::expr(ctx_, Z3_mk_bvsrem(ctx_, a, b))};
                        }

                        case BinaryOp::BitAnd:
                            return SymVal{lhs.type, a & b};
                        case BinaryOp::BitOr:
                            return SymVal{lhs.type, a | b};
                        case BinaryOp::BitXor:
                            return SymVal{lhs.type, a ^ b};

                        case BinaryOp::Shl:
                        case BinaryOp::Shr: {
                            const unsigned bw = width > 0 ? width : 32u;
                            const z3::expr w_val = ctx_.bv_val(bw, bw);
                            const z3::expr in_range =
                                is_unsigned
                                    ? z3::ult(b, w_val)
                                    : (z3::sge(b, ctx_.bv_val(0, bw)) && z3::slt(b, w_val));
                            if (check_safety) {
                                prove_obligation(
                                    pc,
                                    in_range,
                                    env.snapshot_visible(),
                                    "ShiftOutOfRange",
                                    path,
                                    "Shift amount may be out of range (requires 0 <= rhs < " +
                                        std::to_string(bw) + ")",
                                    "0 <= shift < " + std::to_string(bw),
                                    node.op == BinaryOp::Shl ? "shl" : "shr");
                            }
                            if (node.op == BinaryOp::Shl) {
                                return SymVal{lhs.type, z3::shl(a, b)};
                            }
                            return SymVal{lhs.type, is_unsigned ? z3::lshr(a, b) : z3::ashr(a, b)};
                        }

                        case BinaryOp::Eq:
                            return SymVal{TelosType{TypeKind::Bool}, a == b};
                        case BinaryOp::Neq:
                            return SymVal{TelosType{TypeKind::Bool}, a != b};
                        case BinaryOp::Lt:
                            return SymVal{TelosType{TypeKind::Bool},
                                          is_unsigned ? z3::ult(a, b) : z3::slt(a, b)};
                        case BinaryOp::Lte:
                            return SymVal{TelosType{TypeKind::Bool},
                                          is_unsigned ? z3::ule(a, b) : z3::sle(a, b)};
                        case BinaryOp::Gt:
                            return SymVal{TelosType{TypeKind::Bool},
                                          is_unsigned ? z3::ugt(a, b) : z3::sgt(a, b)};
                        case BinaryOp::Gte:
                            return SymVal{TelosType{TypeKind::Bool},
                                          is_unsigned ? z3::uge(a, b) : z3::sge(a, b)};
                        case BinaryOp::And:
                        case BinaryOp::Or:
                        default:
                            break;
                    }
                    return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    std::vector<SymVal> arg_vals;
                    arg_vals.reserve(node.args.size());
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        arg_vals.push_back(eval_expr(
                            node.args[i],
                            env,
                            pc,
                            extra_pc,
                            path + ".args[" + std::to_string(i) + "]",
                            check_safety,
                            havoc_mut_borrows));
                    }

                    auto havoc_call_mut_args = [&]() {
                        if (!havoc_mut_borrows) {
                            return;
                        }
                        for (size_t k = 0; k < node.args.size(); ++k) {
                            const Expr& arg = node.args[k];
                            const Expr* unwrapped_arg = unwrap_subslice_root(&arg);
                            const bool is_mut_arg_val =
                                (k < arg_vals.size()) &&
                                (arg_vals[k].type.kind == TypeKind::MutSlice ||
                                 arg_vals[k].type.kind == TypeKind::MutRef);
                            if (unwrapped_arg == nullptr) {
                                if (is_mut_arg_val) {
                                    fail_incomplete(
                                        "ProofIncomplete",
                                        path + ".args[" + std::to_string(k) + "]",
                                        "Cannot resolve mutable slice/reference root variable for call argument havoc");
                                }
                                continue;
                            }
                            if (const auto* bm = std::get_if<Expr::BorrowMut>(&unwrapped_arg->node)) {
                                if (const SymVal* cur = env.lookup(bm->var_name)) {
                                    z3::expr assump = ctx_.bool_val(true);
                                    SymVal fresh = make_fresh_sym(
                                        "mutcall_" + sanitize_ident(bm->var_name), cur->type, &assump);
                                    if (!assump.is_true()) {
                                        pc = pc && assump;
                                        extra_pc = extra_pc && assump;
                                    }
                                    assume_struct_invariants(
                                        fresh, cur->type, pc, &extra_pc,
                                        path + ".args[" + std::to_string(k) + "]", 0);
                                    env.assign(bm->var_name, std::move(fresh));
                                }
                            } else if (const auto* bms = std::get_if<Expr::BufAsMutSlice>(&unwrapped_arg->node)) {
                                if (SymVal* cur = env.lookup_mut(bms->var_name)) {
                                    if (cur->slice_data.has_value()) {
                                        const std::string arr_name =
                                            "mutslice_" + sanitize_ident(bms->var_name) + "_f" +
                                            std::to_string(fn_idx_) + "_" +
                                            std::to_string(++fresh_counter_);
                                        cur->slice_data = ctx_.constant(
                                            arr_name.c_str(), cur->slice_data->get_sort());
                                    }
                                }
                            } else if (const auto* v = std::get_if<Expr::Var>(&unwrapped_arg->node)) {
                                if (SymVal* cur = env.lookup_mut(v->name)) {
                                    if (cur->type.kind == TypeKind::MutRef) {
                                        z3::expr assump = ctx_.bool_val(true);
                                        SymVal fresh = make_fresh_sym(
                                            "mutcall_" + sanitize_ident(v->name), cur->type, &assump);
                                        if (!assump.is_true()) {
                                            pc = pc && assump;
                                            extra_pc = extra_pc && assump;
                                        }
                                        assume_struct_invariants(
                                            fresh, cur->type, pc, &extra_pc,
                                            path + ".args[" + std::to_string(k) + "]", 0);
                                        env.assign(v->name, std::move(fresh));
                                    } else if (cur->type.kind == TypeKind::MutSlice) {
                                        if (cur->slice_data.has_value()) {
                                            const std::string arr_name =
                                                "mutslice_" + sanitize_ident(v->name) + "_f" +
                                                std::to_string(fn_idx_) + "_" +
                                                std::to_string(++fresh_counter_);
                                            cur->slice_data = ctx_.constant(
                                                arr_name.c_str(), cur->slice_data->get_sort());
                                        }
                                    }
                                }
                            } else if (const auto* vms = std::get_if<Expr::VecAsMutSlice>(&unwrapped_arg->node)) {
                                if (vms->vec) {
                                    if (const auto* vv = std::get_if<Expr::Var>(&vms->vec->node)) {
                                        if (SymVal* cur = env.lookup_mut(vv->name);
                                            cur != nullptr && cur->slice_data.has_value()) {
                                            const std::string arr_name =
                                                "mutvec_" + sanitize_ident(vv->name) + "_f" +
                                                std::to_string(fn_idx_) + "_" +
                                                std::to_string(++fresh_counter_);
                                            cur->slice_data = ctx_.constant(
                                                arr_name.c_str(), cur->slice_data->get_sort());
                                        }
                                    }
                                }
                            } else if (const auto* vbm = std::get_if<Expr::VecBorrowMut>(&unwrapped_arg->node)) {
                                if (vbm->vec) {
                                    if (const auto* vv = std::get_if<Expr::Var>(&vbm->vec->node)) {
                                        if (SymVal* cur = env.lookup_mut(vv->name);
                                            cur != nullptr && cur->slice_data.has_value()) {
                                            const std::string arr_name =
                                                "mutvec_" + sanitize_ident(vv->name) + "_f" +
                                                std::to_string(fn_idx_) + "_" +
                                                std::to_string(++fresh_counter_);
                                            cur->slice_data = ctx_.constant(
                                                arr_name.c_str(), cur->slice_data->get_sort());
                                        }
                                    }
                                }
                            } else if (std::holds_alternative<Expr::RawPtrAsMutSlice>(unwrapped_arg->node)) {
                                // Raw FFI pointer memory is untracked in the SMT array model;
                                // mutating through raw_ptr_as_mut_slice cannot stale-alias any local.
                            } else if (is_mut_arg_val) {
                                fail_incomplete(
                                    "ProofIncomplete",
                                    path + ".args[" + std::to_string(k) + "]",
                                    "Cannot resolve mutable slice/reference root variable for call argument havoc");
                            }
                        }
                    };

                    const CalleeContract* callee_ptr = lookup_callee(node.callee_id);
                    if (callee_ptr == nullptr) {
                        havoc_call_mut_args();
                        if (havoc_mut_borrows) {
                            havoc_address_taken_non_disjoint(env, pc, extra_pc);
                        }
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    const CalleeContract& callee = *callee_ptr;

                    // Guard against infinite recursion when expanding callee contracts
                    const bool is_known_cyclic = cyclic_symbol_ids_.contains(callee.id);
                    const bool is_active = active_contract_callees_.contains(callee.id);
                    if (is_known_cyclic || is_active) {
                        skipped_cyclic_callee_ = true;
                        if (!is_known_cyclic) {
                            ++summary_.checks_failed;
                            const std::string msg =
                                "Cyclic contract expansion detected for callee '" + callee.name +
                                "' (" + callee.id + ")";
                            summary_.proof_checks.push_back(ProofCheckResult{
                                path + ":RecursionUnsupported",
                                ProofCheckStatus::Counterexample,
                                0,
                                msg,
                                "",
                            });
                            summary_.diagnostics.push_back(make_formal_diag(
                                "RecursionUnsupported",
                                path,
                                msg,
                                "acyclic contract call graph",
                                callee.id));
                        }
                        havoc_call_mut_args();
                        if (havoc_mut_borrows) {
                            havoc_address_taken_non_disjoint(env, pc, extra_pc);
                        }
                        return make_fresh_sym("ret_" + sanitize_ident(callee.id), callee.ret_type);
                    }

                    struct ActiveContractGuard {
                        std::unordered_set<std::string>& set;
                        std::string id;
                        ~ActiveContractGuard() { set.erase(id); }
                    };
                    active_contract_callees_.insert(callee.id);
                    ActiveContractGuard guard{active_contract_callees_, callee.id};

                    SymEnv callee_env;
                    callee_env.push_scope();  // Scope 0: callee module globals (fresh symbolic state)
                    populate_callee_globals(callee, "callee_global_", callee_env, pc, extra_pc);
                    callee_env.push_scope();  // Scope 1: callee parameters
                    const size_t n_params = std::min(callee.params->size(), arg_vals.size());
                    for (size_t k = 0; k < n_params; ++k) {
                        callee_env.scopes.back().emplace((*callee.params)[k].name, arg_vals[k]);
                    }

                    if (check_safety) {
                        TypeNamespaceGuard ns_guard(
                            active_type_namespace_,
                            active_import_alias_,
                            callee.owner_module,
                            callee.import_alias);
                        for (size_t k = 0; k < callee.requires_exprs->size(); ++k) {
                            z3::expr req_eval_pc = pc;
                            z3::expr req_eval_extra = ctx_.bool_val(true);
                            const SymVal req_v = eval_expr(
                                (*callee.requires_exprs)[k],
                                callee_env,
                                req_eval_pc,
                                req_eval_extra,
                                path + ".callee_requires[" + std::to_string(k) + "]",
                                /*check_safety=*/false,
                                /*havoc_mut_borrows=*/false);
                            if (req_v.expr.has_value()) {
                                prove_obligation(
                                    req_eval_pc,
                                    *req_v.expr,
                                    env.snapshot_visible(),
                                    "PreconditionNotMet",
                                    path,
                                    "Precondition[" + std::to_string(k) + "] of callee '" +
                                        callee.name + "' (" + callee.id + ") is not guaranteed at call site",
                                    "callee precondition[" + std::to_string(k) + "] holds",
                                    callee.id);
                            } else {
                                fail_incomplete(
                                    "ProofIncomplete",
                                    path,
                                    "Failed to evaluate callee precondition[" + std::to_string(k) +
                                        "] for '" + callee.name + "'");
                            }
                        }

                        if (check_safety) {
                            const FuncDecl* hint_peer_fn = nullptr;
                            bool is_scc_peer = false;
                            const bool is_local_callee =
                                callee.owner_module.empty() || callee.owner_module == mod_.module_name;
                            std::string raw_callee_id = callee.id;
                            if (!callee.import_alias.empty()) {
                                const std::string pfx = callee.import_alias + "::";
                                if (raw_callee_id.rfind(pfx, 0) == 0) {
                                    raw_callee_id = raw_callee_id.substr(pfx.size());
                                }
                            }
                            if (my_bounded_scc_ >= 0 && is_local_callee) {
                                if (auto csit = bounded_scc_by_id_.find(raw_callee_id);
                                    csit != bounded_scc_by_id_.end() &&
                                    csit->second == my_bounded_scc_) {
                                    is_scc_peer = true;
                                }
                            }
                            if (mutual_peers_ != nullptr) {
                                const std::string owner_mod =
                                    callee.owner_module.empty() ? mod_.module_name : callee.owner_module;
                                if (!owner_mod.empty()) {
                                    if (auto qit = mutual_peers_->find(owner_mod + "::" + raw_callee_id);
                                        qit != mutual_peers_->end()) {
                                        is_scc_peer = true;
                                        hint_peer_fn = qit->second;
                                    }
                                }
                                if (!is_scc_peer && is_local_callee) {
                                    if (auto pit = mutual_peers_->find(raw_callee_id);
                                        pit != mutual_peers_->end()) {
                                        is_scc_peer = true;
                                        hint_peer_fn = pit->second;
                                    }
                                }
                            }
                            if (is_scc_peer) {
                                const Expr* peer_dec = callee.decreases_expr;
                                if (peer_dec == nullptr && hint_peer_fn != nullptr &&
                                    hint_peer_fn->decreases_expr.has_value()) {
                                    peer_dec = &(*hint_peer_fn->decreases_expr);
                                }
                                if (peer_dec != nullptr && entry_decreases_.has_value()) {
                                    z3::expr dec_eval_pc = pc;
                                    z3::expr dec_eval_extra = ctx_.bool_val(true);
                                    const SymVal cdv = eval_expr(
                                        *peer_dec,
                                        callee_env,
                                        dec_eval_pc,
                                        dec_eval_extra,
                                        path + ".callee_decreases",
                                        /*check_safety=*/false,
                                        /*havoc_mut_borrows=*/false);
                                    if (cdv.expr.has_value()) {
                                        const z3::expr cd64 =
                                            (cdv.type.kind == TypeKind::I32)
                                                ? z3::sext(*cdv.expr, 32)
                                                : *cdv.expr;
                                        const z3::expr dec_ok =
                                            z3::sge(cd64, ctx_.bv_val(0, 64)) &&
                                            z3::slt(cd64, *entry_decreases_);
                                        prove_obligation(
                                            dec_eval_pc,
                                            dec_ok,
                                            env.snapshot_visible(),
                                            "FnDecreasesStrict",
                                            path,
                                            "Recursive call to '" + callee.name +
                                                "' does not strictly decrease the termination measure (requires 0 <= callee_decreases < entry_decreases)",
                                            "0 <= callee_decreases && callee_decreases < entry_decreases",
                                            callee.id);
                                    } else {
                                        fail_incomplete(
                                            "ProofIncomplete",
                                            path,
                                            "Failed to evaluate callee decreases measure for recursive call to '" +
                                                callee.name + "'");
                                    }
                                } else {
                                    fail_incomplete(
                                        "ProofIncomplete",
                                        path,
                                        "Missing decreases measure on recursive call to '" +
                                            callee.name + "'");
                                }
                            }
                        }
                    }

                    // Havoc mutably borrowed caller variables IMMEDIATELY at the call site so
                    // subsequent sibling subexpressions (e.g. f(borrow_mut x) + x.n) observe
                    // post-call state rather than stale pre-call values!
                    havoc_call_mut_args();
                    if (havoc_mut_borrows) {
                        havoc_address_taken_non_disjoint(env, pc, extra_pc);
                    }

                    // Bind post-havoc state for BorrowMut / BufAsMutSlice / MutSlice (including SubSlice)
                    // params into callee_env before assuming callee postconditions.
                    if (havoc_mut_borrows) {
                        for (size_t k = 0; k < n_params; ++k) {
                            if (const auto* bm = std::get_if<Expr::BorrowMut>(&node.args[k].node)) {
                                if (const SymVal* post = env.lookup(bm->var_name)) {
                                    SymVal wrapped = *post;
                                    wrapped.type = TelosType::make_mut_ref(post->type);
                                    callee_env.scopes.back().insert_or_assign(
                                        (*callee.params)[k].name, std::move(wrapped));
                                }
                            } else if (const auto root_name =
                                           resolve_mut_slice_root_var(node.args[k], env);
                                       root_name.has_value()) {
                                if (const SymVal* post = env.lookup(*root_name)) {
                                    // Preserve subslice's type, slice_len, and slice_data_offset while
                                    // rebinding slice_data to the freshly havoced post-call backing array!
                                    SymVal updated = arg_vals[k];
                                    updated.type = (*callee.params)[k].type;
                                    updated.slice_data = post->slice_data;
                                    callee_env.scopes.back().insert_or_assign(
                                        (*callee.params)[k].name, std::move(updated));
                                }
                            } else if (const auto* v = std::get_if<Expr::Var>(&node.args[k].node)) {
                                if (const SymVal* post = env.lookup(v->name)) {
                                    if (post->type.kind == TypeKind::MutRef) {
                                        callee_env.scopes.back().insert_or_assign(
                                            (*callee.params)[k].name, *post);
                                    }
                                }
                            }
                        }
                    }

                    SymVal ret_sym;
                    {
                        TypeNamespaceGuard ns_guard(
                            active_type_namespace_,
                            active_import_alias_,
                            callee.owner_module,
                            callee.import_alias);
                        z3::expr ret_assump = ctx_.bool_val(true);
                        ret_sym = make_fresh_sym(
                            "ret_" + sanitize_ident(callee.id), callee.ret_type, &ret_assump);
                        if (!ret_assump.is_true()) {
                            pc = pc && ret_assump;
                            extra_pc = extra_pc && ret_assump;
                        }
                        assume_struct_invariants(
                            ret_sym, callee.ret_type, pc, &extra_pc, path + ".ret", 0);
                        if (callee.ret_type.kind != TypeKind::Void) {
                            callee_env.scopes.back().emplace("result", ret_sym);
                        }
                        for (size_t k = 0; k < callee.ensures_exprs->size(); ++k) {
                            z3::expr ens_eval_pc = pc;
                            z3::expr ens_eval_extra = ctx_.bool_val(true);
                            const SymVal ens_v = eval_expr(
                                (*callee.ensures_exprs)[k],
                                callee_env,
                                ens_eval_pc,
                                ens_eval_extra,
                                path + ".callee_ensures[" + std::to_string(k) + "]",
                                /*check_safety=*/false,
                                /*havoc_mut_borrows=*/false);
                            if (!ens_eval_extra.is_true()) {
                                pc = pc && ens_eval_extra;
                                extra_pc = extra_pc && ens_eval_extra;
                            }
                            if (ens_v.expr.has_value()) {
                                pc = pc && *ens_v.expr;
                                extra_pc = extra_pc && *ens_v.expr;
                            }
                        }
                    }

                    return ret_sym;
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    const StructDecl* decl = find_struct(node.type_name);
                    if (decl == nullptr) {
                        return SymVal{};
                    }
                    SymVal sv;
                    sv.type = TelosType::make_struct(node.type_name);
                    for (size_t i = 0; i < node.field_values.size(); ++i) {
                        SymVal fv = eval_expr(
                            node.field_values[i],
                            env,
                            pc,
                            extra_pc,
                            path + ".field_values[" + std::to_string(i) + "]",
                            check_safety,
                            havoc_mut_borrows);
                        if (i < decl->fields.size()) {
                            sv.fields.emplace(decl->fields[i].name, std::move(fv));
                        }
                    }
                    if (check_safety && !decl->invariants.empty()) {
                        verify_struct_invariants(
                            *decl, sv, env, pc, path, "struct_init '" + node.type_name + "'");
                    }
                    return sv;
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (node.base == nullptr) {
                        return SymVal{};
                    }
                    const SymVal base_v = eval_expr(
                        *node.base, env, pc, extra_pc, path + ".base", check_safety, havoc_mut_borrows);
                    if (auto it = base_v.fields.find(node.field_name); it != base_v.fields.end()) {
                        return it->second;
                    }
                    return SymVal{};
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    const EnumDecl* decl = find_enum(node.enum_name);
                    if (decl == nullptr) {
                        return SymVal{};
                    }
                    int32_t v_idx = -1;
                    for (size_t i = 0; i < decl->variants.size(); ++i) {
                        if (decl->variants[i].name == node.variant_name) {
                            v_idx = static_cast<int32_t>(i);
                            break;
                        }
                    }
                    if (v_idx < 0) {
                        return SymVal{};
                    }
                    SymVal sv;
                    sv.type = TelosType::make_enum(node.enum_name);
                    sv.tag = ctx_.bv_val(v_idx, 32);
                    if (node.payload != nullptr) {
                        sv.payloads.emplace(
                            v_idx,
                            eval_expr(
                                *node.payload,
                                env,
                                pc,
                                extra_pc,
                                path + ".payload",
                                check_safety,
                                havoc_mut_borrows));
                    }
                    return sv;
                } else if constexpr (std::is_same_v<T, Expr::OkExpr>) {
                    SymVal sv;
                    sv.type = TelosType::make_result(node.ok_type, node.err_type);
                    sv.tag = ctx_.bv_val(0, 32);
                    if (node.value != nullptr) {
                        sv.payloads.emplace(
                            0,
                            eval_expr(
                                *node.value,
                                env,
                                pc,
                                extra_pc,
                                path + ".value",
                                check_safety,
                                havoc_mut_borrows));
                    }
                    return sv;
                } else if constexpr (std::is_same_v<T, Expr::ErrExpr>) {
                    SymVal sv;
                    sv.type = TelosType::make_result(node.ok_type, node.err_type);
                    sv.tag = ctx_.bv_val(1, 32);
                    if (node.value != nullptr) {
                        sv.payloads.emplace(
                            1,
                            eval_expr(
                                *node.value,
                                env,
                                pc,
                                extra_pc,
                                path + ".value",
                                check_safety,
                                havoc_mut_borrows));
                    }
                    return sv;
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (node.slice == nullptr) {
                        return SymVal{};
                    }
                    const SymVal sv = eval_expr(
                        *node.slice, env, pc, extra_pc, path + ".slice", check_safety, havoc_mut_borrows);
                    if (sv.slice_len.has_value()) {
                        SymVal out;
                        out.type = TelosType{TypeKind::I64};
                        out.expr = *sv.slice_len;
                        return out;
                    }
                    z3::expr len_assump = ctx_.bool_val(true);
                    SymVal fresh_len = make_fresh_sym("slice_len", TelosType{TypeKind::I64}, &len_assump);
                    if (fresh_len.expr.has_value()) {
                        const z3::expr nonneg = z3::sge(*fresh_len.expr, ctx_.bv_val(0, 64));
                        pc = pc && nonneg;
                        extra_pc = extra_pc && nonneg;
                    }
                    return fresh_len;
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    if (node.slice == nullptr || node.index == nullptr) {
                        if (check_safety) {
                            fail_incomplete(
                                "ProofIncomplete",
                                path,
                                "Malformed SliceIndex expression missing slice or index operand");
                        }
                        return SymVal{};
                    }
                    const SymVal sv = eval_expr(
                        *node.slice, env, pc, extra_pc, path + ".slice", check_safety, havoc_mut_borrows);
                    const SymVal iv = eval_expr(
                        *node.index, env, pc, extra_pc, path + ".index", check_safety, havoc_mut_borrows);

                    const TelosType* slice_ty = &sv.type;
                    while ((slice_ty->kind == TypeKind::Own || slice_ty->kind == TypeKind::Ref ||
                            slice_ty->kind == TypeKind::MutRef || slice_ty->kind == TypeKind::Box) &&
                           slice_ty->elem != nullptr) {
                        slice_ty = slice_ty->elem.get();
                    }
                    const TelosType elem_type =
                        ((slice_ty->kind == TypeKind::Slice ||
                          slice_ty->kind == TypeKind::MutSlice ||
                          slice_ty->kind == TypeKind::Buf ||
                          slice_ty->kind == TypeKind::StackBuf) &&
                         slice_ty->elem != nullptr)
                            ? *slice_ty->elem
                            : TelosType{TypeKind::Void};

                    if (check_safety && (!sv.slice_len.has_value() || !iv.expr.has_value())) {
                        fail_incomplete(
                            "ProofIncomplete",
                            path,
                            "Cannot prove SliceIndex bounds because symbolic slice length or index is unavailable");
                    }

                    if (iv.expr.has_value()) {
                        const z3::expr idx_64 =
                            (iv.type.kind == TypeKind::I32) ? z3::sext(*iv.expr, 32) : *iv.expr;
                        if (check_safety && sv.slice_len.has_value()) {
                            std::map<std::string, SymVal> tracked = env.snapshot_visible();
                            if (!tracked.contains("index")) {
                                SymVal idx_sv;
                                idx_sv.type = TelosType{TypeKind::I64};
                                idx_sv.expr = idx_64;
                                tracked.emplace("index", std::move(idx_sv));
                            }
                            if (!std::holds_alternative<Expr::Var>(node.slice->node) &&
                                !tracked.contains("slice_len")) {
                                SymVal len_sv;
                                len_sv.type = TelosType{TypeKind::I64};
                                len_sv.expr = *sv.slice_len;
                                tracked.emplace("slice_len", std::move(len_sv));
                            }
                            const z3::expr in_bounds =
                                z3::sge(idx_64, ctx_.bv_val(0, 64)) &&
                                z3::slt(idx_64, *sv.slice_len);
                            if (prove_obligation(
                                    pc,
                                    in_bounds,
                                    tracked,
                                    "SliceOutOfBounds",
                                    path,
                                    "Slice index may be out of bounds (requires 0 <= index && index < slice_len)",
                                    "0 <= index && index < slice_len",
                                    "slice_index")) {
                                ++summary_.slice_bounds_proved;
                            }
                        }
                        if (sv.slice_data.has_value()) {
                            const z3::expr eff_idx =
                                sv.slice_data_offset.has_value()
                                    ? (*sv.slice_data_offset + idx_64)
                                    : idx_64;
                            SymVal elem_sv;
                            elem_sv.type = elem_type;
                            elem_sv.expr = z3::select(*sv.slice_data, eff_idx);
                            return elem_sv;
                        }
                    }

                    z3::expr elem_assump = ctx_.bool_val(true);
                    SymVal fresh_elem = make_fresh_sym("slice_elem", elem_type, &elem_assump);
                    if (!elem_assump.is_true()) {
                        pc = pc && elem_assump;
                        extra_pc = extra_pc && elem_assump;
                    }
                    assume_struct_invariants(fresh_elem, elem_type, pc, &extra_pc, path, 0);
                    return fresh_elem;
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                    if (node.slice == nullptr || node.offset == nullptr) {
                        if (check_safety) {
                            fail_incomplete(
                                "ProofIncomplete",
                                path,
                                "Malformed SliceLoadLe expression missing slice or offset operand");
                        }
                        return SymVal{};
                    }
                    const int64_t width = (node.target_type.kind == TypeKind::U64) ? 8 : 4;
                    const SymVal sv = eval_expr(
                        *node.slice, env, pc, extra_pc, path + ".slice", check_safety, havoc_mut_borrows);
                    const SymVal ov = eval_expr(
                        *node.offset, env, pc, extra_pc, path + ".offset", check_safety, havoc_mut_borrows);
                    if (check_safety && (!sv.slice_len.has_value() || !ov.expr.has_value())) {
                        fail_incomplete(
                            "ProofIncomplete",
                            path,
                            "Cannot prove SliceLoadLe bounds because symbolic slice length or offset is unavailable");
                    }
                    if (ov.expr.has_value()) {
                        const z3::expr ofs_64 =
                            (ov.type.kind == TypeKind::I32) ? z3::sext(*ov.expr, 32) : *ov.expr;
                        if (check_safety && sv.slice_len.has_value()) {
                            std::map<std::string, SymVal> tracked = env.snapshot_visible();
                            if (!tracked.contains("offset")) {
                                SymVal ofs_sv;
                                ofs_sv.type = TelosType{TypeKind::I64};
                                ofs_sv.expr = ofs_64;
                                tracked.emplace("offset", std::move(ofs_sv));
                            }
                            if (!std::holds_alternative<Expr::Var>(node.slice->node) &&
                                !tracked.contains("slice_len")) {
                                SymVal len_sv;
                                len_sv.type = TelosType{TypeKind::I64};
                                len_sv.expr = *sv.slice_len;
                                tracked.emplace("slice_len", std::move(len_sv));
                            }
                            const z3::expr zero64 = ctx_.bv_val(0, 64);
                            const z3::expr width64 = ctx_.bv_val(width, 64);
                            const z3::expr in_bounds =
                                z3::sge(ofs_64, zero64) &&
                                z3::sle(width64, *sv.slice_len) &&
                                z3::sle(ofs_64, *sv.slice_len - width64);
                            if (prove_obligation(
                                    pc,
                                    in_bounds,
                                    tracked,
                                    "SliceOutOfBounds",
                                    path,
                                    "Slice little-endian load may be out of bounds (requires 0 <= offset && offset <= slice_len - width)",
                                    width == 8
                                        ? "0 <= offset && offset <= slice_len - 8"
                                        : "0 <= offset && offset <= slice_len - 4",
                                    width == 8 ? "slice_load_u64_le" : "slice_load_u32_le")) {
                                ++summary_.slice_bounds_proved;
                            }
                        }
                        if (sv.slice_data.has_value()) {
                            const z3::expr base_ofs =
                                sv.slice_data_offset.has_value()
                                    ? (*sv.slice_data_offset + ofs_64)
                                    : ofs_64;
                            z3::expr acc = z3::select(
                                *sv.slice_data, base_ofs + ctx_.bv_val(width - 1, 64));
                            for (int64_t b = width - 2; b >= 0; --b) {
                                acc = z3::concat(
                                    acc,
                                    z3::select(*sv.slice_data, base_ofs + ctx_.bv_val(b, 64)));
                            }
                            SymVal res_sv;
                            res_sv.type = node.target_type;
                            res_sv.expr = acc;
                            return res_sv;
                        }
                    }
                    z3::expr elem_assump = ctx_.bool_val(true);
                    SymVal fresh_val = make_fresh_sym("slice_le", node.target_type, &elem_assump);
                    if (!elem_assump.is_true()) {
                        pc = pc && elem_assump;
                        extra_pc = extra_pc && elem_assump;
                    }
                    return fresh_val;
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    if (node.slice == nullptr || node.start == nullptr || node.len == nullptr) {
                        if (check_safety) {
                            fail_incomplete(
                                "ProofIncomplete",
                                path,
                                "Malformed SubSlice expression missing slice, start, or len operand");
                        }
                        return SymVal{};
                    }
                    const SymVal sv = eval_expr(
                        *node.slice, env, pc, extra_pc, path + ".slice", check_safety, havoc_mut_borrows);
                    const SymVal startv = eval_expr(
                        *node.start, env, pc, extra_pc, path + ".start", check_safety, havoc_mut_borrows);
                    const SymVal lenv = eval_expr(
                        *node.len, env, pc, extra_pc, path + ".len", check_safety, havoc_mut_borrows);

                    if (check_safety &&
                        (!sv.slice_len.has_value() || !startv.expr.has_value() || !lenv.expr.has_value())) {
                        fail_incomplete(
                            "ProofIncomplete",
                            path,
                            "Cannot prove SubSlice bounds because symbolic slice length, start, or len is unavailable");
                    }

                    if (check_safety && sv.slice_len.has_value() &&
                        startv.expr.has_value() && lenv.expr.has_value()) {
                        std::map<std::string, SymVal> tracked = env.snapshot_visible();
                        if (!tracked.contains("start")) {
                            SymVal st_sv;
                            st_sv.type = TelosType{TypeKind::I64};
                            st_sv.expr = *startv.expr;
                            tracked.emplace("start", std::move(st_sv));
                        }
                        if (!tracked.contains("len")) {
                            SymVal ln_sv;
                            ln_sv.type = TelosType{TypeKind::I64};
                            ln_sv.expr = *lenv.expr;
                            tracked.emplace("len", std::move(ln_sv));
                        }
                        if (!std::holds_alternative<Expr::Var>(node.slice->node) &&
                            !tracked.contains("slice_len")) {
                            SymVal sl_sv;
                            sl_sv.type = TelosType{TypeKind::I64};
                            sl_sv.expr = *sv.slice_len;
                            tracked.emplace("slice_len", std::move(sl_sv));
                        }
                        const z3::expr zero64 = ctx_.bv_val(0, 64);
                        const z3::expr in_bounds =
                            z3::sge(*startv.expr, zero64) &&
                            z3::sge(*lenv.expr, zero64) &&
                            z3::sle(*lenv.expr, *sv.slice_len) &&
                            z3::sle(*startv.expr, *sv.slice_len - *lenv.expr);
                        if (prove_obligation(
                                pc,
                                in_bounds,
                                tracked,
                                "SubSliceOutOfBounds",
                                path,
                                "SubSlice bounds may be out of range (requires 0 <= start && 0 <= len && len <= slice_len && start <= slice_len - len)",
                                "0 <= start && 0 <= len && start <= slice_len - len",
                                "subslice")) {
                            ++summary_.slice_bounds_proved;
                        }
                    }

                    SymVal out;
                    out.type = sv.type;
                    if (lenv.expr.has_value()) {
                        out.slice_len = *lenv.expr;
                    }
                    if (sv.slice_data.has_value() && startv.expr.has_value()) {
                        out.slice_data = *sv.slice_data;
                        out.slice_data_offset = sv.slice_data_offset.has_value()
                                                    ? (*sv.slice_data_offset + *startv.expr)
                                                    : *startv.expr;
                    }
                    return out;
                } else if constexpr (std::is_same_v<T, Expr::Borrow>) {
                    const SymVal* found = env.lookup(node.var_name);
                    if (found == nullptr) {
                        return SymVal{};
                    }
                    SymVal out = *found;
                    out.type = TelosType::make_ref(found->type);
                    return out;
                } else if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                    const SymVal* found = env.lookup(node.var_name);
                    if (found == nullptr) {
                        return SymVal{};
                    }
                    SymVal out = *found;
                    out.type = TelosType::make_mut_ref(found->type);
                    return out;
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (node.operand == nullptr) {
                        return SymVal{};
                    }
                    SymVal out = eval_expr(
                        *node.operand,
                        env,
                        pc,
                        extra_pc,
                        path + ".operand",
                        check_safety,
                        havoc_mut_borrows);
                    if ((out.type.kind == TypeKind::Ref || out.type.kind == TypeKind::MutRef ||
                         out.type.kind == TypeKind::Box) &&
                        out.type.elem != nullptr) {
                        out.type = *out.type.elem;
                    }
                    return out;
                } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                    if (node.operand == nullptr) {
                        return SymVal{};
                    }
                    const SymVal op = eval_expr(
                        *node.operand,
                        env,
                        pc,
                        extra_pc,
                        path + ".operand",
                        check_safety,
                        havoc_mut_borrows);
                    if (!op.expr.has_value()) {
                        return SymVal{};
                    }
                    const TypeKind src_k = op.type.kind;
                    const TypeKind dst_k = node.target_type.kind;
                    if (src_k == dst_k) {
                        return op;
                    }
                    if (dst_k == TypeKind::Bool) {
                        if (is_float_kind(src_k)) {
                            const z3::expr zero = (src_k == TypeKind::F32) ? ctx_.fpa_val(0.0f)
                                                                           : ctx_.fpa_val(0.0);
                            return SymVal{
                                node.target_type,
                                !z3::expr(ctx_, Z3_mk_fpa_eq(ctx_, *op.expr, zero))};
                        }
                        const unsigned sw = int_bit_width(src_k);
                        if (sw > 0) {
                            return SymVal{node.target_type, *op.expr != ctx_.bv_val(0, sw)};
                        }
                        return SymVal{};
                    }
                    if (src_k == TypeKind::Bool) {
                        if (is_float_kind(dst_k)) {
                            const z3::expr one = (dst_k == TypeKind::F32) ? ctx_.fpa_val(1.0f)
                                                                          : ctx_.fpa_val(1.0);
                            const z3::expr zero = (dst_k == TypeKind::F32) ? ctx_.fpa_val(0.0f)
                                                                           : ctx_.fpa_val(0.0);
                            return SymVal{node.target_type, z3::ite(*op.expr, one, zero)};
                        }
                        const unsigned dw = int_bit_width(dst_k);
                        if (dw > 0) {
                            return SymVal{
                                node.target_type,
                                z3::ite(*op.expr, ctx_.bv_val(1, dw), ctx_.bv_val(0, dw))};
                        }
                        return SymVal{};
                    }
                    const unsigned sw = int_bit_width(src_k);
                    const unsigned dw = int_bit_width(dst_k);
                    if (sw > 0 && dw > 0) {
                        if (dw == sw) {
                            return SymVal{node.target_type, *op.expr};
                        }
                        if (dw > sw) {
                            return SymVal{node.target_type,
                                          is_signed_int(src_k) ? z3::sext(*op.expr, dw - sw)
                                                               : z3::zext(*op.expr, dw - sw)};
                        }
                        return SymVal{node.target_type, op.expr->extract(dw - 1, 0)};
                    }
                    if (sw > 0 && is_float_kind(dst_k)) {
                        const z3::sort fp_sort = (dst_k == TypeKind::F32)
                                                     ? ctx_.fpa_sort(8, 24)
                                                     : ctx_.fpa_sort(11, 53);
                        const z3::expr rm = ctx_.fpa_rounding_mode();
                        const z3::expr res =
                            is_signed_int(src_k)
                                ? z3::expr(ctx_, Z3_mk_fpa_to_fp_signed(ctx_, rm, *op.expr, fp_sort))
                                : z3::expr(ctx_,
                                           Z3_mk_fpa_to_fp_unsigned(ctx_, rm, *op.expr, fp_sort));
                        return SymVal{node.target_type, res};
                    }
                    if (is_float_kind(src_k) && dw > 0) {
                        const z3::expr rtz(ctx_, Z3_mk_fpa_rtz(ctx_));
                        if (check_safety) {
                            auto fp_const = [&](double v) -> z3::expr {
                                return (src_k == TypeKind::F32)
                                           ? ctx_.fpa_val(static_cast<float>(v))
                                           : ctx_.fpa_val(v);
                            };
                            const z3::expr trunc(
                                ctx_, Z3_mk_fpa_round_to_integral(ctx_, rtz, *op.expr));
                            double lo_val = 0.0;
                            double hi_val = 0.0;
                            if (is_signed_int(dst_k)) {
                                if (dw == 32) {
                                    lo_val = -0x1p31;
                                    hi_val = 0x1p31;
                                } else {
                                    lo_val = -0x1p63;
                                    hi_val = 0x1p63;
                                }
                            } else {
                                lo_val = 0.0;
                                if (dw == 8) {
                                    hi_val = 0x1p8;
                                } else if (dw == 32) {
                                    hi_val = 0x1p32;
                                } else {
                                    hi_val = 0x1p64;
                                }
                            }
                            const z3::expr in_range =
                                z3::expr(ctx_, Z3_mk_fpa_geq(ctx_, trunc, fp_const(lo_val))) &&
                                z3::expr(ctx_, Z3_mk_fpa_lt(ctx_, trunc, fp_const(hi_val)));
                            prove_obligation(
                                pc,
                                in_range,
                                env.snapshot_visible(),
                                "FloatCastOutOfRange",
                                path,
                                "Floating-point to integer cast may overflow or convert NaN/Inf to " +
                                    type_to_string(node.target_type),
                                "finite float within target integer range [" +
                                    std::to_string(lo_val) + ", " + std::to_string(hi_val) + ")",
                                "cast<" + type_to_string(node.target_type) + ">");
                        }
                        const z3::expr res =
                            is_signed_int(dst_k)
                                ? z3::expr(ctx_, Z3_mk_fpa_to_sbv(ctx_, rtz, *op.expr, dw))
                                : z3::expr(ctx_, Z3_mk_fpa_to_ubv(ctx_, rtz, *op.expr, dw));
                        return SymVal{node.target_type, res};
                    }
                    if (is_float_kind(src_k) && is_float_kind(dst_k)) {
                        const z3::sort fp_sort = (dst_k == TypeKind::F32)
                                                     ? ctx_.fpa_sort(8, 24)
                                                     : ctx_.fpa_sort(11, 53);
                        const z3::expr rm = ctx_.fpa_rounding_mode();
                        return SymVal{
                            node.target_type,
                            z3::expr(ctx_, Z3_mk_fpa_to_fp_float(ctx_, rm, *op.expr, fp_sort))};
                    }
                    return SymVal{};
                } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                    if (node.operand == nullptr) {
                        return SymVal{};
                    }
                    const SymVal op = eval_expr(
                        *node.operand,
                        env,
                        pc,
                        extra_pc,
                        path + ".operand",
                        check_safety,
                        havoc_mut_borrows);
                    if ((op.type.kind == TypeKind::Handle && node.target_type.kind == TypeKind::U64) ||
                        (op.type.kind == TypeKind::U64 && node.target_type.kind == TypeKind::Handle)) {
                        if (op.expr.has_value()) {
                            return SymVal{node.target_type, op.expr};
                        }
                        z3::expr assump = ctx_.bool_val(true);
                        return make_fresh_sym("bitcast_h", node.target_type, &assump);
                    }
                    if (!op.expr.has_value()) {
                        return SymVal{};
                    }
                    const auto res = detail::z3_eval_bitcast_scalar(
                        ctx_,
                        op.type.kind,
                        node.target_type.kind,
                        *op.expr,
                        pc,
                        &extra_pc,
                        fresh_counter_);
                    if (!res.expr.has_value()) {
                        return SymVal{};
                    }
                    return SymVal{node.target_type, res.expr};
                } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                    SymVal val;
                    if (node.value != nullptr) {
                        val = eval_expr(
                            *node.value, env, pc, extra_pc, path + ".value", check_safety,
                            havoc_mut_borrows);
                    }
                    val.type = TelosType::make_box(node.elem_type);
                    const TelosType res_ty = TelosType::make_result(
                        TelosType::make_box(node.elem_type), TelosType{TypeKind::I32});
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res_sv = make_fresh_sym("box_new", res_ty, &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    res_sv.payloads[0] = std::move(val);
                    return res_sv;
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    if (node.len == nullptr) {
                        if (check_safety) {
                            fail_incomplete(
                                "ProofIncomplete",
                                path,
                                "Malformed BufAlloc expression missing length operand");
                        }
                        return SymVal{};
                    }
                    const SymVal lv = eval_expr(
                        *node.len, env, pc, extra_pc, path + ".len", check_safety,
                        havoc_mut_borrows);
                    std::optional<z3::expr> len_64;
                    if (lv.expr.has_value()) {
                        len_64 = (lv.type.kind == TypeKind::I32) ? z3::sext(*lv.expr, 32)
                                                                 : *lv.expr;
                        if (check_safety) {
                            std::map<std::string, SymVal> tracked = env.snapshot_visible();
                            if (!tracked.contains("len")) {
                                SymVal lsv;
                                lsv.type = TelosType{TypeKind::I64};
                                lsv.expr = *len_64;
                                tracked.emplace("len", std::move(lsv));
                            }
                            prove_obligation(
                                pc,
                                z3::sge(*len_64, ctx_.bv_val(0, 64)),
                                tracked,
                                "NegativeAllocSize",
                                path,
                                "Buffer allocation length may be negative (requires len >= 0)",
                                "len >= 0",
                                "buf_alloc");
                        }
                    } else if (check_safety) {
                        fail_incomplete(
                            "ProofIncomplete",
                            path,
                            "Cannot prove BufAlloc length non-negativity because symbolic length is unavailable");
                    }

                    const TelosType res_ty = TelosType::make_result(
                        TelosType::make_buf(node.elem_type), TelosType{TypeKind::I32});
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res_sv = make_fresh_sym("buf_alloc", res_ty, &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    if (len_64.has_value()) {
                        auto it_ok = res_sv.payloads.find(0);
                        if (it_ok != res_sv.payloads.end()) {
                            it_ok->second.slice_len = *len_64;
                        }
                    }
                    return res_sv;
                } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                    SymVal sv;
                    sv.type = TelosType::make_stack_buf(node.elem_type, node.len);
                    sv.slice_len = ctx_.bv_val(static_cast<uint64_t>(node.len), 64);
                    if (auto elem_sort = scalar_z3_sort(node.elem_type, 0); elem_sort.has_value()) {
                        if (elem_sort->is_bool()) {
                            sv.slice_data = z3::const_array(ctx_.bv_sort(64), ctx_.bool_val(false));
                        } else if (elem_sort->is_bv()) {
                            sv.slice_data = z3::const_array(
                                ctx_.bv_sort(64), ctx_.bv_val(0, elem_sort->bv_size()));
                        } else {
                            const z3::sort arr_sort = ctx_.array_sort(ctx_.bv_sort(64), *elem_sort);
                            const std::string arr_name =
                                "sb_zero_f" + std::to_string(fn_idx_) + "_" +
                                std::to_string(++fresh_counter_);
                            sv.slice_data = ctx_.constant(arr_name.c_str(), arr_sort);
                        }
                    }
                    return sv;
                } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                    if (node.cap == nullptr) {
                        if (check_safety) {
                            fail_incomplete("ProofIncomplete", path,
                                            "Malformed ArenaCreate missing cap operand");
                        }
                        return SymVal{};
                    }
                    const SymVal cv = eval_expr(
                        *node.cap, env, pc, extra_pc, path + ".cap", check_safety,
                        havoc_mut_borrows);
                    std::optional<z3::expr> cap_64;
                    if (cv.expr.has_value()) {
                        cap_64 = (cv.type.kind == TypeKind::I32) ? z3::sext(*cv.expr, 32)
                                                                 : *cv.expr;
                        if (check_safety) {
                            std::map<std::string, SymVal> tracked = env.snapshot_visible();
                            prove_obligation(
                                pc,
                                z3::sge(*cap_64, ctx_.bv_val(0, 64)),
                                tracked,
                                "NegativeAllocSize",
                                path,
                                "Arena capacity may be negative (requires cap >= 0)",
                                "cap >= 0",
                                "arena_create");
                        }
                    } else if (check_safety) {
                        fail_incomplete("ProofIncomplete", path,
                                        "Cannot prove ArenaCreate capacity non-negativity");
                    }
                    const TelosType res_ty = TelosType::make_result(
                        TelosType{TypeKind::Arena}, TelosType{TypeKind::I32});
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res_sv = make_fresh_sym("arena_create", res_ty, &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    if (auto it_ok = res_sv.payloads.find(0); it_ok != res_sv.payloads.end()) {
                        if (cap_64.has_value()) {
                            it_ok->second.arena_cap = *cap_64;
                        }
                        it_ok->second.arena_used = ctx_.bv_val(0, 64);
                    }
                    return res_sv;
                } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                    if (node.len == nullptr) {
                        if (check_safety) {
                            fail_incomplete("ProofIncomplete", path,
                                            "Malformed ArenaAlloc missing len operand");
                        }
                        return SymVal{};
                    }
                    const SymVal lv = eval_expr(
                        *node.len, env, pc, extra_pc, path + ".len", check_safety,
                        havoc_mut_borrows);
                    std::optional<z3::expr> len_64;
                    if (lv.expr.has_value()) {
                        len_64 = (lv.type.kind == TypeKind::I32) ? z3::sext(*lv.expr, 32)
                                                                 : *lv.expr;
                        if (check_safety) {
                            std::map<std::string, SymVal> tracked = env.snapshot_visible();
                            prove_obligation(
                                pc,
                                z3::sge(*len_64, ctx_.bv_val(0, 64)),
                                tracked,
                                "NegativeAllocSize",
                                path,
                                "Arena allocation length may be negative (requires len >= 0)",
                                "len >= 0",
                                "arena_alloc");
                        }
                    } else if (check_safety) {
                        fail_incomplete("ProofIncomplete", path,
                                        "Cannot prove ArenaAlloc length non-negativity");
                    }
                    if (havoc_mut_borrows) {
                        if (SymVal* asv = env.lookup_mut(node.var_name)) {
                            const std::string uname =
                                "arena_used_f" + std::to_string(fn_idx_) + "_" +
                                std::to_string(++fresh_counter_);
                            z3::expr new_used = ctx_.bv_const(uname.c_str(), 64);
                            z3::expr bound = z3::sge(new_used, ctx_.bv_val(0, 64));
                            if (asv->arena_cap.has_value()) {
                                bound = bound && z3::sle(new_used, *asv->arena_cap);
                            }
                            pc = pc && bound;
                            extra_pc = extra_pc && bound;
                            asv->arena_used = new_used;
                        }
                    }
                    const TelosType res_ty = TelosType::make_result(
                        TelosType::make_mut_slice(node.elem_type), TelosType{TypeKind::I32});
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res_sv = make_fresh_sym("arena_alloc", res_ty, &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    if (len_64.has_value()) {
                        if (auto it_ok = res_sv.payloads.find(0); it_ok != res_sv.payloads.end()) {
                            it_ok->second.slice_len = *len_64;
                        }
                    }
                    return res_sv;
                } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                     std::is_same_v<T, Expr::ArenaCap>) {
                    constexpr bool is_used = std::is_same_v<T, Expr::ArenaUsed>;
                    if (node.arena == nullptr) {
                        return SymVal{};
                    }
                    const SymVal av = eval_expr(
                        *node.arena, env, pc, extra_pc, path + ".arena", check_safety,
                        havoc_mut_borrows);
                    const auto& fld = is_used ? av.arena_used : av.arena_cap;
                    if (fld.has_value()) {
                        SymVal out;
                        out.type = TelosType{TypeKind::I64};
                        out.expr = *fld;
                        return out;
                    }
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal fresh = make_fresh_sym(
                        is_used ? "arena_used" : "arena_cap", TelosType{TypeKind::I64}, &assump);
                    if (fresh.expr.has_value()) {
                        const z3::expr nonneg = z3::sge(*fresh.expr, ctx_.bv_val(0, 64));
                        pc = pc && nonneg;
                        extra_pc = extra_pc && nonneg;
                    }
                    return fresh;
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (node.buf == nullptr) {
                        return SymVal{};
                    }
                    const SymVal bv = eval_expr(
                        *node.buf, env, pc, extra_pc, path + ".buf", check_safety,
                        havoc_mut_borrows);
                    if (bv.slice_len.has_value()) {
                        SymVal out;
                        out.type = TelosType{TypeKind::I64};
                        out.expr = *bv.slice_len;
                        return out;
                    }
                    z3::expr len_assump = ctx_.bool_val(true);
                    SymVal fresh_len = make_fresh_sym("buf_len", TelosType{TypeKind::I64}, &len_assump);
                    if (fresh_len.expr.has_value()) {
                        const z3::expr nonneg = z3::sge(*fresh_len.expr, ctx_.bv_val(0, 64));
                        pc = pc && nonneg;
                        extra_pc = extra_pc && nonneg;
                    }
                    return fresh_len;
                } else if constexpr (std::is_same_v<T, Expr::BufAsSlice> ||
                                     std::is_same_v<T, Expr::BufAsMutSlice>) {
                    const SymVal* found = env.lookup(node.var_name);
                    if (found == nullptr) {
                        return SymVal{};
                    }
                    const TelosType* unwrapped = &found->type;
                    while ((unwrapped->kind == TypeKind::Ref ||
                            unwrapped->kind == TypeKind::MutRef ||
                            unwrapped->kind == TypeKind::Own) &&
                           unwrapped->elem != nullptr) {
                        unwrapped = unwrapped->elem.get();
                    }
                    SymVal out = *found;
                    if ((unwrapped->kind == TypeKind::Buf || unwrapped->kind == TypeKind::StackBuf) &&
                        unwrapped->elem != nullptr) {
                        out.type = std::is_same_v<T, Expr::BufAsSlice>
                                       ? TelosType::make_slice(*unwrapped->elem)
                                       : TelosType::make_mut_slice(*unwrapped->elem);
                    }
                    return out;
                } else if constexpr (std::is_same_v<T, Expr::MutexNew>) {
                    SymVal iv;
                    if (node.init != nullptr) {
                        iv = eval_expr(
                            *node.init, env, pc, extra_pc, path + ".init", check_safety,
                            havoc_mut_borrows);
                    }
                    iv.type = TelosType::make_mutex(node.elem_type);
                    return iv;
                } else if constexpr (std::is_same_v<T, Expr::AtomicNew>) {
                    SymVal iv;
                    if (node.init != nullptr) {
                        iv = eval_expr(
                            *node.init, env, pc, extra_pc, path + ".init", check_safety,
                            havoc_mut_borrows);
                    }
                    iv.type = TelosType::make_atomic(node.elem_type);
                    return iv;
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    SymVal tv;
                    if (node.target != nullptr) {
                        tv = eval_expr(
                            *node.target, env, pc, extra_pc, path + ".target", check_safety,
                            havoc_mut_borrows);
                    }
                    const TelosType* unwrapped = &tv.type;
                    while ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::Own) &&
                           unwrapped->elem != nullptr) {
                        unwrapped = unwrapped->elem.get();
                    }
                    const TelosType elem_ty =
                        (unwrapped->kind == TypeKind::Atomic && unwrapped->elem != nullptr)
                            ? *unwrapped->elem
                            : TelosType{TypeKind::Void};
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res = make_fresh_sym("atomic_load", elem_ty, &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    return res;
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    SymVal tv;
                    if (node.target != nullptr) {
                        tv = eval_expr(
                            *node.target, env, pc, extra_pc, path + ".target", check_safety,
                            havoc_mut_borrows);
                    }
                    if (node.delta != nullptr) {
                        (void)eval_expr(
                            *node.delta, env, pc, extra_pc, path + ".delta", check_safety,
                            havoc_mut_borrows);
                    }
                    const TelosType* unwrapped = &tv.type;
                    while ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::Own) &&
                           unwrapped->elem != nullptr) {
                        unwrapped = unwrapped->elem.get();
                    }
                    const TelosType elem_ty =
                        (unwrapped->kind == TypeKind::Atomic && unwrapped->elem != nullptr)
                            ? *unwrapped->elem
                            : TelosType{TypeKind::Void};
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res = make_fresh_sym("atomic_fetch_add", elem_ty, &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    return res;
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    if (node.target != nullptr) {
                        (void)eval_expr(
                            *node.target, env, pc, extra_pc, path + ".target", check_safety,
                            havoc_mut_borrows);
                    }
                    if (node.expected != nullptr) {
                        (void)eval_expr(
                            *node.expected, env, pc, extra_pc, path + ".expected", check_safety,
                            havoc_mut_borrows);
                    }
                    if (node.desired != nullptr) {
                        (void)eval_expr(
                            *node.desired, env, pc, extra_pc, path + ".desired", check_safety,
                            havoc_mut_borrows);
                    }
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res = make_fresh_sym("atomic_cas", TelosType{TypeKind::Bool}, &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    return res;
                } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                    std::vector<SymVal> arg_vals;
                    arg_vals.reserve(node.args.size());
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        arg_vals.push_back(eval_expr(
                            node.args[i], env, pc, extra_pc,
                            path + ".args[" + std::to_string(i) + "]",
                            check_safety, havoc_mut_borrows));
                    }
                    const CalleeContract* callee_ptr = lookup_callee(node.callee_id);
                    if (callee_ptr == nullptr) {
                        return SymVal{};
                    }
                    const CalleeContract& callee = *callee_ptr;
                    if (cyclic_symbol_ids_.contains(callee.id) ||
                        active_contract_callees_.contains(callee.id)) {
                        skipped_cyclic_callee_ = true;
                    }
                    if (check_safety && !cyclic_symbol_ids_.contains(callee.id) &&
                        !active_contract_callees_.contains(callee.id) &&
                        !callee.requires_exprs->empty()) {
                        struct ActiveGuard {
                            std::unordered_set<std::string>& set;
                            std::string id;
                            ~ActiveGuard() { set.erase(id); }
                        };
                        active_contract_callees_.insert(callee.id);
                        ActiveGuard guard{active_contract_callees_, callee.id};

                        SymEnv callee_env;
                        callee_env.push_scope();  // Scope 0: callee module globals
                        populate_callee_globals(callee, "spawn_global_", callee_env, pc, extra_pc);
                        callee_env.push_scope();  // Scope 1: callee parameters
                        const size_t n_params = std::min(callee.params->size(), arg_vals.size());
                        for (size_t k = 0; k < n_params; ++k) {
                            callee_env.scopes.back().emplace((*callee.params)[k].name, arg_vals[k]);
                        }
                        TypeNamespaceGuard ns_guard(
                            active_type_namespace_,
                            active_import_alias_,
                            callee.owner_module,
                            callee.import_alias);
                        for (size_t k = 0; k < callee.requires_exprs->size(); ++k) {
                            z3::expr req_eval_pc = pc;
                            z3::expr req_eval_extra = ctx_.bool_val(true);
                            const SymVal req_v = eval_expr(
                                (*callee.requires_exprs)[k],
                                callee_env,
                                req_eval_pc,
                                req_eval_extra,
                                path + ".callee_requires[" + std::to_string(k) + "]",
                                /*check_safety=*/false,
                                /*havoc_mut_borrows=*/false);
                            if (req_v.expr.has_value()) {
                                prove_obligation(
                                    req_eval_pc,
                                    *req_v.expr,
                                    env.snapshot_visible(),
                                    "PreconditionNotMet",
                                    path,
                                    "Precondition[" + std::to_string(k) + "] of spawned callee '" +
                                        callee.name + "' (" + callee.id +
                                        ") is not guaranteed at spawn site",
                                    "callee precondition[" + std::to_string(k) + "] holds",
                                    callee.id);
                            } else {
                                fail_incomplete(
                                    "ProofIncomplete",
                                    path,
                                    "Failed to evaluate spawned callee precondition[" +
                                        std::to_string(k) + "] for '" + callee.name + "'");
                            }
                        }
                    }
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal handle_sv = make_fresh_sym(
                        "spawn_" + sanitize_ident(callee.id),
                        TelosType::make_thread_handle(callee.ret_type),
                        &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    return handle_sv;
                } else if constexpr (std::is_same_v<T, Expr::Join>) {
                    const SymVal* found = env.lookup(node.handle_var);
                    if (found == nullptr || found->type.kind != TypeKind::ThreadHandle ||
                        found->type.elem == nullptr ||
                        found->type.elem->kind == TypeKind::Void) {
                        return SymVal{};
                    }
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal ret = make_fresh_sym(
                        "join_" + sanitize_ident(node.handle_var), *found->type.elem, &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    assume_struct_invariants(ret, ret.type, pc, &extra_pc, path, 0);
                    return ret;
                } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                    SymVal sv;
                    if (const CalleeContract* c = lookup_callee(node.callee_id)) {
                        std::vector<TelosType> pt;
                        if (c->params) {
                            for (const auto& p : *c->params) pt.push_back(p.type);
                        }
                        sv.type = TelosType::make_fn_ptr(std::move(pt), c->ret_type, EffectBits::Pure);
                    } else {
                        sv.type = TelosType{TypeKind::FnPtr};
                    }
                    sv.fn_ptr_nonnull = ctx_.bool_val(true);
                    return sv;
                } else if constexpr (std::is_same_v<T, Expr::FnPtrNull>) {
                    SymVal sv;
                    sv.type = node.fn_ptr_type;
                    sv.fn_ptr_nonnull = ctx_.bool_val(false);
                    return sv;
                } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                    SymVal ov;
                    if (node.operand) {
                        ov = eval_expr(*node.operand, env, pc, extra_pc, path + ".operand", check_safety, havoc_mut_borrows);
                    }
                    SymVal out;
                    out.type = TelosType{TypeKind::Bool};
                    if (ov.fn_ptr_nonnull.has_value()) {
                        out.expr = !(*ov.fn_ptr_nonnull);
                    } else {
                        out.expr = ctx_.bool_const(("fnptr_isnull_" + std::to_string(++fresh_counter_)).c_str());
                    }
                    return out;
                } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                    SymVal cv;
                    if (node.callee) {
                        cv = eval_expr(*node.callee, env, pc, extra_pc, path + ".callee", check_safety, havoc_mut_borrows);
                    }
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        (void)eval_expr(node.args[i], env, pc, extra_pc,
                                        path + ".args[" + std::to_string(i) + "]",
                                        check_safety, havoc_mut_borrows);
                    }
                    if (check_safety) {
                        const z3::expr nonnull = cv.fn_ptr_nonnull.has_value()
                                                     ? *cv.fn_ptr_nonnull
                                                     : ctx_.bool_const(("fnptr_nn_" + std::to_string(++fresh_counter_)).c_str());
                        auto tracked = env.snapshot_visible();
                        (void)prove_obligation(
                            pc, nonnull, tracked, "NullFnPtrCall", path + ".callee",
                            "Indirect call target may be null (guard with fn_ptr_is_null or requires)",
                            "!fn_ptr_is_null(callee)", "call_indirect");
                    }
                    if (havoc_mut_borrows) {
                        havoc_address_taken_non_disjoint(env, pc, extra_pc);
                    }
                    if (cv.type.kind == TypeKind::FnPtr && cv.type.elem && cv.type.elem->kind != TypeKind::Void) {
                        z3::expr assump = ctx_.bool_val(true);
                        SymVal ret = make_fresh_sym("call_ind", *cv.type.elem, &assump);
                        if (!assump.is_true()) {
                            pc = pc && assump;
                            extra_pc = extra_pc && assump;
                        }
                        assume_struct_invariants(ret, ret.type, pc, &extra_pc, path, 0);
                        return ret;
                    }
                    return SymVal{};
                } else if constexpr (std::is_same_v<T, Expr::CondVarNew>) {
                    SymVal sv;
                    sv.type = TelosType::make_condvar();
                    return sv;
                } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                    if (node.condvar) (void)eval_expr(*node.condvar, env, pc, extra_pc, path + ".condvar", check_safety, havoc_mut_borrows);
                    if (node.mutex) (void)eval_expr(*node.mutex, env, pc, extra_pc, path + ".mutex", check_safety, havoc_mut_borrows);
                    if (node.timeout_ns) {
                        const SymVal tv = eval_expr(*node.timeout_ns, env, pc, extra_pc, path + ".timeout_ns", check_safety, havoc_mut_borrows);
                        if (check_safety && tv.expr.has_value() && tv.expr->is_bv() && tv.expr->get_sort().bv_size() == 64) {
                            auto tracked = env.snapshot_visible();
                            (void)prove_obligation(
                                pc, z3::sge(*tv.expr, ctx_.bv_val(0, 64)), tracked,
                                "PreconditionNotMet", path + ".timeout_ns",
                                "condvar_wait_timeout timeout_ns must be non-negative (>= 0)",
                                "timeout_ns >= 0", "condvar_wait_timeout");
                        }
                    }
                    z3::expr assump = ctx_.bool_val(true);
                    return make_fresh_sym("cv_timed", TelosType{TypeKind::Bool}, &assump);
                } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                    SymVal init_sv;
                    if (node.init) {
                        init_sv = eval_expr(*node.init, env, pc, extra_pc, path + ".init", check_safety, havoc_mut_borrows);
                    }
                    init_sv.type = TelosType::make_rwlock(node.elem_type);
                    return init_sv;
                } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                    SymVal val_sv;
                    if (node.value) {
                        val_sv = eval_expr(*node.value, env, pc, extra_pc, path + ".value", check_safety, havoc_mut_borrows);
                    }
                    val_sv.type = TelosType::make_arc(node.elem_type);
                    const TelosType res_ty = TelosType::make_result(
                        TelosType::make_arc(node.elem_type), TelosType{TypeKind::I32});
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res_sv = make_fresh_sym("arc_new", res_ty, &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    res_sv.payloads[0] = std::move(val_sv);
                    return res_sv;
                } else if constexpr (std::is_same_v<T, Expr::ArcClone>) {
                    if (!node.arc) return SymVal{};
                    return eval_expr(*node.arc, env, pc, extra_pc, path + ".arc", check_safety, havoc_mut_borrows);
                } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                    if (!node.arc) return SymVal{};
                    SymVal av = eval_expr(*node.arc, env, pc, extra_pc, path + ".arc", check_safety, havoc_mut_borrows);
                    const TelosType* u = &av.type;
                    if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                    if (u->kind == TypeKind::Arc && u->elem) {
                        av.type = TelosType::make_ref(*u->elem);
                    }
                    return av;
                } else if constexpr (std::is_same_v<T, Expr::ArcStrongCount>) {
                    if (node.arc) (void)eval_expr(*node.arc, env, pc, extra_pc, path + ".arc", check_safety, havoc_mut_borrows);
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res = make_fresh_sym("arc_sc", TelosType{TypeKind::I64}, &assump);
                    if (res.expr.has_value()) {
                        const z3::expr ge1 = z3::sge(*res.expr, ctx_.bv_val(1, 64));
                        pc = pc && ge1;
                        extra_pc = extra_pc && ge1;
                    }
                    return res;
                } else if constexpr (std::is_same_v<T, Expr::ClockMonotonicNs> ||
                                     std::is_same_v<T, Expr::ClockRealtimeNs>) {
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res = make_fresh_sym("clock_ns", TelosType{TypeKind::I64}, &assump);
                    if (res.expr.has_value()) {
                        const z3::expr nonneg = z3::sge(*res.expr, ctx_.bv_val(0, 64));
                        pc = pc && nonneg;
                        extra_pc = extra_pc && nonneg;
                    }
                    return res;
                } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                    SymVal sv;
                    sv.type = TelosType::make_vec(node.elem_type);
                    sv.slice_len = ctx_.bv_val(0, 64);
                    return sv;
                } else if constexpr (std::is_same_v<T, Expr::VecLen>) {
                    if (!node.vec) return SymVal{};
                    SymVal vv = eval_expr(*node.vec, env, pc, extra_pc, path + ".vec", check_safety, havoc_mut_borrows);
                    if (vv.slice_len.has_value()) {
                        SymVal res;
                        res.type = TelosType{TypeKind::I64};
                        res.expr = *vv.slice_len;
                        return res;
                    }
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res = make_fresh_sym("vec_len", TelosType{TypeKind::I64}, &assump);
                    if (res.expr.has_value()) {
                        const z3::expr nn = z3::sge(*res.expr, ctx_.bv_val(0, 64));
                        pc = pc && nn;
                        extra_pc = extra_pc && nn;
                    }
                    return res;
                } else if constexpr (std::is_same_v<T, Expr::VecCap>) {
                    if (node.vec) (void)eval_expr(*node.vec, env, pc, extra_pc, path + ".vec", check_safety, havoc_mut_borrows);
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res = make_fresh_sym("vec_cap", TelosType{TypeKind::I64}, &assump);
                    if (res.expr.has_value()) {
                        const z3::expr nn = z3::sge(*res.expr, ctx_.bv_val(0, 64));
                        pc = pc && nn;
                        extra_pc = extra_pc && nn;
                    }
                    return res;
                } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                    if (node.vec) {
                        (void)eval_expr(*node.vec, env, pc, extra_pc, path + ".vec", check_safety, havoc_mut_borrows);
                        if (const auto* var = std::get_if<Expr::Var>(&node.vec->node)) {
                            if (SymVal* slot = env.lookup_mut(var->name)) {
                                z3::expr nl = ctx_.bv_const(("vec_len_" + std::to_string(fresh_counter_++)).c_str(), 64);
                                const z3::expr nn = z3::sge(nl, ctx_.bv_val(0, 64));
                                pc = pc && nn;
                                extra_pc = extra_pc && nn;
                                slot->slice_len = nl;
                            }
                        }
                    }
                    if (node.value) (void)eval_expr(*node.value, env, pc, extra_pc, path + ".value", check_safety, havoc_mut_borrows);
                    z3::expr assump = ctx_.bool_val(true);
                    return make_fresh_sym("vec_push", TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32}), &assump);
                } else if constexpr (std::is_same_v<T, Expr::VecPop> || std::is_same_v<T, Expr::VecRemove>) {
                    SymVal vv;
                    if (node.vec) {
                        vv = eval_expr(*node.vec, env, pc, extra_pc, path + ".vec", check_safety, havoc_mut_borrows);
                        if (const auto* var = std::get_if<Expr::Var>(&node.vec->node)) {
                            if (SymVal* slot = env.lookup_mut(var->name)) {
                                z3::expr nl = ctx_.bv_const(("vec_len_" + std::to_string(fresh_counter_++)).c_str(), 64);
                                const z3::expr nn = z3::sge(nl, ctx_.bv_val(0, 64));
                                pc = pc && nn;
                                extra_pc = extra_pc && nn;
                                slot->slice_len = nl;
                            }
                        }
                    }
                    if constexpr (std::is_same_v<T, Expr::VecRemove>) {
                        if (node.index) (void)eval_expr(*node.index, env, pc, extra_pc, path + ".index", check_safety, havoc_mut_borrows);
                    }
                    const TelosType* u = &vv.type;
                    while ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                    TelosType elem_ty = (u->kind == TypeKind::Vec && u->elem) ? *u->elem : TelosType{TypeKind::I64};
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal popped = make_fresh_sym(
                        "vec_pop", TelosType::make_result(elem_ty, TelosType{TypeKind::I32}), &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    assume_struct_invariants(popped, popped.type, pc, &extra_pc, path, 0);
                    return popped;
                } else if constexpr (std::is_same_v<T, Expr::VecGet> || std::is_same_v<T, Expr::VecBorrow> ||
                                     std::is_same_v<T, Expr::VecBorrowMut>) {
                    if (!node.vec || !node.index) return SymVal{};
                    SymVal vv = eval_expr(*node.vec, env, pc, extra_pc, path + ".vec", check_safety, havoc_mut_borrows);
                    SymVal iv = eval_expr(*node.index, env, pc, extra_pc, path + ".index", check_safety, havoc_mut_borrows);
                    if (check_safety && vv.slice_len.has_value() && iv.expr.has_value()) {
                        const z3::expr zero = ctx_.bv_val(0, 64);
                        const z3::expr in_bounds = z3::sge(*iv.expr, zero) && z3::slt(*iv.expr, *vv.slice_len);
                        if (prove_obligation(
                                pc,
                                in_bounds,
                                env.snapshot_visible(),
                                "VecIndexBounds",
                                path,
                                "Vec index may be out of bounds (must prove 0 <= idx < vec_len)",
                                "0 <= index && index < vec_len",
                                "vec_index")) {
                            ++summary_.slice_bounds_proved;
                        }
                    }
                    const TelosType* u = &vv.type;
                    while ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                    TelosType elem_ty = (u->kind == TypeKind::Vec && u->elem) ? *u->elem : TelosType{TypeKind::I64};
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal out_sv;
                    if constexpr (std::is_same_v<T, Expr::VecGet>) {
                        out_sv = make_fresh_sym("vec_get", elem_ty, &assump);
                    } else if constexpr (std::is_same_v<T, Expr::VecBorrow>) {
                        out_sv = make_fresh_sym("vec_borrow", TelosType::make_ref(elem_ty), &assump);
                    } else {
                        out_sv = make_fresh_sym("vec_borrow_mut", TelosType::make_mut_ref(elem_ty), &assump);
                    }
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    assume_struct_invariants(out_sv, out_sv.type, pc, &extra_pc, path, 0);
                    return out_sv;
                } else if constexpr (std::is_same_v<T, Expr::VecAsSlice> || std::is_same_v<T, Expr::VecAsMutSlice>) {
                    if (!node.vec) return SymVal{};
                    SymVal vv = eval_expr(*node.vec, env, pc, extra_pc, path + ".vec", check_safety, havoc_mut_borrows);
                    const TelosType* u = &vv.type;
                    while ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                    TelosType elem_ty = (u->kind == TypeKind::Vec && u->elem) ? *u->elem : TelosType{TypeKind::U8};
                    vv.type = std::is_same_v<T, Expr::VecAsMutSlice> ? TelosType::make_mut_slice(elem_ty)
                                                                     : TelosType::make_slice(elem_ty);
                    return vv;
                } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                    SymVal val_sv;
                    if (node.value) val_sv = eval_expr(*node.value, env, pc, extra_pc, path + ".value", check_safety, havoc_mut_borrows);
                    if (node.drop_fn) (void)eval_expr(*node.drop_fn, env, pc, extra_pc, path + ".drop_fn", check_safety, havoc_mut_borrows);
                    val_sv.type = TelosType::make_arc(node.elem_type);
                    const TelosType res_ty = TelosType::make_result(TelosType::make_arc(node.elem_type), TelosType{TypeKind::I32});
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res_sv = make_fresh_sym("arc_new_drop", res_ty, &assump);
                    if (!assump.is_true()) { pc = pc && assump; extra_pc = extra_pc && assump; }
                    res_sv.payloads[0] = std::move(val_sv);
                    return res_sv;
                } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                    if (node.arc) (void)eval_expr(*node.arc, env, pc, extra_pc, path + ".arc", check_safety, havoc_mut_borrows);
                    z3::expr assump = ctx_.bool_val(true);
                    return make_fresh_sym("arc_raw", TelosType::make_handle(node.tag), &assump);
                } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> || std::is_same_v<T, Expr::ArcCloneRaw>) {
                    if (node.raw) (void)eval_expr(*node.raw, env, pc, extra_pc, path + ".raw", check_safety, havoc_mut_borrows);
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal out_sv = make_fresh_sym("arc_from_raw", TelosType::make_arc(node.elem_type), &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    assume_struct_invariants(out_sv, out_sv.type, pc, &extra_pc, path, 0);
                    return out_sv;
                } else if constexpr (std::is_same_v<T, Expr::ArcBorrowRaw>) {
                    if (node.raw) (void)eval_expr(*node.raw, env, pc, extra_pc, path + ".raw", check_safety, havoc_mut_borrows);
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal out_sv = make_fresh_sym("arc_borrow_raw", TelosType::make_ref(node.elem_type), &assump);
                    if (!assump.is_true()) {
                        pc = pc && assump;
                        extra_pc = extra_pc && assump;
                    }
                    assume_struct_invariants(out_sv, out_sv.type, pc, &extra_pc, path, 0);
                    return out_sv;
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub> || std::is_same_v<T, Expr::AtomicSwap>) {
                    SymVal tv;
                    if (node.target) tv = eval_expr(*node.target, env, pc, extra_pc, path + ".target", check_safety, havoc_mut_borrows);
                    if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                        if (node.delta) (void)eval_expr(*node.delta, env, pc, extra_pc, path + ".delta", check_safety, havoc_mut_borrows);
                    } else {
                        if (node.value) (void)eval_expr(*node.value, env, pc, extra_pc, path + ".value", check_safety, havoc_mut_borrows);
                    }
                    const TelosType* u = &tv.type;
                    if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                    TelosType et = (u->kind == TypeKind::Atomic && u->elem) ? *u->elem : TelosType{TypeKind::I64};
                    z3::expr assump = ctx_.bool_val(true);
                    return make_fresh_sym("atomic_rmw", et, &assump);
                } else if constexpr (std::is_same_v<T, Expr::HandleNull>) {
                    SymVal sv;
                    sv.type = TelosType::make_handle(node.tag);
                    sv.expr = ctx_.bv_val(0, 64);
                    return sv;
                } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                    if (!node.operand) return SymVal{};
                    SymVal op = eval_expr(*node.operand, env, pc, extra_pc, path + ".operand", check_safety, havoc_mut_borrows);
                    SymVal res;
                    res.type = TelosType{TypeKind::Bool};
                    if (op.expr.has_value()) {
                        res.expr = (*op.expr == ctx_.bv_val(0, 64));
                    } else {
                        z3::expr assump = ctx_.bool_val(true);
                        return make_fresh_sym("h_isnull", TelosType{TypeKind::Bool}, &assump);
                    }
                    return res;
                } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> || std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                    if (node.ptr) (void)eval_expr(*node.ptr, env, pc, extra_pc, path + ".ptr", check_safety, havoc_mut_borrows);
                    SymVal lv;
                    if (node.len) lv = eval_expr(*node.len, env, pc, extra_pc, path + ".len", check_safety, havoc_mut_borrows);
                    if (check_safety && lv.expr.has_value()) {
                        if (prove_obligation(
                                pc,
                                z3::sge(*lv.expr, ctx_.bv_val(0, 64)),
                                env.snapshot_visible(),
                                "RawSliceLenNonNeg",
                                path,
                                "raw_ptr_as_slice length must be provably >= 0",
                                "len >= 0",
                                "raw_ptr_as_slice")) {
                            ++summary_.slice_bounds_proved;
                        }
                    }
                    SymVal sv;
                    sv.type = std::is_same_v<T, Expr::RawPtrAsMutSlice>
                                  ? TelosType::make_mut_slice(TelosType{TypeKind::U8})
                                  : TelosType::make_slice(TelosType{TypeKind::U8});
                    if (lv.expr.has_value()) {
                        sv.slice_len = *lv.expr;
                    } else {
                        z3::expr sl = ctx_.bv_const(("raw_sl_len_" + std::to_string(fresh_counter_++)).c_str(), 64);
                        const z3::expr nn = z3::sge(sl, ctx_.bv_val(0, 64));
                        pc = pc && nn;
                        extra_pc = extra_pc && nn;
                        sv.slice_len = sl;
                    }
                    return sv;
                } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                    if (node.slice) (void)eval_expr(*node.slice, env, pc, extra_pc, path + ".slice", check_safety, havoc_mut_borrows);
                    z3::expr assump = ctx_.bool_val(true);
                    return make_fresh_sym("slice_ptr", TelosType::make_handle("RawBuf"), &assump);
                } else if constexpr (std::is_same_v<T, Expr::OsErrnoGet>) {
                    z3::expr assump = ctx_.bool_val(true);
                    return make_fresh_sym("errno", TelosType{TypeKind::I32}, &assump);
                } else if constexpr (std::is_same_v<T, Expr::CpuCount>) {
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal res = make_fresh_sym("cpus", TelosType{TypeKind::U32}, &assump);
                    if (res.expr.has_value()) {
                        const z3::expr ge1 = z3::uge(*res.expr, ctx_.bv_val(1, 32));
                        pc = pc && ge1;
                        extra_pc = extra_pc && ge1;
                    }
                    return res;
                } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                    if (node.align) (void)eval_expr(*node.align, env, pc, extra_pc, path + ".align", check_safety, havoc_mut_borrows);
                    if (node.size) (void)eval_expr(*node.size, env, pc, extra_pc, path + ".size", check_safety, havoc_mut_borrows);
                    z3::expr assump = ctx_.bool_val(true);
                    return make_fresh_sym("aligned_ptr", TelosType::make_handle("RawBuf"), &assump);
                } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                    if (node.operand) (void)eval_expr(*node.operand, env, pc, extra_pc, path + ".operand", check_safety, havoc_mut_borrows);
                    SymVal sv;
                    sv.type = TelosType::make_slice(TelosType{TypeKind::U8});
                    z3::expr sl = ctx_.bv_const(("strz_len_" + std::to_string(++fresh_counter_)).c_str(), 64);
                    const z3::expr nn = z3::sge(sl, ctx_.bv_val(0, 64));
                    pc = pc && nn;
                    extra_pc = extra_pc && nn;
                    sv.slice_len = sl;
                    return sv;
                } else if constexpr (std::is_same_v<T, Expr::SliceCmp>) {
                    if (node.a) (void)eval_expr(*node.a, env, pc, extra_pc, path + ".a", check_safety, havoc_mut_borrows);
                    if (node.b) (void)eval_expr(*node.b, env, pc, extra_pc, path + ".b", check_safety, havoc_mut_borrows);
                    z3::expr r = ctx_.bv_const(("slice_cmp_" + std::to_string(++fresh_counter_)).c_str(), 32);
                    const z3::expr rng = z3::sge(r, ctx_.bv_val(-1, 32)) && z3::sle(r, ctx_.bv_val(1, 32));
                    pc = pc && rng;
                    extra_pc = extra_pc && rng;
                    return SymVal{TelosType{TypeKind::I32}, r};
                } else if constexpr (std::is_same_v<T, Expr::SliceEq>) {
                    if (node.a) (void)eval_expr(*node.a, env, pc, extra_pc, path + ".a", check_safety, havoc_mut_borrows);
                    if (node.b) (void)eval_expr(*node.b, env, pc, extra_pc, path + ".b", check_safety, havoc_mut_borrows);
                    z3::expr r = ctx_.bool_const(("slice_eq_" + std::to_string(++fresh_counter_)).c_str());
                    return SymVal{TelosType{TypeKind::Bool}, r};
                } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                    SymVal sv;
                    if (node.slice) sv = eval_expr(*node.slice, env, pc, extra_pc, path + ".slice", check_safety, havoc_mut_borrows);
                    if (node.needle) (void)eval_expr(*node.needle, env, pc, extra_pc, path + ".needle", check_safety, havoc_mut_borrows);
                    z3::expr r = ctx_.bv_const(("find_byte_" + std::to_string(++fresh_counter_)).c_str(), 64);
                    z3::expr rng = z3::sge(r, ctx_.bv_val(-1, 64));
                    if (sv.slice_len.has_value()) {
                        rng = rng && z3::slt(r, *sv.slice_len);
                    }
                    pc = pc && rng;
                    extra_pc = extra_pc && rng;
                    return SymVal{TelosType{TypeKind::I64}, r};
                } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                    if (node.vec) (void)eval_expr(*node.vec, env, pc, extra_pc, path + ".vec", check_safety, havoc_mut_borrows);
                    if (node.additional) {
                        const SymVal av = eval_expr(*node.additional, env, pc, extra_pc, path + ".additional", check_safety, havoc_mut_borrows);
                        if (check_safety && av.expr.has_value()) {
                            (void)prove_obligation(
                                pc,
                                z3::sge(*av.expr, ctx_.bv_val(0, 64)),
                                env.snapshot_visible(),
                                "VecReserveNonNegative",
                                path + ".additional",
                                "vec_reserve additional capacity must be provably >= 0",
                                "additional >= 0",
                                "vec_reserve");
                        }
                    }
                    z3::expr assump = ctx_.bool_val(true);
                    return make_fresh_sym("vec_reserve",
                                          TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32}),
                                          &assump);
                } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                    if (node.vec) (void)eval_expr(*node.vec, env, pc, extra_pc, path + ".vec", check_safety, havoc_mut_borrows);
                    if (node.src) (void)eval_expr(*node.src, env, pc, extra_pc, path + ".src", check_safety, havoc_mut_borrows);
                    if (havoc_mut_borrows && node.vec) {
                        if (const auto* vv = std::get_if<Expr::Var>(&node.vec->node)) {
                            if (SymVal* slot = env.lookup_mut(vv->name)) {
                                z3::expr nl = ctx_.bv_const(("vec_ext_len_" + std::to_string(++fresh_counter_)).c_str(), 64);
                                const z3::expr nn = z3::sge(nl, ctx_.bv_val(0, 64));
                                pc = pc && nn;
                                extra_pc = extra_pc && nn;
                                slot->slice_len = nl;
                                if (slot->slice_data.has_value()) {
                                    slot->slice_data = ctx_.constant(
                                        ("vec_ext_data_" + std::to_string(++fresh_counter_)).c_str(),
                                        slot->slice_data->get_sort());
                                }
                            }
                        }
                    }
                    z3::expr assump = ctx_.bool_val(true);
                    return make_fresh_sym("vec_extend",
                                          TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32}),
                                          &assump);
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe> || std::is_same_v<T, Expr::SliceLoadU16>) {
                    constexpr bool is_u16 = std::is_same_v<T, Expr::SliceLoadU16>;
                    if (node.slice == nullptr || node.offset == nullptr) {
                        if (check_safety) {
                            fail_incomplete("ProofIncomplete", path, "Malformed slice load missing slice or offset");
                        }
                        return SymVal{};
                    }
                    int64_t width = 2;
                    TelosType res_ty{TypeKind::U32};
                    if constexpr (!is_u16) {
                        width = (node.target_type.kind == TypeKind::U64) ? 8 : 4;
                        res_ty = node.target_type;
                    }
                    const SymVal sv = eval_expr(*node.slice, env, pc, extra_pc, path + ".slice", check_safety, havoc_mut_borrows);
                    const SymVal ov = eval_expr(*node.offset, env, pc, extra_pc, path + ".offset", check_safety, havoc_mut_borrows);
                    if (check_safety && (!sv.slice_len.has_value() || !ov.expr.has_value())) {
                        fail_incomplete("ProofIncomplete", path, "Cannot prove slice load bounds because symbolic slice length or offset is unavailable");
                    }
                    if (ov.expr.has_value()) {
                        const z3::expr ofs_64 = (ov.type.kind == TypeKind::I32) ? z3::sext(*ov.expr, 32) : *ov.expr;
                        if (check_safety && sv.slice_len.has_value()) {
                            const z3::expr zero64 = ctx_.bv_val(0, 64);
                            const z3::expr width64 = ctx_.bv_val(width, 64);
                            const z3::expr in_bounds =
                                z3::sge(ofs_64, zero64) &&
                                z3::sle(width64, *sv.slice_len) &&
                                z3::sle(ofs_64, *sv.slice_len - width64);
                            if (prove_obligation(
                                    pc,
                                    in_bounds,
                                    env.snapshot_visible(),
                                    "SliceOutOfBounds",
                                    path,
                                    "Slice load may be out of bounds (requires 0 <= offset && offset <= slice_len - width)",
                                    width == 8 ? "0 <= offset && offset <= slice_len - 8"
                                               : (width == 4 ? "0 <= offset && offset <= slice_len - 4"
                                                             : "0 <= offset && offset <= slice_len - 2"),
                                    is_u16 ? "slice_load_u16" : "slice_load_be")) {
                                ++summary_.slice_bounds_proved;
                            }
                        }
                        if (sv.slice_data.has_value()) {
                            const z3::expr base_ofs = sv.slice_data_offset.has_value()
                                                          ? (*sv.slice_data_offset + ofs_64)
                                                          : ofs_64;
                            bool be = true;
                            if constexpr (is_u16) be = node.big_endian;
                            z3::expr acc = be ? z3::select(*sv.slice_data, base_ofs)
                                              : z3::select(*sv.slice_data, base_ofs + ctx_.bv_val(width - 1, 64));
                            if (be) {
                                for (int64_t b = 1; b < width; ++b) {
                                    acc = z3::concat(acc, z3::select(*sv.slice_data, base_ofs + ctx_.bv_val(b, 64)));
                                }
                            } else {
                                for (int64_t b = width - 2; b >= 0; --b) {
                                    acc = z3::concat(acc, z3::select(*sv.slice_data, base_ofs + ctx_.bv_val(b, 64)));
                                }
                            }
                            if constexpr (is_u16) {
                                acc = z3::zext(acc, 16);
                            }
                            return SymVal{res_ty, acc};
                        }
                    }
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal fresh = make_fresh_sym("slice_load", res_ty, &assump);
                    if constexpr (is_u16) {
                        if (fresh.expr.has_value()) {
                            const z3::expr u16_rng = z3::ule(*fresh.expr, ctx_.bv_val(65535u, 32));
                            pc = pc && u16_rng;
                            extra_pc = extra_pc && u16_rng;
                        }
                    }
                    return fresh;
                } else if constexpr (std::is_same_v<T, Expr::VarAddrMut>) {
                    address_taken_vars_.insert(node.var_name);
                    if (havoc_mut_borrows) {
                        if (SymVal* slot = env.lookup_mut(node.var_name)) {
                            z3::expr assump = ctx_.bool_val(true);
                            *slot = make_fresh_sym("var_addr_havoc", slot->type, &assump);
                            pc = pc && assump;
                            extra_pc = extra_pc && assump;
                        }
                    }
                    z3::expr ptr_assump = ctx_.bool_val(true);
                    return make_fresh_sym("var_addr_mut", TelosType::make_handle("RawBuf"), &ptr_assump);
                } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                    if (node.ptr) (void)eval_expr(*node.ptr, env, pc, extra_pc, path + ".ptr", check_safety, havoc_mut_borrows);
                    if (node.byte_offset) (void)eval_expr(*node.byte_offset, env, pc, extra_pc, path + ".byte_offset", check_safety, havoc_mut_borrows);
                    z3::expr assump = ctx_.bool_val(true);
                    return make_fresh_sym("raw_ptr_offset", TelosType::make_handle("RawBuf"), &assump);
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                    if (node.ptr) (void)eval_expr(*node.ptr, env, pc, extra_pc, path + ".ptr", check_safety, havoc_mut_borrows);
                    z3::expr assump = ctx_.bool_val(true);
                    return make_fresh_sym("raw_ptr_load_ptr", TelosType::make_handle("RawBuf"), &assump);
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                    if (node.ptr) (void)eval_expr(*node.ptr, env, pc, extra_pc, path + ".ptr", check_safety, havoc_mut_borrows);
                    z3::expr assump = ctx_.bool_val(true);
                    return make_fresh_sym("raw_ptr_load_scalar", node.value_type, &assump);
                } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                    z3::expr assump = ctx_.bool_val(true);
                    SymVal fresh = make_fresh_sym("sizeof_type", TelosType{TypeKind::U64}, &assump);
                    if (fresh.expr.has_value()) {
                        const z3::expr pos = z3::ugt(*fresh.expr, ctx_.bv_val(0, 64));
                        pc = pc && pos;
                        extra_pc = extra_pc && pos;
                    }
                    return fresh;
                } else {
                    (void)node;
                    return SymVal{};
                }
            },
            expr.node);
    }

    void verify_postconditions(const std::optional<SymVal>& ret_val,
                               const SymEnv& cur_env,
                               const z3::expr& pc,
                               const std::string& return_path) {
        if (fn_.ensures_exprs.empty()) {
            return;
        }

        SymEnv ens_env = entry_env_;
        // For mutable-borrow parameters (MutSlice<T> / MutRef<T>), postconditions observe
        // the post-body state of the mutated memory (e.g. slice_set(s, 0, 42); ensures s[0] == 42).
        const size_t param_scope_idx = entry_env_.scopes.size() - 1;
        if (cur_env.scopes.size() > param_scope_idx) {
            for (const auto& param : fn_.params) {
                if (param.type.kind == TypeKind::MutSlice || param.type.kind == TypeKind::MutRef) {
                    if (auto it = cur_env.scopes[param_scope_idx].find(param.name);
                        it != cur_env.scopes[param_scope_idx].end()) {
                        ens_env.scopes[param_scope_idx].insert_or_assign(param.name, it->second);
                    }
                }
            }
        }
        std::map<std::string, SymVal> tracked = ens_env.snapshot_visible();
        if (fn_.ret_type.kind != TypeKind::Void && ret_val.has_value()) {
            if (ens_env.scopes.back().emplace("result", *ret_val).second) {
                tracked["result"] = *ret_val;
            }
        }

        for (size_t k = 0; k < fn_.ensures_exprs.size(); ++k) {
            z3::expr ens_pc = pc;
            z3::expr ens_extra = ctx_.bool_val(true);
            const std::string e_path = fn_path_ + ".ensures[" + std::to_string(k) + "]";
            const SymVal ev = eval_expr(
                fn_.ensures_exprs[k],
                ens_env,
                ens_pc,
                ens_extra,
                e_path,
                /*check_safety=*/true,
                /*havoc_mut_borrows=*/false);
            if (ev.expr.has_value()) {
                prove_obligation(
                    ens_pc,
                    *ev.expr,
                    tracked,
                    "PostconditionNotMet",
                    return_path,
                    "Postcondition[" + std::to_string(k) + "] of function '" + fn_.name +
                        "' is not satisfied at return statement",
                    "ensures[" + std::to_string(k) + "] holds",
                    return_path);
            } else {
                fail_incomplete(
                    "ProofIncomplete",
                    e_path,
                    "Failed to construct symbolic postcondition formula for ensures[" +
                        std::to_string(k) + "]");
            }
        }
    }

    bool exec_block(const std::vector<Stmt>& stmts,
                    const std::string& base_path,
                    SymEnv& env,
                    z3::expr& pc,
                    z3::expr& extra_pc) {
        for (size_t i = 0; i < stmts.size(); ++i) {
            const std::string sp = base_path + "[" + std::to_string(i) + "]";
            if (exec_stmt(stmts[i], sp, env, pc, extra_pc)) {
                return true;
            }
        }
        return false;
    }

    bool exec_stmt(const Stmt& stmt,
                   const std::string& stmt_path,
                   SymEnv& env,
                   z3::expr& pc,
                   z3::expr& extra_pc) {
        return std::visit(
            [&](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    SymVal val;
                    if (node.init.has_value()) {
                        val = eval_expr(
                            *node.init, env, pc, extra_pc, stmt_path + ".init", /*check_safety=*/true);
                    } else {
                        z3::expr assump = ctx_.bool_val(true);
                        val = make_fresh_sym("uninit_" + sanitize_ident(node.name), node.type, &assump);
                        if (!assump.is_true()) {
                            pc = pc && assump;
                            extra_pc = extra_pc && assump;
                        }
                    }
                    env.scopes.back().insert_or_assign(node.name, std::move(val));
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    SymVal val =
                        eval_expr(node.value, env, pc, extra_pc, stmt_path + ".value", /*check_safety=*/true);
                    env.assign(node.name, std::move(val));
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                    SymVal val =
                        eval_expr(node.value, env, pc, extra_pc, stmt_path + ".value", /*check_safety=*/true);
                    if (SymVal* target = env.lookup_mut(node.var_name)) {
                        target->fields.insert_or_assign(node.field_name, std::move(val));
                        if (const StructDecl* decl = resolve_struct_decl_for_type(target->type)) {
                            if (!decl->invariants.empty()) {
                                verify_struct_invariants(
                                    *decl,
                                    *target,
                                    env,
                                    pc,
                                    stmt_path,
                                    "field_set '" + node.var_name + "." + node.field_name + "'");
                            }
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                    SymVal val =
                        eval_expr(node.value, env, pc, extra_pc, stmt_path + ".value", /*check_safety=*/true);
                    if (SymVal* target = env.lookup_mut(node.var_name)) {
                        const TelosType keep_type = target->type;
                        *target = std::move(val);
                        target->type = keep_type;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    (void)eval_expr(
                        node.expr, env, pc, extra_pc, stmt_path + ".expr", /*check_safety=*/true);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    std::optional<SymVal> ret_val;
                    if (node.value.has_value()) {
                        ret_val = eval_expr(
                            *node.value, env, pc, extra_pc, stmt_path + ".value", /*check_safety=*/true);
                    }
                    verify_postconditions(ret_val, env, pc, stmt_path);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    const SymVal cond_v =
                        eval_expr(node.cond, env, pc, extra_pc, stmt_path + ".cond", /*check_safety=*/true);
                    if (!cond_v.expr.has_value()) {
                        fail_incomplete(
                            "ProofIncomplete",
                            stmt_path + ".cond",
                            "Failed to construct symbolic boolean condition for 'if' statement");
                        return false;
                    }
                    const z3::expr c = *cond_v.expr;
                    const size_t base_scopes = env.scopes.size();

                    SymEnv then_env = env;
                    then_env.push_scope();
                    z3::expr then_pc = pc && c;
                    z3::expr then_extra = ctx_.bool_val(true);
                    const bool then_term = exec_block(
                        node.then_body, stmt_path + ".then_body", then_env, then_pc, then_extra);
                    then_env.pop_scope();

                    SymEnv else_env = env;
                    else_env.push_scope();
                    z3::expr else_pc = pc && !c;
                    z3::expr else_extra = ctx_.bool_val(true);
                    const bool else_term = exec_block(
                        node.else_body, stmt_path + ".else_body", else_env, else_pc, else_extra);
                    else_env.pop_scope();

                    if (then_term && else_term) {
                        return true;
                    }
                    if (!then_term && else_term) {
                        env = std::move(then_env);
                        pc = then_pc;
                        extra_pc = extra_pc && c;
                        if (!then_extra.is_true()) {
                            extra_pc = extra_pc && then_extra;
                        }
                        return false;
                    }
                    if (then_term && !else_term) {
                        env = std::move(else_env);
                        pc = else_pc;
                        extra_pc = extra_pc && !c;
                        if (!else_extra.is_true()) {
                            extra_pc = extra_pc && else_extra;
                        }
                        return false;
                    }

                    // Both arms fall through: merge modified outer variables recursively via ite_symval
                    for (size_t s = 0; s < base_scopes; ++s) {
                        for (auto& [name, val] : env.scopes[s]) {
                            const auto& tv = then_env.scopes[s].at(name);
                            const auto& ev = else_env.scopes[s].at(name);
                            val = ite_symval(c, tv, ev);
                        }
                    }
                    if (!then_extra.is_true() || !else_extra.is_true()) {
                        z3::expr merged_extra = z3::ite(c, then_extra, else_extra);
                        pc = pc && merged_extra;
                        extra_pc = extra_pc && merged_extra;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    const SymVal scrut = eval_expr(
                        node.scrutinee, env, pc, extra_pc, stmt_path + ".scrutinee", /*check_safety=*/true);
                    if (!scrut.tag.has_value()) {
                        fail_incomplete(
                            "ProofIncomplete",
                            stmt_path + ".scrutinee",
                            "Failed to construct symbolic discriminant tag for 'match' scrutinee");
                        return false;
                    }

                    const TelosType* scrut_ty = &scrut.type;
                    while ((scrut_ty->kind == TypeKind::Own || scrut_ty->kind == TypeKind::Ref ||
                            scrut_ty->kind == TypeKind::MutRef) &&
                           scrut_ty->elem != nullptr) {
                        scrut_ty = scrut_ty->elem.get();
                    }

                    struct ArmFallthrough {
                        z3::expr cond;
                        SymEnv env;
                        z3::expr pc;
                        z3::expr extra;
                    };
                    std::vector<ArmFallthrough> fallthroughs;
                    const size_t base_scopes = env.scopes.size();

                    for (size_t a = 0; a < node.arms.size(); ++a) {
                        const MatchArm& arm = node.arms[a];
                        int32_t v_idx = static_cast<int32_t>(a);
                        std::optional<TelosType> payload_ty;
                        if (scrut_ty->kind == TypeKind::Result) {
                            if (arm.variant_name == "Ok") {
                                v_idx = 0;
                                if (scrut_ty->elem) payload_ty = *scrut_ty->elem;
                            } else {
                                v_idx = 1;
                                if (scrut_ty->err_type) payload_ty = *scrut_ty->err_type;
                            }
                        } else if (scrut_ty->kind == TypeKind::Enum) {
                            if (const EnumDecl* decl = find_enum(scrut_ty->name)) {
                                for (size_t vi = 0; vi < decl->variants.size(); ++vi) {
                                    if (decl->variants[vi].name == arm.variant_name) {
                                        v_idx = static_cast<int32_t>(vi);
                                        payload_ty = decl->variants[vi].payload;
                                        break;
                                    }
                                }
                            }
                        }

                        const z3::expr arm_cond = (*scrut.tag == ctx_.bv_val(v_idx, 32));

                        SymEnv arm_env = env;
                        arm_env.push_scope();
                        z3::expr arm_pc = pc && arm_cond;
                        z3::expr arm_extra = ctx_.bool_val(true);

                        if (arm.bind_name.has_value()) {
                            if (auto pit = scrut.payloads.find(v_idx); pit != scrut.payloads.end()) {
                                if (payload_ty.has_value()) {
                                    assume_struct_invariants(
                                        pit->second,
                                        *payload_ty,
                                        arm_pc,
                                        &arm_extra,
                                        stmt_path + ".arms[" + std::to_string(a) + "].bind",
                                        0);
                                }
                                arm_env.scopes.back().emplace(*arm.bind_name, pit->second);
                            } else if (payload_ty.has_value()) {
                                z3::expr p_assump = ctx_.bool_val(true);
                                SymVal fresh_p = make_fresh_sym(
                                    "match_" + sanitize_ident(*arm.bind_name), *payload_ty, &p_assump);
                                if (!p_assump.is_true()) {
                                    arm_pc = arm_pc && p_assump;
                                    arm_extra = arm_extra && p_assump;
                                }
                                assume_struct_invariants(
                                    fresh_p,
                                    *payload_ty,
                                    arm_pc,
                                    &arm_extra,
                                    stmt_path + ".arms[" + std::to_string(a) + "].bind",
                                    0);
                                arm_env.scopes.back().emplace(*arm.bind_name, std::move(fresh_p));
                            }
                        }

                        const bool arm_term = exec_block(
                            arm.body,
                            stmt_path + ".arms[" + std::to_string(a) + "].body",
                            arm_env,
                            arm_pc,
                            arm_extra);
                        arm_env.pop_scope();

                        if (!arm_term) {
                            fallthroughs.push_back(ArmFallthrough{
                                arm_cond, std::move(arm_env), arm_pc, arm_extra});
                        }
                    }

                    if (fallthroughs.empty()) {
                        return true;
                    }
                    if (fallthroughs.size() == 1) {
                        env = std::move(fallthroughs[0].env);
                        pc = fallthroughs[0].pc;
                        extra_pc = extra_pc && fallthroughs[0].cond;
                        if (!fallthroughs[0].extra.is_true()) {
                            extra_pc = extra_pc && fallthroughs[0].extra;
                        }
                        return false;
                    }

                    z3::expr any_ft = fallthroughs[0].cond;
                    for (size_t i = 1; i < fallthroughs.size(); ++i) {
                        any_ft = any_ft || fallthroughs[i].cond;
                    }

                    SymEnv merged_env = fallthroughs.back().env;
                    z3::expr merged_extra = fallthroughs.back().extra;
                    for (size_t ri = fallthroughs.size() - 1; ri > 0; --ri) {
                        const size_t idx = ri - 1;
                        const z3::expr& cond = fallthroughs[idx].cond;
                        for (size_t s = 0; s < base_scopes; ++s) {
                            for (auto& [name, mval] : merged_env.scopes[s]) {
                                mval = ite_symval(
                                    cond, fallthroughs[idx].env.scopes[s].at(name), mval);
                            }
                        }
                        merged_extra = z3::ite(cond, fallthroughs[idx].extra, merged_extra);
                    }
                    env = std::move(merged_env);
                    pc = pc && any_ft && merged_extra;
                    extra_pc = extra_pc && any_ft && merged_extra;
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    return exec_while(node, stmt_path, env, pc, extra_pc);
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    const SymVal iv = eval_expr(
                        node.index, env, pc, extra_pc, stmt_path + ".index", /*check_safety=*/true);
                    const SymVal vv = eval_expr(
                        node.value, env, pc, extra_pc, stmt_path + ".value", /*check_safety=*/true);
                    SymVal* target = env.lookup_mut(node.var_name);
                    if (target == nullptr || !target->slice_len.has_value() || !iv.expr.has_value()) {
                        fail_incomplete(
                            "ProofIncomplete",
                            stmt_path,
                            "Cannot prove SliceSet bounds because symbolic slice length or index is unavailable");
                        return false;
                    }
                    const z3::expr idx_64 =
                        (iv.type.kind == TypeKind::I32) ? z3::sext(*iv.expr, 32) : *iv.expr;
                    std::map<std::string, SymVal> tracked = env.snapshot_visible();
                    if (!tracked.contains("index")) {
                        SymVal idx_sv;
                        idx_sv.type = TelosType{TypeKind::I64};
                        idx_sv.expr = idx_64;
                        tracked.emplace("index", std::move(idx_sv));
                    }
                    const z3::expr in_bounds =
                        z3::sge(idx_64, ctx_.bv_val(0, 64)) &&
                        z3::slt(idx_64, *target->slice_len);
                    if (prove_obligation(
                            pc,
                            in_bounds,
                            tracked,
                            "SliceOutOfBounds",
                            stmt_path,
                            "Slice write index may be out of bounds (requires 0 <= index && index < slice_len)",
                            "0 <= index && index < slice_len",
                            "slice_set")) {
                        ++summary_.slice_bounds_proved;
                    }
                    if (target->slice_data.has_value() && vv.expr.has_value()) {
                        target->slice_data = z3::store(*target->slice_data, idx_64, *vv.expr);
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ArenaReset>) {
                    if (SymVal* target = env.lookup_mut(node.var_name)) {
                        target->arena_used = ctx_.bv_val(0, 64);
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    const int64_t width = (node.value_type.kind == TypeKind::U64) ? 8 : 4;
                    const SymVal ov = eval_expr(
                        node.offset, env, pc, extra_pc, stmt_path + ".offset", /*check_safety=*/true);
                    const SymVal vv = eval_expr(
                        node.value, env, pc, extra_pc, stmt_path + ".value", /*check_safety=*/true);
                    SymVal* target = env.lookup_mut(node.var_name);
                    if (target == nullptr || !target->slice_len.has_value() || !ov.expr.has_value()) {
                        fail_incomplete(
                            "ProofIncomplete",
                            stmt_path,
                            "Cannot prove SliceStoreLe bounds because symbolic slice length or offset is unavailable");
                        return false;
                    }
                    const z3::expr ofs_64 =
                        (ov.type.kind == TypeKind::I32) ? z3::sext(*ov.expr, 32) : *ov.expr;
                    std::map<std::string, SymVal> tracked = env.snapshot_visible();
                    if (!tracked.contains("offset")) {
                        SymVal ofs_sv;
                        ofs_sv.type = TelosType{TypeKind::I64};
                        ofs_sv.expr = ofs_64;
                        tracked.emplace("offset", std::move(ofs_sv));
                    }
                    const z3::expr zero64 = ctx_.bv_val(0, 64);
                    const z3::expr width64 = ctx_.bv_val(width, 64);
                    const z3::expr in_bounds =
                        z3::sge(ofs_64, zero64) &&
                        z3::sle(width64, *target->slice_len) &&
                        z3::sle(ofs_64, *target->slice_len - width64);
                    if (prove_obligation(
                            pc,
                            in_bounds,
                            tracked,
                            "SliceOutOfBounds",
                            stmt_path,
                            "Slice little-endian store may be out of bounds (requires 0 <= offset && offset <= slice_len - width)",
                            width == 8
                                ? "0 <= offset && offset <= slice_len - 8"
                                : "0 <= offset && offset <= slice_len - 4",
                            width == 8 ? "slice_store_u64_le" : "slice_store_u32_le")) {
                        ++summary_.slice_bounds_proved;
                    }
                    if (target->slice_data.has_value() && vv.expr.has_value()) {
                        z3::expr arr = *target->slice_data;
                        const z3::expr base_ofs =
                            target->slice_data_offset.has_value()
                                ? (*target->slice_data_offset + ofs_64)
                                : ofs_64;
                        for (int64_t b = 0; b < width; ++b) {
                            const unsigned lo = static_cast<unsigned>(b * 8);
                            arr = z3::store(
                                arr,
                                base_ofs + ctx_.bv_val(b, 64),
                                vv.expr->extract(lo + 7, lo));
                        }
                        target->slice_data = arr;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    const SymVal dstv = eval_expr(
                        node.dst, env, pc, extra_pc, stmt_path + ".dst", /*check_safety=*/true);
                    const SymVal dst_ofsv = eval_expr(
                        node.dst_ofs, env, pc, extra_pc, stmt_path + ".dst_ofs", /*check_safety=*/true);
                    const SymVal srcv = eval_expr(
                        node.src, env, pc, extra_pc, stmt_path + ".src", /*check_safety=*/true);
                    const SymVal src_ofsv = eval_expr(
                        node.src_ofs, env, pc, extra_pc, stmt_path + ".src_ofs", /*check_safety=*/true);
                    const SymVal lenv = eval_expr(
                        node.len, env, pc, extra_pc, stmt_path + ".len", /*check_safety=*/true);
                    if (!dstv.slice_len.has_value() || !dst_ofsv.expr.has_value() ||
                        !srcv.slice_len.has_value() || !src_ofsv.expr.has_value() ||
                        !lenv.expr.has_value()) {
                        fail_incomplete(
                            "ProofIncomplete",
                            stmt_path,
                            "Cannot prove SliceCopy bounds because symbolic slice length, offset, or len is unavailable");
                        return false;
                    }
                    std::map<std::string, SymVal> tracked = env.snapshot_visible();
                    auto add_tracked = [&](const char* k, const z3::expr& e) {
                        if (!tracked.contains(k)) {
                            SymVal sv;
                            sv.type = TelosType{TypeKind::I64};
                            sv.expr = e;
                            tracked.emplace(k, std::move(sv));
                        }
                    };
                    add_tracked("dst_ofs", *dst_ofsv.expr);
                    add_tracked("src_ofs", *src_ofsv.expr);
                    add_tracked("len", *lenv.expr);
                    add_tracked("dst_len", *dstv.slice_len);
                    add_tracked("src_len", *srcv.slice_len);

                    const z3::expr zero64 = ctx_.bv_val(0, 64);
                    const z3::expr in_bounds =
                        z3::sge(*lenv.expr, zero64) &&
                        z3::sge(*dst_ofsv.expr, zero64) &&
                        z3::sle(*lenv.expr, *dstv.slice_len) &&
                        z3::sle(*dst_ofsv.expr, *dstv.slice_len - *lenv.expr) &&
                        z3::sge(*src_ofsv.expr, zero64) &&
                        z3::sle(*lenv.expr, *srcv.slice_len) &&
                        z3::sle(*src_ofsv.expr, *srcv.slice_len - *lenv.expr);
                    if (prove_obligation(
                            pc,
                            in_bounds,
                            tracked,
                            "SliceCopyOutOfBounds",
                            stmt_path,
                            "Slice copy bounds may be out of range (requires 0 <= len, 0 <= dst_ofs <= dst.len - len, and 0 <= src_ofs <= src.len - len)",
                            "0 <= len && 0 <= dst_ofs <= slice_len(dst) - len && 0 <= src_ofs <= slice_len(src) - len",
                            "slice_copy")) {
                        ++summary_.slice_bounds_proved;
                    }

                    // Havoc slice_data of the underlying mutated destination while preserving slice_len!
                    // Fail closed if the destination root variable cannot be resolved.
                    const auto dst_var_name = resolve_mut_slice_root_var(node.dst, env);
                    if (!dst_var_name.has_value()) {
                        fail_incomplete(
                            "ProofIncomplete",
                            stmt_path + ".dst",
                            "Cannot resolve root variable to havoc SliceCopy destination");
                        return false;
                    }
                    SymVal* target = env.lookup_mut(*dst_var_name);
                    if (target == nullptr) {
                        fail_incomplete(
                            "ProofIncomplete",
                            stmt_path + ".dst",
                            "Cannot locate symbolic destination variable '" + *dst_var_name +
                                "' for SliceCopy havoc");
                        return false;
                    }
                    if (target->slice_data.has_value()) {
                        const std::string arr_name =
                            "slicecopy_" + sanitize_ident(*dst_var_name) + "_f" +
                            std::to_string(fn_idx_) + "_" +
                            std::to_string(++fresh_counter_);
                        target->slice_data = ctx_.constant(
                            arr_name.c_str(), target->slice_data->get_sort());
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    (void)eval_expr(
                        node.target, env, pc, extra_pc, stmt_path + ".target", /*check_safety=*/true);
                    (void)eval_expr(
                        node.value, env, pc, extra_pc, stmt_path + ".value", /*check_safety=*/true);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    const SymVal mv = eval_expr(
                        node.mutex_expr, env, pc, extra_pc, stmt_path + ".mutex_expr",
                        /*check_safety=*/true);
                    const TelosType* unwrapped = &mv.type;
                    while ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::Own ||
                            unwrapped->kind == TypeKind::Arc) &&
                           unwrapped->elem != nullptr) {
                        unwrapped = unwrapped->elem.get();
                    }
                    const TelosType inner_ty =
                        (unwrapped->kind == TypeKind::Mutex && unwrapped->elem != nullptr)
                            ? *unwrapped->elem
                            : TelosType{TypeKind::Void};

                    // Havoc guarded inner value upon lock acquisition (concurrent threads may have
                    // mutated the mutex payload before this lock acquisition).
                    z3::expr lock_assump = ctx_.bool_val(true);
                    SymVal guard_sv =
                        make_fresh_sym("lock_" + sanitize_ident(node.guard_name), inner_ty, &lock_assump);
                    if (!lock_assump.is_true()) {
                        pc = pc && lock_assump;
                        extra_pc = extra_pc && lock_assump;
                    }
                    assume_struct_invariants(
                        guard_sv, inner_ty, pc, &extra_pc, stmt_path + ".guard", 0);
                    guard_sv.type = TelosType::make_mut_ref(inner_ty);

                    env.push_scope();
                    env.scopes.back().insert_or_assign(node.guard_name, std::move(guard_sv));
                    const bool body_term = exec_block(
                        node.body, stmt_path + ".body", env, pc, extra_pc);

                    // Propagate any guard mutations back to the mutex variable before leaving scope
                    std::string mutex_var_name;
                    if (const auto* v = std::get_if<Expr::Var>(&node.mutex_expr.node)) {
                        mutex_var_name = v->name;
                    } else if (const auto* b = std::get_if<Expr::Borrow>(&node.mutex_expr.node)) {
                        mutex_var_name = b->var_name;
                    }
                    if (!mutex_var_name.empty()) {
                        if (const auto git = env.scopes.back().find(node.guard_name);
                            git != env.scopes.back().end()) {
                            SymVal updated = git->second;
                            env.pop_scope();
                            if (SymVal* mtx_slot = env.lookup_mut(mutex_var_name)) {
                                const TelosType keep_ty = mtx_slot->type;
                                *mtx_slot = std::move(updated);
                                mtx_slot->type = keep_ty;
                            }
                            return body_term;
                        }
                    }
                    env.pop_scope();
                    return body_term;
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    (void)eval_expr(node.condvar, env, pc, extra_pc, stmt_path + ".condvar", true);
                    (void)eval_expr(node.mutex, env, pc, extra_pc, stmt_path + ".mutex", true);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                    (void)eval_expr(node.condvar, env, pc, extra_pc, stmt_path + ".condvar", true);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    constexpr bool is_write = std::is_same_v<T, Stmt::WithWriteLock>;
                    const SymVal rv = eval_expr(node.rwlock_expr, env, pc, extra_pc, stmt_path + ".rwlock_expr", true);
                    const TelosType* u = &rv.type;
                    while ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own || u->kind == TypeKind::Arc) && u->elem) {
                        u = u->elem.get();
                    }
                    const TelosType inner_ty = (u->kind == TypeKind::RwLock && u->elem)
                                                   ? *u->elem
                                                   : TelosType{TypeKind::Void};
                    z3::expr lock_assump = ctx_.bool_val(true);
                    SymVal guard_sv = make_fresh_sym("rwlock_" + sanitize_ident(node.guard_name), inner_ty, &lock_assump);
                    if (!lock_assump.is_true()) {
                        pc = pc && lock_assump;
                        extra_pc = extra_pc && lock_assump;
                    }
                    assume_struct_invariants(
                        guard_sv, inner_ty, pc, &extra_pc, stmt_path + ".guard", 0);
                    guard_sv.type = is_write ? TelosType::make_mut_ref(inner_ty) : TelosType::make_ref(inner_ty);
                    env.push_scope();
                    env.scopes.back().insert_or_assign(node.guard_name, std::move(guard_sv));
                    const bool body_term = exec_block(node.body, stmt_path + ".body", env, pc, extra_pc);
                    env.pop_scope();
                    return body_term;
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    SymVal vv = eval_expr(node.vec, env, pc, extra_pc, stmt_path + ".vec", true);
                    SymVal iv = eval_expr(node.index, env, pc, extra_pc, stmt_path + ".index", true);
                    (void)eval_expr(node.value, env, pc, extra_pc, stmt_path + ".value", true);
                    if (vv.slice_len.has_value() && iv.expr.has_value()) {
                        const z3::expr zero = ctx_.bv_val(0, 64);
                        const z3::expr in_bounds = z3::sge(*iv.expr, zero) && z3::slt(*iv.expr, *vv.slice_len);
                        if (prove_obligation(
                                pc,
                                in_bounds,
                                env.snapshot_visible(),
                                "VecSetBounds",
                                stmt_path,
                                "vec_set index may be out of bounds (must prove 0 <= idx < vec_len)",
                                "0 <= index && index < vec_len",
                                "vec_set")) {
                            ++summary_.slice_bounds_proved;
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    (void)eval_expr(node.vec, env, pc, extra_pc, stmt_path + ".vec", true);
                    if (const auto* var = std::get_if<Expr::Var>(&node.vec.node)) {
                        if (SymVal* slot = env.lookup_mut(var->name)) {
                            slot->slice_len = ctx_.bv_val(0, 64);
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                    (void)eval_expr(node.value, env, pc, extra_pc, stmt_path + ".value", true);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ThreadYield>) {
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    (void)eval_expr(node.ptr, env, pc, extra_pc, stmt_path + ".ptr", true);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    (void)eval_expr(node.dst, env, pc, extra_pc, stmt_path + ".dst", true);
                    (void)eval_expr(node.value, env, pc, extra_pc, stmt_path + ".value", true);
                    if (const auto root = resolve_mut_slice_root_var(node.dst, env); root.has_value()) {
                        if (SymVal* slot = env.lookup_mut(*root); slot != nullptr && slot->slice_data.has_value()) {
                            slot->slice_data = ctx_.constant(
                                ("slice_fill_data_" + std::to_string(++fresh_counter_)).c_str(),
                                slot->slice_data->get_sort());
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    (void)eval_expr(node.vec, env, pc, extra_pc, stmt_path + ".vec", true);
                    const SymVal nv = eval_expr(node.new_len, env, pc, extra_pc, stmt_path + ".new_len", true);
                    if (nv.expr.has_value()) {
                        (void)prove_obligation(
                            pc,
                            z3::sge(*nv.expr, ctx_.bv_val(0, 64)),
                            env.snapshot_visible(),
                            "VecTruncateNonNegative",
                            stmt_path + ".new_len",
                            "vec_truncate new_len must be provably >= 0",
                            "new_len >= 0",
                            "vec_truncate");
                    }
                    if (const auto* var = std::get_if<Expr::Var>(&node.vec.node)) {
                        if (SymVal* slot = env.lookup_mut(var->name)) {
                            z3::expr nl = ctx_.bv_const(("vec_trunc_len_" + std::to_string(++fresh_counter_)).c_str(), 64);
                            z3::expr cond = z3::sge(nl, ctx_.bv_val(0, 64));
                            if (slot->slice_len.has_value() && nv.expr.has_value()) {
                                cond = (nl == z3::ite(z3::slt(*nv.expr, *slot->slice_len), *nv.expr, *slot->slice_len));
                            }
                            pc = pc && cond;
                            extra_pc = extra_pc && cond;
                            slot->slice_len = nl;
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe> || std::is_same_v<T, Stmt::SliceStoreU16>) {
                    constexpr bool is_u16 = std::is_same_v<T, Stmt::SliceStoreU16>;
                    int64_t width = 2;
                    if constexpr (!is_u16) {
                        width = (node.value_type.kind == TypeKind::U64) ? 8 : 4;
                    }
                    const SymVal ov = eval_expr(node.offset, env, pc, extra_pc, stmt_path + ".offset", true);
                    const SymVal vv = eval_expr(node.value, env, pc, extra_pc, stmt_path + ".value", true);
                    SymVal* target = env.lookup_mut(node.var_name);
                    if (target == nullptr || !target->slice_len.has_value() || !ov.expr.has_value()) {
                        fail_incomplete("ProofIncomplete", stmt_path,
                                        "Cannot prove slice store bounds because symbolic slice length or offset is unavailable");
                        return false;
                    }
                    const z3::expr ofs_64 = (ov.type.kind == TypeKind::I32) ? z3::sext(*ov.expr, 32) : *ov.expr;
                    const z3::expr zero64 = ctx_.bv_val(0, 64);
                    const z3::expr width64 = ctx_.bv_val(width, 64);
                    const z3::expr in_bounds =
                        z3::sge(ofs_64, zero64) &&
                        z3::sle(width64, *target->slice_len) &&
                        z3::sle(ofs_64, *target->slice_len - width64);
                    if (prove_obligation(
                            pc,
                            in_bounds,
                            env.snapshot_visible(),
                            "SliceOutOfBounds",
                            stmt_path,
                            "Slice store may be out of bounds (requires 0 <= offset && offset <= slice_len - width)",
                            width == 8 ? "0 <= offset && offset <= slice_len - 8"
                                       : (width == 4 ? "0 <= offset && offset <= slice_len - 4"
                                                     : "0 <= offset && offset <= slice_len - 2"),
                            is_u16 ? "slice_store_u16" : "slice_store_be")) {
                        ++summary_.slice_bounds_proved;
                    }
                    if (target->slice_data.has_value() && vv.expr.has_value()) {
                        z3::expr arr = *target->slice_data;
                        const z3::expr base_ofs = target->slice_data_offset.has_value()
                                                      ? (*target->slice_data_offset + ofs_64)
                                                      : ofs_64;
                        bool be = true;
                        if constexpr (is_u16) be = node.big_endian;
                        for (int64_t b = 0; b < width; ++b) {
                            const int64_t byte_idx = be ? (width - 1 - b) : b;
                            const unsigned lo = static_cast<unsigned>(byte_idx * 8);
                            arr = z3::store(arr, base_ofs + ctx_.bv_val(b, 64), vv.expr->extract(lo + 7, lo));
                        }
                        target->slice_data = arr;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    const SymVal nsv = eval_expr(node.ns, env, pc, extra_pc, stmt_path + ".ns", true);
                    if (nsv.expr.has_value()) {
                        (void)prove_obligation(
                            pc,
                            z3::sge(*nsv.expr, ctx_.bv_val(0, 64)),
                            env.snapshot_visible(),
                            "ThreadSleepNonNegative",
                            stmt_path + ".ns",
                            "thread_sleep_ns duration must be provably >= 0",
                            "ns >= 0",
                            "thread_sleep_ns");
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                     std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    (void)eval_expr(node.ptr, env, pc, extra_pc, stmt_path + ".ptr", true);
                    (void)eval_expr(node.value, env, pc, extra_pc, stmt_path + ".value", true);
                    const auto ptr_var = extract_root_ptr_var(node.ptr);
                    havoc_address_taken_non_disjoint(
                        env,
                        pc,
                        extra_pc,
                        ptr_var.has_value() ? std::optional<std::string_view>(*ptr_var)
                                            : std::nullopt);
                    return false;
                } else {
                    (void)node;
                    return false;
                }
            },
            stmt.node);
    }

    bool exec_while(const Stmt::While& w,
                    const std::string& stmt_path,
                    SymEnv& env,
                    z3::expr& pc,
                    z3::expr& extra_pc) {
        // Require both loop invariants and a decreases termination measure
        bool missing_spec = false;
        if (w.invariants.empty()) {
            missing_spec = true;
            ++summary_.checks_failed;
            const std::string msg =
                "While loop requires at least one loop invariant for inductive verification";
            summary_.proof_checks.push_back(ProofCheckResult{
                stmt_path + ":MissingLoopInvariant",
                ProofCheckStatus::Counterexample,
                0,
                msg,
                "",
            });
            summary_.diagnostics.push_back(make_formal_diag(
                "MissingLoopInvariant",
                stmt_path,
                msg,
                "at least one invariant expression",
                "empty invariants"));
        }
        if (!w.decreases.has_value()) {
            missing_spec = true;
            ++summary_.checks_failed;
            const std::string msg =
                "While loop requires a 'decreases' termination variant expression";
            summary_.proof_checks.push_back(ProofCheckResult{
                stmt_path + ":MissingLoopDecreases",
                ProofCheckStatus::Counterexample,
                0,
                msg,
                "",
            });
            summary_.diagnostics.push_back(make_formal_diag(
                "MissingLoopDecreases",
                stmt_path,
                msg,
                "integer decreases expression",
                "missing decreases"));
        }

        const std::unordered_set<std::string> outer_names = env.all_names();
        std::vector<std::unordered_set<std::string>> local_scopes;
        std::set<std::string> modified_vars;
        collect_mut_borrowed_outer_vars_expr(w.cond, outer_names, local_scopes, modified_vars);
        collect_modified_outer_vars_block(w.body, outer_names, local_scopes, modified_vars);

        // Track outer vars whose slice_len could change inside the loop (Stmt::Assign or BorrowMut).
        // Pure in-place SliceSet / BufAsMutSlice mutations preserve slice_len while havocing slice_data!
        std::unordered_set<std::string> length_may_change;
        {
            std::vector<std::unordered_set<std::string>> asc;
            auto is_sh = [&](const std::string& n) {
                for (const auto& s : asc) {
                    if (s.contains(n)) return true;
                }
                return false;
            };
            auto collect_borrow_mut_expr = [&](auto& self_e, const Expr& e) -> void {
                std::visit(
                    [&](const auto& node) {
                        using E = std::decay_t<decltype(node)>;
                        if constexpr (std::is_same_v<E, Expr::BorrowMut> ||
                                      std::is_same_v<E, Expr::VarAddrMut>) {
                            if (!is_sh(node.var_name) && outer_names.contains(node.var_name)) {
                                length_may_change.insert(node.var_name);
                            }
                        } else if constexpr (std::is_same_v<E, Expr::Unary> ||
                                             std::is_same_v<E, Expr::Deref> ||
                                             std::is_same_v<E, Expr::Cast> ||
                                             std::is_same_v<E, Expr::BitCast>) {
                            if (node.operand) self_e(self_e, *node.operand);
                        } else if constexpr (std::is_same_v<E, Expr::Binary>) {
                            if (node.lhs) self_e(self_e, *node.lhs);
                            if (node.rhs) self_e(self_e, *node.rhs);
                        } else if constexpr (std::is_same_v<E, Expr::Call>) {
                            for (const auto& a : node.args) {
                                const Expr* ua = unwrap_subslice_root(&a);
                                if (ua != nullptr) {
                                    if (const auto* av = std::get_if<Expr::Var>(&ua->node)) {
                                        if (!is_sh(av->name) && outer_names.contains(av->name)) {
                                            if (const SymVal* sv = env.lookup(av->name)) {
                                                if (sv->type.kind == TypeKind::MutRef) {
                                                    modified_vars.insert(av->name);
                                                    length_may_change.insert(av->name);
                                                } else if (sv->type.kind == TypeKind::MutSlice) {
                                                    modified_vars.insert(av->name);
                                                }
                                            }
                                        }
                                    }
                                }
                                self_e(self_e, a);
                            }
                        } else if constexpr (std::is_same_v<E, Expr::Spawn>) {
                            for (const auto& a : node.args) self_e(self_e, a);
                        } else if constexpr (std::is_same_v<E, Expr::StructInit>) {
                            for (const auto& fv : node.field_values) self_e(self_e, fv);
                        } else if constexpr (std::is_same_v<E, Expr::FieldGet>) {
                            if (node.base) self_e(self_e, *node.base);
                        } else if constexpr (std::is_same_v<E, Expr::EnumInit>) {
                            if (node.payload) self_e(self_e, *node.payload);
                        } else if constexpr (std::is_same_v<E, Expr::OkExpr> ||
                                             std::is_same_v<E, Expr::ErrExpr> ||
                                             std::is_same_v<E, Expr::BoxNew>) {
                            if (node.value) self_e(self_e, *node.value);
                        } else if constexpr (std::is_same_v<E, Expr::SliceLen>) {
                            if (node.slice) self_e(self_e, *node.slice);
                        } else if constexpr (std::is_same_v<E, Expr::SliceIndex>) {
                            if (node.slice) self_e(self_e, *node.slice);
                            if (node.index) self_e(self_e, *node.index);
                        } else if constexpr (std::is_same_v<E, Expr::SliceLoadLe>) {
                            if (node.slice) self_e(self_e, *node.slice);
                            if (node.offset) self_e(self_e, *node.offset);
                        } else if constexpr (std::is_same_v<E, Expr::SubSlice>) {
                            if (node.slice) self_e(self_e, *node.slice);
                            if (node.start) self_e(self_e, *node.start);
                            if (node.len) self_e(self_e, *node.len);
                        } else if constexpr (std::is_same_v<E, Expr::BufAlloc>) {
                            if (node.len) self_e(self_e, *node.len);
                        } else if constexpr (std::is_same_v<E, Expr::BufLen>) {
                            if (node.buf) self_e(self_e, *node.buf);
                        } else if constexpr (std::is_same_v<E, Expr::MutexNew> ||
                                             std::is_same_v<E, Expr::AtomicNew>) {
                            if (node.init) self_e(self_e, *node.init);
                        } else if constexpr (std::is_same_v<E, Expr::AtomicLoad>) {
                            if (node.target) self_e(self_e, *node.target);
                        } else if constexpr (std::is_same_v<E, Expr::AtomicFetchAdd>) {
                            if (node.target) self_e(self_e, *node.target);
                            if (node.delta) self_e(self_e, *node.delta);
                        } else if constexpr (std::is_same_v<E, Expr::AtomicCas>) {
                            if (node.target) self_e(self_e, *node.target);
                            if (node.expected) self_e(self_e, *node.expected);
                            if (node.desired) self_e(self_e, *node.desired);
                        } else if constexpr (std::is_same_v<E, Expr::VecPush> ||
                                             std::is_same_v<E, Expr::VecPop> ||
                                             std::is_same_v<E, Expr::VecRemove> ||
                                             std::is_same_v<E, Expr::VecExtendSlice>) {
                            if (node.vec) {
                                if (const auto* vv = std::get_if<Expr::Var>(&node.vec->node)) {
                                    if (!is_sh(vv->name) && outer_names.contains(vv->name)) {
                                        modified_vars.insert(vv->name);
                                        length_may_change.insert(vv->name);
                                    }
                                }
                                self_e(self_e, *node.vec);
                            }
                        }
                    },
                    e.node);
            };
            auto collect_assigns = [&](auto& self, const std::vector<Stmt>& stmts) -> void {
                asc.emplace_back();
                for (const auto& s : stmts) {
                    if (const auto* let_s = std::get_if<Stmt::Let>(&s.node)) {
                        if (let_s->init.has_value()) {
                            collect_borrow_mut_expr(collect_borrow_mut_expr, *let_s->init);
                        }
                        asc.back().insert(let_s->name);
                    } else if (const auto* asg = std::get_if<Stmt::Assign>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, asg->value);
                        if (!is_sh(asg->name) && outer_names.contains(asg->name)) {
                            length_may_change.insert(asg->name);
                        }
                    } else if (const auto* fs = std::get_if<Stmt::FieldSet>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, fs->value);
                    } else if (const auto* da = std::get_if<Stmt::DerefAssign>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, da->value);
                        if (!is_sh(da->var_name) && outer_names.contains(da->var_name)) {
                            length_may_change.insert(da->var_name);
                        }
                    } else if (const auto* ss = std::get_if<Stmt::SliceSet>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, ss->index);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, ss->value);
                    } else if (const auto* ar = std::get_if<Stmt::ArenaReset>(&s.node)) {
                        if (!is_sh(ar->var_name) && outer_names.contains(ar->var_name)) {
                            modified_vars.insert(ar->var_name);
                        }
                    } else if (const auto* sl = std::get_if<Stmt::SliceStoreLe>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, sl->offset);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, sl->value);
                    } else if (const auto* sc = std::get_if<Stmt::SliceCopy>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, sc->dst);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, sc->dst_ofs);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, sc->src);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, sc->src_ofs);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, sc->len);
                    } else if (const auto* vs = std::get_if<Stmt::VecSet>(&s.node)) {
                        if (const auto* vv = std::get_if<Expr::Var>(&vs->vec.node)) {
                            if (!is_sh(vv->name) && outer_names.contains(vv->name)) {
                                modified_vars.insert(vv->name);
                            }
                        }
                        collect_borrow_mut_expr(collect_borrow_mut_expr, vs->vec);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, vs->index);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, vs->value);
                    } else if (const auto* vc = std::get_if<Stmt::VecClear>(&s.node)) {
                        if (const auto* vv = std::get_if<Expr::Var>(&vc->vec.node)) {
                            if (!is_sh(vv->name) && outer_names.contains(vv->name)) {
                                modified_vars.insert(vv->name);
                                length_may_change.insert(vv->name);
                            }
                        }
                        collect_borrow_mut_expr(collect_borrow_mut_expr, vc->vec);
                    } else if (const auto* vt = std::get_if<Stmt::VecTruncate>(&s.node)) {
                        if (const auto* vv = std::get_if<Expr::Var>(&vt->vec.node)) {
                            if (!is_sh(vv->name) && outer_names.contains(vv->name)) {
                                modified_vars.insert(vv->name);
                                length_may_change.insert(vv->name);
                            }
                        }
                        collect_borrow_mut_expr(collect_borrow_mut_expr, vt->vec);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, vt->new_len);
                    } else if (const auto* sf = std::get_if<Stmt::SliceFill>(&s.node)) {
                        if (const auto* dv = std::get_if<Expr::Var>(&sf->dst.node)) {
                            if (!is_sh(dv->name) && outer_names.contains(dv->name)) {
                                modified_vars.insert(dv->name);
                            }
                        }
                        collect_borrow_mut_expr(collect_borrow_mut_expr, sf->dst);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, sf->value);
                    } else if (const auto* sb = std::get_if<Stmt::SliceStoreBe>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, sb->offset);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, sb->value);
                    } else if (const auto* su = std::get_if<Stmt::SliceStoreU16>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, su->offset);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, su->value);
                    } else if (const auto* as = std::get_if<Stmt::AtomicStore>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, as->target);
                        collect_borrow_mut_expr(collect_borrow_mut_expr, as->value);
                    } else if (const auto* es = std::get_if<Stmt::ExprStmt>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, es->expr);
                    } else if (const auto* rs = std::get_if<Stmt::Return>(&s.node)) {
                        if (rs->value.has_value()) {
                            collect_borrow_mut_expr(collect_borrow_mut_expr, *rs->value);
                        }
                    } else if (const auto* ifs = std::get_if<Stmt::If>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, ifs->cond);
                        self(self, ifs->then_body);
                        self(self, ifs->else_body);
                    } else if (const auto* ws = std::get_if<Stmt::While>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, ws->cond);
                        self(self, ws->body);
                    } else if (const auto* ms = std::get_if<Stmt::Match>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, ms->scrutinee);
                        for (const auto& arm : ms->arms) {
                            asc.emplace_back();
                            if (arm.bind_name.has_value()) asc.back().insert(*arm.bind_name);
                            self(self, arm.body);
                            asc.pop_back();
                        }
                    } else if (const auto* wls = std::get_if<Stmt::WithLock>(&s.node)) {
                        collect_borrow_mut_expr(collect_borrow_mut_expr, wls->mutex_expr);
                        asc.emplace_back();
                        asc.back().insert(wls->guard_name);
                        self(self, wls->body);
                        asc.pop_back();
                    }
                }
                asc.pop_back();
            };
            collect_borrow_mut_expr(collect_borrow_mut_expr, w.cond);
            collect_assigns(collect_assigns, w.body);
        }

        auto havoc_loop_var = [&](SymEnv& target_env,
                                  const std::string& name,
                                  const std::string& prefix,
                                  z3::expr& target_pc,
                                  z3::expr* target_extra) {
            const SymVal* cur = target_env.lookup(name);
            if (cur == nullptr) {
                return;
            }
            const TelosType* unwrapped_ty = &cur->type;
            while ((unwrapped_ty->kind == TypeKind::Own || unwrapped_ty->kind == TypeKind::MutRef) &&
                   unwrapped_ty->elem != nullptr) {
                unwrapped_ty = unwrapped_ty->elem.get();
            }
            if ((unwrapped_ty->kind == TypeKind::MutSlice || unwrapped_ty->kind == TypeKind::Buf ||
                 unwrapped_ty->kind == TypeKind::StackBuf) &&
                !length_may_change.contains(name) && cur->slice_len.has_value()) {
                SymVal updated = *cur;
                if (updated.slice_data.has_value()) {
                    const std::string arr_name =
                        prefix + sanitize_ident(name) + "_data_f" + std::to_string(fn_idx_) + "_" +
                        std::to_string(++fresh_counter_);
                    updated.slice_data =
                        ctx_.constant(arr_name.c_str(), updated.slice_data->get_sort());
                }
                target_env.assign(name, std::move(updated));
                return;
            }
            z3::expr assump = ctx_.bool_val(true);
            SymVal fresh = make_fresh_sym(prefix + sanitize_ident(name), cur->type, &assump);
            if (!assump.is_true()) {
                target_pc = target_pc && assump;
                if (target_extra != nullptr) {
                    *target_extra = *target_extra && assump;
                }
            }
            assume_struct_invariants(
                fresh, cur->type, target_pc, target_extra, stmt_path + ".havoc." + name, 0);
            target_env.assign(name, std::move(fresh));
        };

        if (missing_spec) {
            // Havoc modified outer vars so subsequent statements stay well-typed
            for (const auto& name : modified_vars) {
                havoc_loop_var(env, name, "v_exit_", pc, &extra_pc);
            }
            return false;
        }

        const size_t loop_failed_before = summary_.checks_failed;

        // 1. Base Case: prove invariants hold upon loop entry (with safety VCs checked!)
        {
            z3::expr base_pc = pc;
            z3::expr base_extra = ctx_.bool_val(true);
            const std::map<std::string, SymVal> base_tracked = env.snapshot_visible();
            for (size_t k = 0; k < w.invariants.size(); ++k) {
                const std::string inv_path = stmt_path + ".invariants[" + std::to_string(k) + "]";
                const SymVal iv = eval_expr(
                    w.invariants[k],
                    env,
                    base_pc,
                    base_extra,
                    inv_path,
                    /*check_safety=*/true,
                    /*havoc_mut_borrows=*/false);
                if (iv.expr.has_value()) {
                    if (prove_obligation(
                            base_pc,
                            *iv.expr,
                            base_tracked,
                            "LoopInvariantInit",
                            inv_path,
                            "Loop invariant[" + std::to_string(k) + "] does not hold on loop entry",
                            "invariant[" + std::to_string(k) + "] holds initially",
                            inv_path)) {
                        base_pc = base_pc && *iv.expr;
                    }
                } else {
                    fail_incomplete(
                        "ProofIncomplete",
                        inv_path,
                        "Failed to construct symbolic formula for loop invariant[" +
                            std::to_string(k) + "] on entry");
                }
            }
        }

        // 2. Inductive Step & Termination
        {
            SymEnv loop_env = env;
            z3::expr loop_pc = pc;
            z3::expr loop_extra = ctx_.bool_val(true);
            for (const auto& name : modified_vars) {
                havoc_loop_var(loop_env, name, "v_loop_", loop_pc, nullptr);
            }

            // Assume invariants at arbitrary iteration header (safety of invariants is proved
            // inductively by Base Case + Inductive Preservation below!)
            for (size_t k = 0; k < w.invariants.size(); ++k) {
                const std::string inv_path = stmt_path + ".invariants[" + std::to_string(k) + "]";
                const SymVal iv = eval_expr(
                    w.invariants[k],
                    loop_env,
                    loop_pc,
                    loop_extra,
                    inv_path,
                    /*check_safety=*/false,
                    /*havoc_mut_borrows=*/false);
                if (iv.expr.has_value()) {
                    loop_pc = loop_pc && *iv.expr;
                } else {
                    fail_incomplete(
                        "ProofIncomplete",
                        inv_path,
                        "Failed to construct symbolic formula for loop invariant[" +
                            std::to_string(k) + "] at loop header");
                }
            }

            // Evaluate loop condition under invariant assumptions (checking safety VCs and
            // applying any BorrowMut havoc in w.cond!)
            const SymVal cond_loop = eval_expr(
                w.cond,
                loop_env,
                loop_pc,
                loop_extra,
                stmt_path + ".cond",
                /*check_safety=*/true,
                /*havoc_mut_borrows=*/true);

            z3::expr loop_body_pc =
                cond_loop.expr.has_value() ? (loop_pc && *cond_loop.expr) : loop_pc;
            if (!cond_loop.expr.has_value()) {
                fail_incomplete(
                    "ProofIncomplete",
                    stmt_path + ".cond",
                    "Failed to construct symbolic boolean formula for while condition");
            }
            z3::expr loop_body_extra = ctx_.bool_val(true);
            const std::map<std::string, SymVal> loop_head_tracked = loop_env.snapshot_visible();

            // Evaluate decreases variant before body & prove d_before >= 0
            const std::string dec_path = stmt_path + ".decreases";
            const SymVal d_before = eval_expr(
                *w.decreases,
                loop_env,
                loop_body_pc,
                loop_body_extra,
                dec_path,
                /*check_safety=*/true,
                /*havoc_mut_borrows=*/false);
            if (d_before.expr.has_value()) {
                const unsigned width = (d_before.type.kind == TypeKind::I64) ? 64u : 32u;
                const z3::expr zero = ctx_.bv_val(0, width);
                prove_obligation(
                    loop_body_pc,
                    z3::sge(*d_before.expr, zero),
                    loop_head_tracked,
                    "LoopTermination",
                    dec_path,
                    "Loop decreases expression may be negative when entering loop body",
                    "decreases >= 0",
                    dec_path);
            } else {
                fail_incomplete(
                    "ProofIncomplete",
                    dec_path,
                    "Failed to construct symbolic decreases expression before loop body");
            }

            // Execute loop body in a fresh inner lexical scope
            loop_env.push_scope();
            const bool body_terminated = exec_block(
                w.body, stmt_path + ".body", loop_env, loop_body_pc, loop_body_extra);
            loop_env.pop_scope();

            // If body can fall through to the back-edge, prove invariant preservation & strict decrease
            if (!body_terminated) {
                z3::expr after_pc = loop_body_pc;
                z3::expr after_extra = ctx_.bool_val(true);
                // Show loop-head values in witness so user sees which iteration state failed!
                for (size_t k = 0; k < w.invariants.size(); ++k) {
                    const std::string inv_path =
                        stmt_path + ".invariants[" + std::to_string(k) + "]";
                    const SymVal iv_after = eval_expr(
                        w.invariants[k],
                        loop_env,
                        after_pc,
                        after_extra,
                        inv_path,
                        /*check_safety=*/true,
                        /*havoc_mut_borrows=*/false);
                    if (iv_after.expr.has_value()) {
                        if (prove_obligation(
                                after_pc,
                                *iv_after.expr,
                                loop_head_tracked,
                                "LoopInvariantPreserved",
                                inv_path,
                                "Loop invariant[" + std::to_string(k) +
                                    "] is not preserved by the loop body",
                                "invariant[" + std::to_string(k) + "] holds after iteration",
                                inv_path)) {
                            after_pc = after_pc && *iv_after.expr;
                        }
                    } else {
                        fail_incomplete(
                            "ProofIncomplete",
                            inv_path,
                            "Failed to construct symbolic formula for loop invariant[" +
                                std::to_string(k) + "] after iteration");
                    }
                }

                const SymVal d_after = eval_expr(
                    *w.decreases,
                    loop_env,
                    after_pc,
                    after_extra,
                    dec_path,
                    /*check_safety=*/true,
                    /*havoc_mut_borrows=*/false);
                if (d_before.expr.has_value() && d_after.expr.has_value()) {
                    prove_obligation(
                        after_pc,
                        z3::slt(*d_after.expr, *d_before.expr),
                        loop_head_tracked,
                        "LoopTermination",
                        dec_path,
                        "Loop decreases expression does not strictly decrease across iteration",
                        "decreases' < decreases",
                        dec_path);
                } else if (!d_after.expr.has_value()) {
                    fail_incomplete(
                        "ProofIncomplete",
                        dec_path,
                        "Failed to construct symbolic decreases expression after loop body");
                }
            }
        }

        if (summary_.checks_failed == loop_failed_before) {
            ++summary_.loops_proved;
        }

        // 3. Post-Loop Continuation: havoc modified outer vars, assume invariants && !cond
        for (const auto& name : modified_vars) {
            havoc_loop_var(env, name, "v_exit_", pc, &extra_pc);
        }
        for (size_t k = 0; k < w.invariants.size(); ++k) {
            const std::string inv_path = stmt_path + ".invariants[" + std::to_string(k) + "]";
            const SymVal iv = eval_expr(
                w.invariants[k],
                env,
                pc,
                extra_pc,
                inv_path,
                /*check_safety=*/false,
                /*havoc_mut_borrows=*/false);
            if (iv.expr.has_value()) {
                pc = pc && *iv.expr;
                extra_pc = extra_pc && *iv.expr;
            }
        }
        const SymVal cond_exit = eval_expr(
            w.cond,
            env,
            pc,
            extra_pc,
            stmt_path + ".cond",
            /*check_safety=*/false,
            /*havoc_mut_borrows=*/true);
        if (cond_exit.expr.has_value()) {
            pc = pc && !(*cond_exit.expr);
            extra_pc = extra_pc && !(*cond_exit.expr);
        }

        return false;
    }

    void havoc_address_taken_non_disjoint(
        SymEnv& env,
        z3::expr& pc,
        z3::expr& extra_pc,
        std::optional<std::string_view> store_ptr_var = std::nullopt) {
        if (address_taken_vars_.empty() && slice_ptr_taken_vars_.empty()) {
            return;
        }
        const std::unordered_set<std::string>* ptr_disjoint = nullptr;
        if (vc_hints_ != nullptr && store_ptr_var.has_value() && ptr_disjoint_vars_ != nullptr) {
            if (const auto pit = ptr_disjoint_vars_->find(std::string(*store_ptr_var));
                pit != ptr_disjoint_vars_->end()) {
                ptr_disjoint = &pit->second;
            }
        }
        // Fail-closed when vc_hints_ == nullptr: havoc ALL address-taken variables.
        // When vc_hints_ != nullptr, skip variables proven disjoint by CSAlias + SVFG
        // (either globally in non_aliased_locals_ or specifically disjoint from store_ptr_var).
        for (const auto& vname : address_taken_vars_) {
            if (vc_hints_ != nullptr) {
                if (non_aliased_locals_ != nullptr && non_aliased_locals_->contains(vname)) {
                    continue;
                }
                if (ptr_disjoint != nullptr && ptr_disjoint->contains(vname)) {
                    continue;
                }
            }
            if (SymVal* slot = env.lookup_mut(vname)) {
                z3::expr assump = ctx_.bool_val(true);
                *slot = make_fresh_sym("alias_havoc_" + sanitize_ident(vname), slot->type, &assump);
                if (!assump.is_true()) {
                    pc = pc && assump;
                    extra_pc = extra_pc && assump;
                }
            }
        }
        // For slice/buf variables whose raw data pointer was taken via SliceAsRawPtr,
        // a raw pointer write can mutate element contents (slice_data) but not the header length.
        for (const auto& vname : slice_ptr_taken_vars_) {
            if (address_taken_vars_.contains(vname)) {
                continue;
            }
            if (vc_hints_ != nullptr) {
                if (non_aliased_locals_ != nullptr && non_aliased_locals_->contains(vname)) {
                    continue;
                }
                if (ptr_disjoint != nullptr && ptr_disjoint->contains(vname)) {
                    continue;
                }
            }
            if (SymVal* slot = env.lookup_mut(vname)) {
                if (slot->slice_data.has_value()) {
                    const std::string arr_name =
                        "alias_slice_havoc_" + sanitize_ident(vname) + "_" +
                        std::to_string(fn_idx_) + "_" + std::to_string(++fresh_counter_);
                    slot->slice_data = ctx_.constant(arr_name.c_str(), slot->slice_data->get_sort());
                }
            }
        }
    }

    const TelosModule& mod_;
    const FuncDecl& fn_;
    size_t fn_idx_;
    std::string fn_path_;
    const std::unordered_map<std::string, CalleeContract>& callees_;
    const std::unordered_set<std::string>& cyclic_symbol_ids_;
    const std::unordered_map<std::string, int>& bounded_scc_by_id_;
    int my_bounded_scc_ = -1;
    std::optional<z3::expr> entry_decreases_;
    const VcProofOptions& opts_;
    VcProofSummary& summary_;
    const ImportedSymbolTable* imports_ = nullptr;
    const GraphGateVcHints* vc_hints_ = nullptr;
    const std::unordered_set<std::string>* non_aliased_locals_ = nullptr;
    const std::unordered_map<std::string, std::unordered_set<std::string>>* ptr_disjoint_vars_ =
        nullptr;
    const std::unordered_map<std::string, const FuncDecl*>* mutual_peers_ = nullptr;
    std::unordered_set<std::string> address_taken_vars_;
    std::unordered_set<std::string> slice_ptr_taken_vars_;

    std::unordered_map<std::string, const StructDecl*> local_and_alias_structs_;
    std::unordered_map<std::string, const EnumDecl*> local_and_alias_enums_;
    std::unordered_map<std::string, const StructDecl*> canonical_structs_;
    std::unordered_map<std::string, const EnumDecl*> canonical_enums_;
    std::unordered_map<const StructDecl*, StructOwnerInfo> struct_owner_info_;
    std::unordered_set<const StructDecl*> active_struct_invariants_;
    std::string active_type_namespace_;
    std::string active_import_alias_;

    z3::context ctx_;
    z3::solver solver_;
    bool check_fn_overflow_ = false;
    bool fn_overflow_failed_ = false;
    bool fn_overflow_proved_ = false;
    bool skipped_cyclic_callee_ = false;
    SymEnv entry_env_;
    std::unordered_set<std::string> active_contract_callees_;
    uint64_t fresh_counter_ = 0;
    uint64_t next_str_handle_ = 0;
    std::unordered_map<std::string, uint64_t> str_handles_;
};

std::string serialize_module_canonical_bytes(const TelosModule& mod) {
    const auto encoded = encode_lite3(mod);
    if (encoded.ok) {
        return std::string(reinterpret_cast<const char*>(encoded.value.data()), encoded.value.size());
    }
    return encode_json(mod);
}

void append_len_prefixed(std::string& dst, std::string_view part) {
    dst.append(std::to_string(part.size()));
    dst.push_back(':');
    dst.append(part);
    dst.push_back(';');
}

// ============================================================================
// Automatic Loop-Invariant Synthesis Wiring Helpers
// ============================================================================

bool block_has_while_missing_decreases(const std::vector<Stmt>& stmts);

bool stmt_has_while_missing_decreases(const Stmt& stmt) {
    if (const auto* w = std::get_if<Stmt::While>(&stmt.node)) {
        return !w->decreases.has_value() || block_has_while_missing_decreases(w->body);
    }
    if (const auto* ifs = std::get_if<Stmt::If>(&stmt.node)) {
        return block_has_while_missing_decreases(ifs->then_body) ||
               block_has_while_missing_decreases(ifs->else_body);
    }
    if (const auto* ms = std::get_if<Stmt::Match>(&stmt.node)) {
        for (const auto& arm : ms->arms) {
            if (block_has_while_missing_decreases(arm.body)) return true;
        }
    }
    if (const auto* wl = std::get_if<Stmt::WithLock>(&stmt.node)) {
        return block_has_while_missing_decreases(wl->body);
    }
    if (const auto* wr = std::get_if<Stmt::WithReadLock>(&stmt.node)) {
        return block_has_while_missing_decreases(wr->body);
    }
    if (const auto* ww = std::get_if<Stmt::WithWriteLock>(&stmt.node)) {
        return block_has_while_missing_decreases(ww->body);
    }
    return false;
}

bool block_has_while_missing_decreases(const std::vector<Stmt>& stmts) {
    for (const auto& s : stmts) {
        if (stmt_has_while_missing_decreases(s)) return true;
    }
    return false;
}

void collect_loop_contexts_in_block(
    const TelosModule& mod,
    const FuncDecl& fn,
    const std::vector<Stmt>& stmts,
    const std::string& base_path,
    std::unordered_map<std::string, TelosType> var_types,
    std::vector<Stmt> pre_stmts,
    std::vector<Expr> pre_facts,
    const std::vector<Stmt>& outer_post_stmts,
    const VcProofOptions& opts,
    const ImportedSymbolTable* imports,
    std::vector<LoopSynthContext>& out) {
    for (size_t i = 0; i < stmts.size(); ++i) {
        const std::string sp = base_path + "[" + std::to_string(i) + "]";
        std::vector<Stmt> trailing;
        for (size_t j = i + 1; j < stmts.size(); ++j) {
            trailing.push_back(stmts[j].clone());
        }
        for (const auto& ps : outer_post_stmts) {
            trailing.push_back(ps.clone());
        }

        if (const auto* w = std::get_if<Stmt::While>(&stmts[i].node)) {
            LoopSynthContext lctx;
            lctx.fn = &fn;
            lctx.loop = w;
            lctx.loop_json_path = sp;
            lctx.var_types = var_types;
            lctx.pre_stmts.reserve(pre_stmts.size());
            for (const auto& ps : pre_stmts) lctx.pre_stmts.push_back(ps.clone());
            lctx.pre_facts.reserve(pre_facts.size());
            for (const auto& pf : pre_facts) lctx.pre_facts.push_back(pf.clone());
            lctx.post_stmts = std::move(trailing);
            lctx.mod = &mod;
            lctx.imports = imports;
            lctx.synth_timeout_ms = opts.synth_timeout_ms;
            out.push_back(std::move(lctx));

            // Also recurse into nested while loops inside w->body
            std::vector<Expr> inner_facts;
            inner_facts.reserve(pre_facts.size() + 1);
            for (const auto& pf : pre_facts) inner_facts.push_back(pf.clone());
            inner_facts.push_back(w->cond.clone());
            collect_loop_contexts_in_block(
                mod, fn, w->body, sp + ".body", var_types, {}, std::move(inner_facts),
                {}, opts, imports, out);
        } else if (const auto* ifs = std::get_if<Stmt::If>(&stmts[i].node)) {
            std::vector<Expr> then_facts;
            then_facts.reserve(pre_facts.size() + 1);
            for (const auto& pf : pre_facts) then_facts.push_back(pf.clone());
            then_facts.push_back(ifs->cond.clone());

            std::vector<Expr> else_facts;
            else_facts.reserve(pre_facts.size() + 1);
            for (const auto& pf : pre_facts) else_facts.push_back(pf.clone());
            else_facts.push_back(Expr::make_unary(UnaryOp::Not, ifs->cond.clone()));

            std::vector<Stmt> pre_copy_then;
            pre_copy_then.reserve(pre_stmts.size());
            for (const auto& ps : pre_stmts) pre_copy_then.push_back(ps.clone());
            collect_loop_contexts_in_block(
                mod, fn, ifs->then_body, sp + ".then_body", var_types,
                std::move(pre_copy_then), std::move(then_facts), trailing, opts, imports, out);

            std::vector<Stmt> pre_copy_else;
            pre_copy_else.reserve(pre_stmts.size());
            for (const auto& ps : pre_stmts) pre_copy_else.push_back(ps.clone());
            collect_loop_contexts_in_block(
                mod, fn, ifs->else_body, sp + ".else_body", var_types,
                std::move(pre_copy_else), std::move(else_facts), trailing, opts, imports, out);
        } else if (const auto* ms = std::get_if<Stmt::Match>(&stmts[i].node)) {
            for (size_t a = 0; a < ms->arms.size(); ++a) {
                std::vector<Stmt> pre_copy;
                pre_copy.reserve(pre_stmts.size());
                for (const auto& ps : pre_stmts) pre_copy.push_back(ps.clone());
                collect_loop_contexts_in_block(
                    mod, fn, ms->arms[a].body, sp + ".arms[" + std::to_string(a) + "].body",
                    var_types, std::move(pre_copy), pre_facts, trailing, opts, imports, out);
            }
        } else if (const auto* wl = std::get_if<Stmt::WithLock>(&stmts[i].node)) {
            std::vector<Stmt> pre_copy;
            pre_copy.reserve(pre_stmts.size());
            for (const auto& ps : pre_stmts) pre_copy.push_back(ps.clone());
            collect_loop_contexts_in_block(
                mod, fn, wl->body, sp + ".body", var_types,
                std::move(pre_copy), pre_facts, trailing, opts, imports, out);
        } else if (const auto* wr = std::get_if<Stmt::WithReadLock>(&stmts[i].node)) {
            std::vector<Stmt> pre_copy;
            pre_copy.reserve(pre_stmts.size());
            for (const auto& ps : pre_stmts) pre_copy.push_back(ps.clone());
            collect_loop_contexts_in_block(
                mod, fn, wr->body, sp + ".body", var_types,
                std::move(pre_copy), pre_facts, trailing, opts, imports, out);
        } else if (const auto* ww = std::get_if<Stmt::WithWriteLock>(&stmts[i].node)) {
            std::vector<Stmt> pre_copy;
            pre_copy.reserve(pre_stmts.size());
            for (const auto& ps : pre_stmts) pre_copy.push_back(ps.clone());
            collect_loop_contexts_in_block(
                mod, fn, ww->body, sp + ".body", var_types,
                std::move(pre_copy), pre_facts, trailing, opts, imports, out);
        }

        if (const auto* ls = std::get_if<Stmt::Let>(&stmts[i].node)) {
            var_types.insert_or_assign(ls->name, ls->type);
        }
        pre_stmts.push_back(stmts[i].clone());
    }
}

std::vector<LoopSynthContext> collect_loop_synth_contexts(
    const TelosModule& mod,
    const FuncDecl& fn,
    size_t fn_idx,
    const VcProofOptions& opts,
    const ImportedSymbolTable* imports) {
    std::unordered_map<std::string, TelosType> var_types;
    for (const auto& g : mod.globals) {
        var_types.insert_or_assign(g.name, g.type);
    }
    for (const auto& p : fn.params) {
        var_types.insert_or_assign(p.name, p.type);
    }
    std::vector<LoopSynthContext> out;
    const std::string body_path = "$.functions[" + std::to_string(fn_idx) + "].body";
    collect_loop_contexts_in_block(
        mod, fn, fn.body, body_path, std::move(var_types), {}, {}, {}, opts, imports, out);
    return out;
}

void splice_fn_invariants_in_block(
    std::vector<Stmt>& stmts,
    const std::string& base_path,
    const std::unordered_map<std::string, std::vector<Expr>>& invs_by_path) {
    for (size_t i = 0; i < stmts.size(); ++i) {
        const std::string sp = base_path + "[" + std::to_string(i) + "]";
        std::visit(
            [&](auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::While>) {
                    if (auto it = invs_by_path.find(sp); it != invs_by_path.end()) {
                        std::unordered_set<std::string> seen;
                        for (const auto& inv : node.invariants) {
                            seen.insert(encode_expr_sexpr(inv));
                        }
                        for (const auto& cand : it->second) {
                            const std::string sx = encode_expr_sexpr(cand);
                            if (seen.insert(sx).second) {
                                node.invariants.push_back(cand.clone());
                            }
                        }
                    }
                    splice_fn_invariants_in_block(node.body, sp + ".body", invs_by_path);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    splice_fn_invariants_in_block(node.then_body, sp + ".then_body", invs_by_path);
                    splice_fn_invariants_in_block(node.else_body, sp + ".else_body", invs_by_path);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    for (size_t a = 0; a < node.arms.size(); ++a) {
                        splice_fn_invariants_in_block(
                            node.arms[a].body,
                            sp + ".arms[" + std::to_string(a) + "].body",
                            invs_by_path);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::WithLock> ||
                                     std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    splice_fn_invariants_in_block(node.body, sp + ".body", invs_by_path);
                }
            },
            stmts[i].node);
    }
}

SynthesizedLoopInvariants make_synth_record(const std::string& fn_id,
                                            const std::string& loop_path,
                                            const std::string& engine,
                                            const std::vector<Expr>& invs) {
    SynthesizedLoopInvariants rec;
    rec.function_id = fn_id;
    rec.loop_json_path = loop_path;
    rec.engine = engine;
    rec.invariants.reserve(invs.size());
    rec.invariants_sexpr.reserve(invs.size());
    for (const auto& e : invs) {
        rec.invariants_sexpr.push_back(encode_expr_sexpr(e));
        rec.invariants.push_back(e.clone());
    }
    return rec;
}

void merge_vc_summary(VcProofSummary& dst, VcProofSummary&& src) {
    dst.checks_passed += src.checks_passed;
    dst.checks_failed += src.checks_failed;
    dst.functions_proved += src.functions_proved;
    dst.loops_proved += src.loops_proved;
    dst.slice_bounds_proved += src.slice_bounds_proved;
    for (auto& id : src.overflow_proved_fn_ids) {
        dst.overflow_proved_fn_ids.push_back(std::move(id));
    }
    for (auto& id : src.loops_proved_fn_ids) {
        dst.loops_proved_fn_ids.push_back(std::move(id));
    }
    for (auto& chk : src.proof_checks) {
        dst.proof_checks.push_back(std::move(chk));
    }
    for (auto& d : src.diagnostics) {
        dst.diagnostics.push_back(std::move(d));
    }
    for (auto& si : src.synthesized_invariants) {
        dst.synthesized_invariants.push_back(std::move(si));
    }
}

}  // namespace

std::string compute_fn_proof_key(const TelosModule& mod,
                                 const FuncDecl& fn,
                                 const VcProofOptions& opts,
                                 const ImportedSymbolTable* imports,
                                 const GraphGateVcHints* vc_hints) {
    // Build a deterministic, canonical projection capturing everything that can influence
    // fn's modular Z3 proof: fn itself (with body), all local structs/enums/globals/externs,
    // all OTHER local functions' signatures + contracts (without their bodies, so body-only edits
    // to sibling local functions preserve modular cache hits while contract changes invalidate!),
    // and sorted imports.
    TelosModule proj;
    proj.ir_version = std::max<uint32_t>(mod.ir_version, 5u);
    proj.module_name = mod.module_name;

    proj.structs = mod.structs;
    std::sort(proj.structs.begin(), proj.structs.end(),
              [](const StructDecl& a, const StructDecl& b) { return a.name < b.name; });

    proj.enums = mod.enums;
    std::sort(proj.enums.begin(), proj.enums.end(),
              [](const EnumDecl& a, const EnumDecl& b) { return a.name < b.name; });

    proj.globals = mod.globals;
    std::sort(proj.globals.begin(), proj.globals.end(),
              [](const GlobalDecl& a, const GlobalDecl& b) { return a.id < b.id; });

    proj.externs = mod.externs;
    std::sort(proj.externs.begin(), proj.externs.end(),
              [](const ExternFuncDecl& a, const ExternFuncDecl& b) { return a.id < b.id; });

    proj.imports = mod.imports;
    for (auto& imp : proj.imports) {
        std::sort(imp.symbols.begin(), imp.symbols.end());
    }
    std::sort(proj.imports.begin(), proj.imports.end(),
              [](const ImportDecl& a, const ImportDecl& b) {
                  if (a.effective_alias() != b.effective_alias()) {
                      return a.effective_alias() < b.effective_alias();
                  }
                  if (a.module_name != b.module_name) {
                      return a.module_name < b.module_name;
                  }
                  return a.symbols < b.symbols;
              });

    // Include target fn with full body, and all other local functions as contract-only stubs
    // (preserving modular isolation while remaining 100% fail-closed on local callee contracts).
    proj.functions.reserve(mod.functions.size() + 1);
    bool included_target = false;
    for (const auto& other : mod.functions) {
        if (other.id == fn.id) {
            proj.functions.push_back(fn);
            included_target = true;
        } else {
            FuncDecl stub;
            stub.id = other.id;
            stub.name = other.name;
            stub.export_c = other.export_c;
            stub.params = other.params;
            stub.ret_type = other.ret_type;
            stub.effects = other.effects;
            stub.requires_exprs = other.requires_exprs;
            stub.ensures_exprs = other.ensures_exprs;
            stub.decreases_expr = other.decreases_expr;
            stub.taint_role = other.taint_role;
            stub.typestate_op = other.typestate_op;
            stub.visibility = other.visibility;
            stub.visibility_explicit = other.visibility_explicit;
            proj.functions.push_back(std::move(stub));
        }
    }
    if (!included_target) {
        proj.functions.push_back(fn);
    }
    std::sort(proj.functions.begin(), proj.functions.end(),
              [](const FuncDecl& a, const FuncDecl& b) { return a.id < b.id; });

    std::string payload;
    payload.reserve(4096);
    append_len_prefixed(payload, "telos.proof.v3");
    append_len_prefixed(payload, kTelosVersion);
    append_len_prefixed(payload, std::to_string(mod.ir_version));
    append_len_prefixed(payload, fn.id);

    // Serialize VcProofOptions (fail-closed on any option change)
    std::string opts_str;
    opts_str += opts.check_overflow ? "ovf=1;" : "ovf=0;";
    opts_str += opts.check_all_functions_overflow ? "all_ovf=1;" : "all_ovf=0;";
    opts_str += opts.strict_tautological_ensures ? "taut=1;" : "taut=0;";
    opts_str += "timeout=" + std::to_string(opts.timeout_ms) + ";";
    opts_str += opts.auto_synth_invariants ? "auto_synth=1;" : "auto_synth=0;";
    opts_str += "synth_timeout=" + std::to_string(opts.synth_timeout_ms) + ";";
    append_len_prefixed(payload, opts_str);

    // Canonical Lite3 bytes of the target function + local context projection
    append_len_prefixed(payload, serialize_module_canonical_bytes(proj));

    // Imported module interfaces + transitive canonical type definitions (sorted, framed, fail-closed)
    if (imports != nullptr) {
        append_len_prefixed(payload, "has_imports");
        std::vector<std::tuple<std::string, std::string, std::string>> imp_pairs;
        imp_pairs.reserve(imports->modules_by_alias.size());
        for (const auto& [alias, view] : imports->modules_by_alias) {
            imp_pairs.emplace_back(alias, view.module_name, view.interface_sha256);
        }
        std::sort(imp_pairs.begin(), imp_pairs.end());
        append_len_prefixed(payload, "imp_interfaces");
        append_len_prefixed(payload, std::to_string(imp_pairs.size()));
        for (const auto& [alias, mod_name, iface_sha] : imp_pairs) {
            append_len_prefixed(payload, alias);
            append_len_prefixed(payload, mod_name);
            append_len_prefixed(payload, iface_sha);
        }

        // Also hash transitive canonical structs/enums so indirect upstream type field changes
        // invalidate downstream proofs fail-closed.
        append_len_prefixed(payload, "canon_types");
        append_len_prefixed(
            payload,
            std::to_string(imports->canonical_structs.size()) + "," +
                std::to_string(imports->canonical_enums.size()));
        if (!imports->canonical_structs.empty() || !imports->canonical_enums.empty()) {
            TelosModule canon_types_mod;
            canon_types_mod.ir_version = kMaxIrVersion;
            canon_types_mod.module_name = "__canonical_types";
            for (const auto& [ckey, sd] : imports->canonical_structs) {
                StructDecl tagged = sd;
                tagged.name = ckey;
                canon_types_mod.structs.push_back(std::move(tagged));
            }
            std::sort(canon_types_mod.structs.begin(), canon_types_mod.structs.end(),
                      [](const StructDecl& a, const StructDecl& b) { return a.name < b.name; });
            for (const auto& [ckey, ed] : imports->canonical_enums) {
                EnumDecl tagged = ed;
                tagged.name = ckey;
                canon_types_mod.enums.push_back(std::move(tagged));
            }
            std::sort(canon_types_mod.enums.begin(), canon_types_mod.enums.end(),
                      [](const EnumDecl& a, const EnumDecl& b) { return a.name < b.name; });
            append_len_prefixed(payload, serialize_module_canonical_bytes(canon_types_mod));
        }
    } else {
        append_len_prefixed(payload, "no_imports");
    }

    // GraphGate VC hints (SVFG/CSAlias non-aliased locals + mutual-recursion peer decreases)
    if (vc_hints != nullptr) {
        append_len_prefixed(payload, "has_vc_hints");
        if (const auto* nal = lookup_non_aliased_locals(vc_hints, mod.module_name, fn.id)) {
            std::vector<std::string> sorted_nal(nal->begin(), nal->end());
            std::sort(sorted_nal.begin(), sorted_nal.end());
            append_len_prefixed(payload, "non_aliased");
            append_len_prefixed(payload, std::to_string(sorted_nal.size()));
            for (const auto& v : sorted_nal) {
                append_len_prefixed(payload, v);
            }
        } else {
            append_len_prefixed(payload, "no_non_aliased");
        }
        if (const auto* pd = lookup_ptr_disjoint_vars(vc_hints, mod.module_name, fn.id)) {
            std::vector<std::pair<std::string, std::vector<std::string>>> sorted_pd;
            sorted_pd.reserve(pd->size());
            for (const auto& [pvar, dset] : *pd) {
                std::vector<std::string> dv(dset.begin(), dset.end());
                std::sort(dv.begin(), dv.end());
                sorted_pd.emplace_back(pvar, std::move(dv));
            }
            std::sort(sorted_pd.begin(), sorted_pd.end(),
                      [](const auto& a, const auto& b) { return a.first < b.first; });
            append_len_prefixed(payload, "ptr_disjoint");
            append_len_prefixed(payload, std::to_string(sorted_pd.size()));
            for (const auto& [pvar, dv] : sorted_pd) {
                append_len_prefixed(payload, pvar);
                append_len_prefixed(payload, std::to_string(dv.size()));
                for (const auto& v : dv) {
                    append_len_prefixed(payload, v);
                }
            }
        } else {
            append_len_prefixed(payload, "no_ptr_disjoint");
        }
        if (const auto* peers = lookup_mutual_peers(vc_hints, mod.module_name, fn.id)) {
            std::vector<std::pair<std::string, std::string>> sorted_peers;
            sorted_peers.reserve(peers->size());
            for (const auto& [pid, pfn] : *peers) {
                std::string dec_str =
                    (pfn != nullptr && pfn->decreases_expr.has_value())
                        ? encode_expr_sexpr(*pfn->decreases_expr)
                        : std::string{};
                sorted_peers.emplace_back(pid, std::move(dec_str));
            }
            std::sort(sorted_peers.begin(), sorted_peers.end());
            append_len_prefixed(payload, "mutual_peers");
            append_len_prefixed(payload, std::to_string(sorted_peers.size()));
            for (const auto& [pid, dec_str] : sorted_peers) {
                append_len_prefixed(payload, pid);
                append_len_prefixed(payload, dec_str);
            }
        } else {
            append_len_prefixed(payload, "no_mutual_peers");
        }
    } else {
        append_len_prefixed(payload, "no_vc_hints");
    }

    return dendron::synth::sha256_hex(std::string_view(payload));
}

VcProofSummary TelosVcProver::verify_module(const TelosModule& mod,
                                            const VcProofOptions& opts,
                                            const ImportedSymbolTable* imports,
                                            IVcProofCache* cache,
                                            size_t* cache_hits_out,
                                            size_t* cache_misses_out,
                                            const GraphGateVcHints* vc_hints) {
    VcProofSummary summary;
    size_t hits = 0;
    size_t misses = 0;

    // 1. Build callee contract lookup table (local functions + externs + imported public functions)
    const auto callees = build_callee_table(mod, imports);

    // 2. Recursion guard via unified call-graph SCC analysis (local functions + extern contracts;
    //    cross-module imports are already guaranteed acyclic by resolve_topological_order)
    const RecursionCheckResult rec = detect_recursion(mod);
    for (const auto& site : rec.cyclic_sites) {
        ++summary.checks_failed;
        const std::string msg =
            "Recursive call cycle detected involving symbol '" + site.symbol_name +
            "' (" + site.symbol_id + "); recursion is unsupported in Telos VC verification";
        summary.proof_checks.push_back(ProofCheckResult{
            site.call_path + ":RecursionUnsupported",
            ProofCheckStatus::Counterexample,
            0,
            msg,
            "",
        });
        summary.diagnostics.push_back(make_formal_diag(
            "RecursionUnsupported",
            site.call_path,
            msg,
            "acyclic call graph",
            site.symbol_id));
    }

    // 2b. Struct refinement invariant non-vacuity gate (checked once per module before function VCs)
    bool any_struct_inv_failed = false;
    {
        const FuncDecl dummy_fn;
        const size_t failed_before = summary.checks_failed;
        for (size_t i = 0; i < mod.structs.size(); ++i) {
            if (mod.structs[i].invariants.empty() || !mod.structs[i].type_params.empty()) {
                continue;
            }
            FunctionVcProver struct_prover(
                mod,
                dummy_fn,
                mod.functions.size() + i,
                callees,
                rec.cyclic_symbol_ids,
                rec.bounded_scc_by_id,
                opts,
                summary,
                imports,
                vc_hints);
            struct_prover.verify_struct_decl(i);
        }
        any_struct_inv_failed = (summary.checks_failed != failed_before);
    }

    // 3. Verify each non-cyclic function modularly (consulting optional IVcProofCache)
    bool all_fns_overflow_proved =
        opts.check_overflow && rec.cyclic_fn_indices.empty() && !any_struct_inv_failed;
    for (size_t i = 0; i < mod.functions.size(); ++i) {
        if (rec.cyclic_fn_indices.contains(i)) {
            all_fns_overflow_proved = false;
            continue;
        }

        const FuncDecl& fn = mod.functions[i];
        std::string proof_key;
        if (cache != nullptr && !any_struct_inv_failed) {
            proof_key = compute_fn_proof_key(mod, fn, opts, imports, vc_hints);
            if (const auto cached = cache->lookup(proof_key);
                cached.has_value() && cached->proved) {
                ++hits;
                summary.checks_passed += cached->vc_checks_passed;
                summary.loops_proved += cached->loops_proved;
                summary.slice_bounds_proved += cached->slice_bounds_proved;
                ++summary.functions_proved;
                if (cached->loop_proved) {
                    summary.loops_proved_fn_ids.push_back(fn.id);
                }
                if (cached->overflow_proved) {
                    summary.overflow_proved_fn_ids.push_back(fn.id);
                } else {
                    all_fns_overflow_proved = false;
                }
                summary.proof_checks.push_back(ProofCheckResult{
                    "$.functions[" + std::to_string(i) + "]:CachedProof",
                    ProofCheckStatus::Proven,
                    0,
                    "Replayed cached modular VC proof for '" + fn.name + "'",
                    "",
                });
                continue;
            }
            ++misses;
        }

        const size_t passed_before = summary.checks_passed;
        const size_t failed_before = summary.checks_failed;
        const size_t loops_before = summary.loops_proved;
        const size_t slice_before = summary.slice_bounds_proved;

        bool fn_overflow_proved = false;
        bool fn_skipped_cyclic = false;

        if (!opts.auto_synth_invariants || !fn_contains_while(fn)) {
            FunctionVcProver prover(
                mod, fn, i, callees, rec.cyclic_symbol_ids, rec.bounded_scc_by_id, opts, summary,
                imports, vc_hints);
            prover.verify();
            fn_overflow_proved = prover.overflow_proved();
            fn_skipped_cyclic = prover.skipped_cyclic_callee();
        } else {
            VcProofOptions base_opts = opts;
            base_opts.auto_synth_invariants = false;

            VcProofSummary base_summary;
            FunctionVcProver base_prover(
                mod, fn, i, callees, rec.cyclic_symbol_ids, rec.bounded_scc_by_id,
                base_opts, base_summary, imports, vc_hints);
            base_prover.verify();

            if (base_summary.checks_failed == 0 || block_has_while_missing_decreases(fn.body)) {
                fn_overflow_proved = base_prover.overflow_proved();
                fn_skipped_cyclic = base_prover.skipped_cyclic_callee();
                merge_vc_summary(summary, std::move(base_summary));
            } else {
                const std::vector<LoopSynthContext> loop_ctxs =
                    collect_loop_synth_contexts(mod, fn, i, opts, imports);
                const std::string fn_body_path = "$.functions[" + std::to_string(i) + "].body";
                bool accepted = false;

                // Tier 1: Fast Houdini Template Mining
                std::unordered_map<std::string, std::vector<Expr>> houdini_by_path;
                for (const auto& lctx : loop_ctxs) {
                    LoopSynthResult hr = InvariantSynthesizer::synthesize_houdini(lctx);
                    if (hr.ok && !hr.synthesized_invariants.empty()) {
                        houdini_by_path.emplace(
                            lctx.loop_json_path, std::move(hr.synthesized_invariants));
                    }
                }

                if (!houdini_by_path.empty()) {
                    FuncDecl houdini_fn = fn;
                    splice_fn_invariants_in_block(houdini_fn.body, fn_body_path, houdini_by_path);

                    VcProofSummary houdini_summary;
                    FunctionVcProver houdini_prover(
                        mod, houdini_fn, i, callees, rec.cyclic_symbol_ids, rec.bounded_scc_by_id,
                        base_opts, houdini_summary, imports, vc_hints);
                    houdini_prover.verify();

                    if (houdini_summary.checks_failed == 0) {
                        for (const auto& lctx : loop_ctxs) {
                            if (auto it = houdini_by_path.find(lctx.loop_json_path);
                                it != houdini_by_path.end() && !it->second.empty()) {
                                houdini_summary.synthesized_invariants.push_back(
                                    make_synth_record(fn.id, lctx.loop_json_path, "houdini", it->second));
                            }
                        }
                        fn_overflow_proved = houdini_prover.overflow_proved();
                        fn_skipped_cyclic = houdini_prover.skipped_cyclic_callee();
                        merge_vc_summary(summary, std::move(houdini_summary));
                        accepted = true;
                    }
                }

                // Tier 2: Z3 Spacer CHC Solver (Hybrid Houdini+Spacer, then Pure Spacer)
                if (!accepted) {
                    std::unordered_map<std::string, std::vector<Expr>> spacer_by_path;
                    for (const auto& lctx : loop_ctxs) {
                        LoopSynthResult sr = InvariantSynthesizer::synthesize_spacer(lctx);
                        if (sr.ok && !sr.synthesized_invariants.empty()) {
                            spacer_by_path.emplace(
                                lctx.loop_json_path, std::move(sr.synthesized_invariants));
                        }
                    }

                    // Candidate A: Hybrid (Houdini + Spacer deduplicated)
                    if (!spacer_by_path.empty() && !houdini_by_path.empty()) {
                        std::unordered_map<std::string, std::vector<Expr>> hybrid_by_path;
                        std::unordered_map<std::string, std::string> engine_by_path;
                        for (const auto& lctx : loop_ctxs) {
                            std::vector<Expr> merged;
                            std::unordered_set<std::string> seen;
                            bool used_h = false;
                            bool used_s = false;
                            if (auto hit = houdini_by_path.find(lctx.loop_json_path);
                                hit != houdini_by_path.end()) {
                                for (const auto& e : hit->second) {
                                    if (seen.insert(encode_expr_sexpr(e)).second) {
                                        merged.push_back(e.clone());
                                        used_h = true;
                                    }
                                }
                            }
                            if (auto sit = spacer_by_path.find(lctx.loop_json_path);
                                sit != spacer_by_path.end()) {
                                for (const auto& e : sit->second) {
                                    if (seen.insert(encode_expr_sexpr(e)).second) {
                                        merged.push_back(e.clone());
                                        used_s = true;
                                    }
                                }
                            }
                            if (!merged.empty()) {
                                hybrid_by_path.emplace(lctx.loop_json_path, std::move(merged));
                                engine_by_path.emplace(
                                    lctx.loop_json_path,
                                    (used_h && used_s) ? "hybrid" : (used_s ? "spacer" : "houdini"));
                            }
                        }

                        FuncDecl hybrid_fn = fn;
                        splice_fn_invariants_in_block(hybrid_fn.body, fn_body_path, hybrid_by_path);

                        VcProofSummary hybrid_summary;
                        FunctionVcProver hybrid_prover(
                            mod, hybrid_fn, i, callees, rec.cyclic_symbol_ids, rec.bounded_scc_by_id,
                            base_opts, hybrid_summary, imports, vc_hints);
                        hybrid_prover.verify();

                        if (hybrid_summary.checks_failed == 0) {
                            for (const auto& lctx : loop_ctxs) {
                                if (auto it = hybrid_by_path.find(lctx.loop_json_path);
                                    it != hybrid_by_path.end() && !it->second.empty()) {
                                    hybrid_summary.synthesized_invariants.push_back(
                                        make_synth_record(
                                            fn.id,
                                            lctx.loop_json_path,
                                            engine_by_path.at(lctx.loop_json_path),
                                            it->second));
                                }
                            }
                            fn_overflow_proved = hybrid_prover.overflow_proved();
                            fn_skipped_cyclic = hybrid_prover.skipped_cyclic_callee();
                            merge_vc_summary(summary, std::move(hybrid_summary));
                            accepted = true;
                        }
                    }

                    // Candidate B: Pure Spacer
                    if (!accepted && !spacer_by_path.empty()) {
                        FuncDecl spacer_fn = fn;
                        splice_fn_invariants_in_block(spacer_fn.body, fn_body_path, spacer_by_path);

                        VcProofSummary spacer_summary;
                        FunctionVcProver spacer_prover(
                            mod, spacer_fn, i, callees, rec.cyclic_symbol_ids, rec.bounded_scc_by_id,
                            base_opts, spacer_summary, imports, vc_hints);
                        spacer_prover.verify();

                        if (spacer_summary.checks_failed == 0) {
                            for (const auto& lctx : loop_ctxs) {
                                if (auto it = spacer_by_path.find(lctx.loop_json_path);
                                    it != spacer_by_path.end() && !it->second.empty()) {
                                    spacer_summary.synthesized_invariants.push_back(
                                        make_synth_record(fn.id, lctx.loop_json_path, "spacer", it->second));
                                }
                            }
                            fn_overflow_proved = spacer_prover.overflow_proved();
                            fn_skipped_cyclic = spacer_prover.skipped_cyclic_callee();
                            merge_vc_summary(summary, std::move(spacer_summary));
                            accepted = true;
                        }
                    }
                }

                // Fail-closed gate: reject synthesis if exact bitvector re-verification did not pass
                if (!accepted) {
                    fn_overflow_proved = base_prover.overflow_proved();
                    fn_skipped_cyclic = base_prover.skipped_cyclic_callee();
                    merge_vc_summary(summary, std::move(base_summary));
                }
            }
        }

        if (!fn_overflow_proved) {
            all_fns_overflow_proved = false;
        }

        if (cache != nullptr &&
            !any_struct_inv_failed &&
            summary.checks_failed == failed_before &&
            rec.cyclic_symbol_ids.empty() &&
            !fn_skipped_cyclic) {
            FnProofCacheEntry entry;
            entry.proved = true;
            entry.vc_checks_passed = summary.checks_passed - passed_before;
            entry.loops_proved = summary.loops_proved - loops_before;
            entry.slice_bounds_proved = summary.slice_bounds_proved - slice_before;
            entry.overflow_proved = fn_overflow_proved;
            entry.loop_proved = true;
            cache->store(proof_key, entry);
        }
    }

    if (cache_hits_out != nullptr) {
        *cache_hits_out = hits;
    }
    if (cache_misses_out != nullptr) {
        *cache_misses_out = misses;
    }

    summary.overflow_proved =
        opts.check_overflow && summary.checks_failed == 0 && all_fns_overflow_proved;

    return summary;
}

}  // namespace telos
