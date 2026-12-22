#include "telos/mutator.hpp"

#include "telos/borrow_check.hpp"
#include "telos/codec.hpp"
#include "telos/typecheck.hpp"
#include "z3_common.hpp"

#include <nlohmann/json.hpp>
#include <z3++.h>

#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <unordered_map>
#include <utility>
#include <variant>
#include <vector>

namespace telos {

namespace {

using detail::is_signed_int;
using detail::sanitize_ident;
using detail::z3_model_to_scalar_expr;
using detail::z3_scalar_const;
using detail::z3_val_to_witness_json;

// ============================================================================
// Focused S-Expr Snippet Formatter (Expression & Statement level)
// ============================================================================

void append_escaped_str(std::string& out, std::string_view s) {
    out.push_back('"');
    for (char c : s) {
        switch (c) {
            case '"':  out.append("\\\""); break;
            case '\\': out.append("\\\\"); break;
            case '\n': out.append("\\n"); break;
            case '\t': out.append("\\t"); break;
            case '\r': out.append("\\r"); break;
            case '\0': out.append("\\0"); break;
            default:   out.push_back(c); break;
        }
    }
    out.push_back('"');
}

void format_type_snippet(const TelosType& t, std::string& out, uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) {
        out.append("(...)");
        return;
    }
    switch (t.kind) {
        case TypeKind::Void:
        case TypeKind::Bool:
        case TypeKind::I32:
        case TypeKind::I64:
        case TypeKind::U8:
        case TypeKind::U32:
        case TypeKind::U64:
        case TypeKind::F32:
        case TypeKind::F64:
        case TypeKind::StrZ:
            out.append(primitive_type_to_string(t.kind));
            return;
        case TypeKind::Struct:
            out.append("(struct ");
            append_escaped_str(out, t.name);
            out.push_back(')');
            return;
        case TypeKind::Enum:
            out.append("(enum ");
            append_escaped_str(out, t.name);
            out.push_back(')');
            return;
        case TypeKind::Handle:
            out.append("(handle ");
            append_escaped_str(out, t.name);
            out.push_back(')');
            return;
        case TypeKind::Result:
            out.append("(result ");
            if (t.elem) {
                format_type_snippet(*t.elem, out, depth + 1);
            } else {
                out.append("void");
            }
            out.push_back(' ');
            if (t.err_type) {
                format_type_snippet(*t.err_type, out, depth + 1);
            } else {
                out.append("void");
            }
            out.push_back(')');
            return;
        case TypeKind::Slice:
        case TypeKind::Own:
        case TypeKind::Ref:
        case TypeKind::MutRef:
        case TypeKind::MutSlice:
        case TypeKind::Box:
        case TypeKind::Buf:
        case TypeKind::Mutex:
        case TypeKind::Atomic:
        case TypeKind::ThreadHandle:
            out.push_back('(');
            out.append(primitive_type_to_string(t.kind));
            out.push_back(' ');
            if (t.elem) {
                format_type_snippet(*t.elem, out, depth + 1);
            } else {
                out.append("void");
            }
            out.push_back(')');
            return;
    }
}

void format_expr_snippet(const Expr& expr, std::string& out, uint32_t depth = 0) {
    if (depth > kMaxIrDepth) {
        out.append("(...)");
        return;
    }
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool>) {
                out.append(node.value ? "(bool true)" : "(bool false)");
            } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                out.append("(i32 ");
                out.append(std::to_string(node.value));
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                out.append("(i64 ");
                out.append(std::to_string(node.value));
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                out.append("(str_z ");
                append_escaped_str(out, node.value);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                out.append("(var ");
                out.append(node.name);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                out.push_back('(');
                out.append(unary_op_to_string(node.op));
                out.push_back(' ');
                if (node.operand) {
                    format_expr_snippet(*node.operand, out, depth + 1);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                out.push_back('(');
                out.append(binary_op_to_string(node.op));
                out.push_back(' ');
                if (node.lhs) {
                    format_expr_snippet(*node.lhs, out, depth + 1);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(' ');
                if (node.rhs) {
                    format_expr_snippet(*node.rhs, out, depth + 1);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                out.append("(call ");
                append_escaped_str(out, node.callee_id);
                for (const auto& arg : node.args) {
                    out.push_back(' ');
                    format_expr_snippet(arg, out, depth + 1);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                out.append("(struct_init ");
                append_escaped_str(out, node.type_name);
                for (const auto& fv : node.field_values) {
                    out.push_back(' ');
                    format_expr_snippet(fv, out, depth + 1);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                out.append("(field ");
                if (node.base) {
                    format_expr_snippet(*node.base, out, depth + 1);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(' ');
                out.append(node.field_name);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                out.append("(enum_init ");
                append_escaped_str(out, node.enum_name);
                out.push_back(' ');
                append_escaped_str(out, node.variant_name);
                if (node.payload) {
                    out.push_back(' ');
                    format_expr_snippet(*node.payload, out, depth + 1);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                out.append(std::is_same_v<T, Expr::OkExpr> ? "(ok " : "(err ");
                format_type_snippet(node.ok_type, out);
                out.push_back(' ');
                format_type_snippet(node.err_type, out);
                out.push_back(' ');
                if (node.value) {
                    format_expr_snippet(*node.value, out, depth + 1);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                out.append("(slice_len ");
                if (node.slice) {
                    format_expr_snippet(*node.slice, out, depth + 1);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                out.append("(slice_index ");
                if (node.slice) {
                    format_expr_snippet(*node.slice, out, depth + 1);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(' ');
                if (node.index) {
                    format_expr_snippet(*node.index, out, depth + 1);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Borrow>) {
                out.append("(borrow ");
                out.append(node.var_name);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                out.append("(borrow_mut ");
                out.append(node.var_name);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                out.append("(deref ");
                if (node.operand) {
                    format_expr_snippet(*node.operand, out, depth + 1);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            }
        },
        expr.node);
}

std::string expr_to_sexpr(const Expr& expr) {
    std::string out;
    format_expr_snippet(expr, out);
    return out;
}

std::string return_stmt_to_sexpr(const Stmt::Return& ret) {
    std::string out = "(ret";
    if (ret.value.has_value()) {
        out.push_back(' ');
        format_expr_snippet(*ret.value, out);
    }
    out.push_back(')');
    return out;
}

// ============================================================================
// Z3 Equivalence & Distinguishing-Input Oracle (Loop-Free Scalar Functions)
// ============================================================================

bool is_scalar_equiv_kind(TypeKind k) noexcept {
    return k == TypeKind::Bool || k == TypeKind::I32 || k == TypeKind::I64 || k == TypeKind::U8;
}

bool block_has_while(const std::vector<Stmt>& stmts, uint32_t depth = 0) {
    if (depth > kMaxIrDepth) {
        return true;  // Fail closed when nesting exceeds kMaxIrDepth
    }
    for (const auto& s : stmts) {
        if (std::holds_alternative<Stmt::While>(s.node)) {
            return true;
        }
        if (const auto* if_s = std::get_if<Stmt::If>(&s.node)) {
            if (block_has_while(if_s->then_body, depth + 1) ||
                block_has_while(if_s->else_body, depth + 1)) {
                return true;
            }
        }
        if (const auto* m_s = std::get_if<Stmt::Match>(&s.node)) {
            for (const auto& arm : m_s->arms) {
                if (block_has_while(arm.body, depth + 1)) {
                    return true;
                }
            }
        }
    }
    return false;
}

enum class EquivOutcome : uint8_t {
    Equivalent,
    Distinguished,
    Unknown,
};

struct EquivOracleResult {
    EquivOutcome outcome = EquivOutcome::Unknown;
    bool has_witness = false;
    std::vector<Expr> distinguishing_args;
    std::string distinguishing_args_json;
};

struct ScalarSymVal {
    TypeKind kind = TypeKind::Void;
    std::optional<z3::expr> expr;
};

struct ScalarSymEnv {
    std::vector<std::unordered_map<std::string, ScalarSymVal>> scopes;

    void push_scope() { scopes.emplace_back(); }
    void pop_scope() { scopes.pop_back(); }

    const ScalarSymVal* lookup(const std::string& name) const {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) {
                return &found->second;
            }
        }
        return nullptr;
    }

    ScalarSymVal* lookup_mut(const std::string& name) {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) {
                return &found->second;
            }
        }
        return nullptr;
    }
};

class ScalarEquivEvaluator {
public:
    explicit ScalarEquivEvaluator(z3::context& ctx) : ctx_(ctx) {}

    struct BlockEval {
        bool complete = true;
        bool definitely_returned = false;
        z3::expr has_returned;
        z3::expr ret_val;
        z3::expr safe_cond;

        BlockEval(z3::context& c, z3::expr default_ret)
            : has_returned(c.bool_val(false)),
              ret_val(std::move(default_ret)),
              safe_cond(c.bool_val(true)) {}
    };

    z3::expr make_default_val(TypeKind kind) {
        switch (kind) {
            case TypeKind::Bool:
                return ctx_.bool_val(false);
            case TypeKind::I32:
                return ctx_.bv_val(0, 32);
            case TypeKind::I64:
                return ctx_.bv_val(0, 64);
            case TypeKind::U8:
                return ctx_.bv_val(0, 8);
            default:
                return ctx_.bool_val(false);
        }
    }

    ScalarSymVal eval_expr(const Expr& expr,
                           const ScalarSymEnv& env,
                           z3::expr& safe_out,
                           uint32_t depth = 0) {
        if (depth > kMaxIrDepth) {
            return {};
        }
        return std::visit(
            [&](const auto& node) -> ScalarSymVal {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool>) {
                    return ScalarSymVal{TypeKind::Bool, ctx_.bool_val(node.value)};
                } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                    return ScalarSymVal{TypeKind::I32,
                                        ctx_.bv_val(static_cast<uint32_t>(node.value), 32)};
                } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                    return ScalarSymVal{TypeKind::I64,
                                        ctx_.bv_val(static_cast<uint64_t>(node.value), 64)};
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    if (const ScalarSymVal* found = env.lookup(node.name)) {
                        return *found;
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (!node.operand) {
                        return {};
                    }
                    const ScalarSymVal op = eval_expr(*node.operand, env, safe_out, depth + 1);
                    if (!op.expr.has_value()) {
                        return {};
                    }
                    switch (node.op) {
                        case UnaryOp::Not:
                            if (op.kind != TypeKind::Bool) {
                                return {};
                            }
                            return ScalarSymVal{TypeKind::Bool, !(*op.expr)};
                        case UnaryOp::Neg:
                            if (detail::int_bit_width(op.kind) == 0u) {
                                return {};
                            }
                            if (is_signed_int(op.kind)) {
                                safe_out = safe_out && z3::bvneg_no_overflow(*op.expr);
                            }
                            return ScalarSymVal{op.kind, -(*op.expr)};
                        case UnaryOp::BitNot:
                            if (detail::int_bit_width(op.kind) == 0u) {
                                return {};
                            }
                            return ScalarSymVal{op.kind, ~(*op.expr)};
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (!node.lhs || !node.rhs) {
                        return {};
                    }
                    if (node.op == BinaryOp::And) {
                        const ScalarSymVal lhs = eval_expr(*node.lhs, env, safe_out, depth + 1);
                        if (!lhs.expr.has_value()) {
                            return {};
                        }
                        z3::expr rhs_safe = ctx_.bool_val(true);
                        const ScalarSymVal rhs = eval_expr(*node.rhs, env, rhs_safe, depth + 1);
                        if (!rhs.expr.has_value()) {
                            return {};
                        }
                        safe_out = safe_out && z3::implies(*lhs.expr, rhs_safe);
                        return ScalarSymVal{TypeKind::Bool, (*lhs.expr) && (*rhs.expr)};
                    }
                    if (node.op == BinaryOp::Or) {
                        const ScalarSymVal lhs = eval_expr(*node.lhs, env, safe_out, depth + 1);
                        if (!lhs.expr.has_value()) {
                            return {};
                        }
                        z3::expr rhs_safe = ctx_.bool_val(true);
                        const ScalarSymVal rhs = eval_expr(*node.rhs, env, rhs_safe, depth + 1);
                        if (!rhs.expr.has_value()) {
                            return {};
                        }
                        safe_out = safe_out && z3::implies(!(*lhs.expr), rhs_safe);
                        return ScalarSymVal{TypeKind::Bool, (*lhs.expr) || (*rhs.expr)};
                    }

                    const ScalarSymVal lhs = eval_expr(*node.lhs, env, safe_out, depth + 1);
                    const ScalarSymVal rhs = eval_expr(*node.rhs, env, safe_out, depth + 1);
                    if (!lhs.expr.has_value() || !rhs.expr.has_value()) {
                        return {};
                    }
                    const z3::expr& a = *lhs.expr;
                    const z3::expr& b = *rhs.expr;
                    const bool is_unsigned = detail::is_unsigned_int(lhs.kind);
                    const unsigned width = detail::int_bit_width(lhs.kind);

                    switch (node.op) {
                        case BinaryOp::Add:
                            if (width == 0u) {
                                return {};
                            }
                            if (is_signed_int(lhs.kind)) {
                                safe_out = safe_out &&
                                           z3::bvadd_no_overflow(a, b, /*is_signed=*/true) &&
                                           z3::bvadd_no_underflow(a, b);
                            }
                            return ScalarSymVal{lhs.kind, a + b};
                        case BinaryOp::Sub:
                            if (width == 0u) {
                                return {};
                            }
                            if (is_signed_int(lhs.kind)) {
                                safe_out = safe_out &&
                                           z3::bvsub_no_overflow(a, b) &&
                                           z3::bvsub_no_underflow(a, b, /*is_signed=*/true);
                            }
                            return ScalarSymVal{lhs.kind, a - b};
                        case BinaryOp::Mul:
                            if (width == 0u) {
                                return {};
                            }
                            if (is_signed_int(lhs.kind)) {
                                safe_out = safe_out &&
                                           z3::bvmul_no_overflow(a, b, /*is_signed=*/true) &&
                                           z3::bvmul_no_underflow(a, b);
                            }
                            return ScalarSymVal{lhs.kind, a * b};
                        case BinaryOp::Div: {
                            if (width == 0u) {
                                return {};
                            }
                            const z3::expr zero = ctx_.bv_val(0, width);
                            safe_out = safe_out && (b != zero);
                            if (is_signed_int(lhs.kind)) {
                                safe_out = safe_out && z3::bvsdiv_no_overflow(a, b);
                            }
                            if (is_unsigned) {
                                return ScalarSymVal{lhs.kind,
                                                    z3::expr(ctx_, Z3_mk_bvudiv(ctx_, a, b))};
                            }
                            return ScalarSymVal{lhs.kind,
                                                z3::expr(ctx_, Z3_mk_bvsdiv(ctx_, a, b))};
                        }
                        case BinaryOp::Rem: {
                            if (width == 0u) {
                                return {};
                            }
                            const z3::expr zero = ctx_.bv_val(0, width);
                            safe_out = safe_out && (b != zero);
                            if (is_signed_int(lhs.kind)) {
                                safe_out = safe_out && z3::bvsdiv_no_overflow(a, b);
                            }
                            if (is_unsigned) {
                                return ScalarSymVal{lhs.kind,
                                                    z3::expr(ctx_, Z3_mk_bvurem(ctx_, a, b))};
                            }
                            return ScalarSymVal{lhs.kind,
                                                z3::expr(ctx_, Z3_mk_bvsrem(ctx_, a, b))};
                        }
                        case BinaryOp::BitAnd:
                            if (width == 0u) {
                                return {};
                            }
                            return ScalarSymVal{lhs.kind, a & b};
                        case BinaryOp::BitOr:
                            if (width == 0u) {
                                return {};
                            }
                            return ScalarSymVal{lhs.kind, a | b};
                        case BinaryOp::BitXor:
                            if (width == 0u) {
                                return {};
                            }
                            return ScalarSymVal{lhs.kind, a ^ b};
                        case BinaryOp::Shl:
                        case BinaryOp::Shr: {
                            if (width == 0u) {
                                return {};
                            }
                            const z3::expr w_val = ctx_.bv_val(width, width);
                            const z3::expr in_range =
                                is_unsigned
                                    ? z3::ult(b, w_val)
                                    : (z3::sge(b, ctx_.bv_val(0, width)) && z3::slt(b, w_val));
                            safe_out = safe_out && in_range;
                            if (node.op == BinaryOp::Shl) {
                                return ScalarSymVal{lhs.kind, z3::shl(a, b)};
                            }
                            return ScalarSymVal{lhs.kind,
                                                is_unsigned ? z3::lshr(a, b) : z3::ashr(a, b)};
                        }
                        case BinaryOp::Eq:
                            return ScalarSymVal{TypeKind::Bool, a == b};
                        case BinaryOp::Neq:
                            return ScalarSymVal{TypeKind::Bool, a != b};
                        case BinaryOp::Lt:
                            if (width == 0u) {
                                return {};
                            }
                            return ScalarSymVal{TypeKind::Bool,
                                                is_unsigned ? z3::ult(a, b) : z3::slt(a, b)};
                        case BinaryOp::Lte:
                            if (width == 0u) {
                                return {};
                            }
                            return ScalarSymVal{TypeKind::Bool,
                                                is_unsigned ? z3::ule(a, b) : z3::sle(a, b)};
                        case BinaryOp::Gt:
                            if (width == 0u) {
                                return {};
                            }
                            return ScalarSymVal{TypeKind::Bool,
                                                is_unsigned ? z3::ugt(a, b) : z3::sgt(a, b)};
                        case BinaryOp::Gte:
                            if (width == 0u) {
                                return {};
                            }
                            return ScalarSymVal{TypeKind::Bool,
                                                is_unsigned ? z3::uge(a, b) : z3::sge(a, b)};
                        case BinaryOp::And:
                        case BinaryOp::Or:
                            break;
                    }
                    return {};
                } else {
                    // Fail closed on Calls, aggregates, slices, borrows, strings, etc.
                    (void)node;
                    return {};
                }
            },
            expr.node);
    }

    BlockEval eval_block(const std::vector<Stmt>& stmts,
                         ScalarSymEnv& env,
                         const z3::expr& active_pc,
                         TypeKind ret_kind,
                         uint32_t depth = 0) {
        BlockEval res(ctx_, make_default_val(ret_kind));
        if (depth > kMaxIrDepth) {
            res.complete = false;
            return res;
        }

        z3::expr running = active_pc;
        for (const auto& stmt : stmts) {
            if (res.definitely_returned) {
                break;
            }
            const bool ok = std::visit(
                [&](const auto& node) -> bool {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Stmt::Let>) {
                        if (!node.init.has_value() || !is_scalar_equiv_kind(node.type.kind)) {
                            return false;
                        }
                        z3::expr expr_safe = ctx_.bool_val(true);
                        ScalarSymVal v = eval_expr(*node.init, env, expr_safe, depth + 1);
                        if (!v.expr.has_value()) {
                            return false;
                        }
                        res.safe_cond = res.safe_cond && z3::implies(running, expr_safe);
                        env.scopes.back().insert_or_assign(node.name, std::move(v));
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        z3::expr expr_safe = ctx_.bool_val(true);
                        ScalarSymVal v = eval_expr(node.value, env, expr_safe, depth + 1);
                        if (!v.expr.has_value()) {
                            return false;
                        }
                        ScalarSymVal* target = env.lookup_mut(node.name);
                        if (target == nullptr || !target->expr.has_value()) {
                            return false;
                        }
                        res.safe_cond = res.safe_cond && z3::implies(running, expr_safe);
                        target->expr = z3::ite(running, *v.expr, *target->expr);
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                        z3::expr expr_safe = ctx_.bool_val(true);
                        ScalarSymVal v = eval_expr(node.expr, env, expr_safe, depth + 1);
                        if (!v.expr.has_value()) {
                            return false;
                        }
                        res.safe_cond = res.safe_cond && z3::implies(running, expr_safe);
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                        if (!node.value.has_value()) {
                            return false;
                        }
                        z3::expr expr_safe = ctx_.bool_val(true);
                        ScalarSymVal v = eval_expr(*node.value, env, expr_safe, depth + 1);
                        if (!v.expr.has_value()) {
                            return false;
                        }
                        res.safe_cond = res.safe_cond && z3::implies(running, expr_safe);
                        res.ret_val = z3::ite(running, *v.expr, res.ret_val);
                        res.has_returned = res.has_returned || running;
                        running = ctx_.bool_val(false);
                        res.definitely_returned = true;
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        z3::expr cond_safe = ctx_.bool_val(true);
                        ScalarSymVal cv = eval_expr(node.cond, env, cond_safe, depth + 1);
                        if (!cv.expr.has_value()) {
                            return false;
                        }
                        res.safe_cond = res.safe_cond && z3::implies(running, cond_safe);
                        const z3::expr c = *cv.expr;

                        ScalarSymEnv then_env = env;
                        then_env.push_scope();
                        BlockEval then_res =
                            eval_block(node.then_body, then_env, running && c, ret_kind, depth + 1);
                        then_env.pop_scope();
                        if (!then_res.complete) {
                            return false;
                        }

                        ScalarSymEnv else_env = env;
                        else_env.push_scope();
                        BlockEval else_res = eval_block(
                            node.else_body, else_env, running && !c, ret_kind, depth + 1);
                        else_env.pop_scope();
                        if (!else_res.complete) {
                            return false;
                        }

                        res.safe_cond = res.safe_cond && then_res.safe_cond && else_res.safe_cond;
                        res.ret_val = z3::ite(
                            then_res.has_returned,
                            then_res.ret_val,
                            z3::ite(else_res.has_returned, else_res.ret_val, res.ret_val));
                        res.has_returned =
                            res.has_returned || then_res.has_returned || else_res.has_returned;

                        for (size_t s = 0; s < env.scopes.size(); ++s) {
                            for (auto& [k, val] : env.scopes[s]) {
                                auto tit = then_env.scopes[s].find(k);
                                auto eit = else_env.scopes[s].find(k);
                                if (tit != then_env.scopes[s].end() &&
                                    eit != else_env.scopes[s].end() &&
                                    tit->second.expr.has_value() &&
                                    eit->second.expr.has_value()) {
                                    if (static_cast<Z3_ast>(*tit->second.expr) !=
                                        static_cast<Z3_ast>(*eit->second.expr)) {
                                        val.expr = z3::ite(c, *tit->second.expr, *eit->second.expr);
                                    } else {
                                        val.expr = *tit->second.expr;
                                    }
                                }
                            }
                        }

                        if (then_res.definitely_returned && else_res.definitely_returned) {
                            running = ctx_.bool_val(false);
                            res.definitely_returned = true;
                        } else {
                            running =
                                running && !then_res.has_returned && !else_res.has_returned;
                        }
                        return true;
                    } else {
                        (void)node;
                        return false;
                    }
                },
                stmt.node);
            if (!ok) {
                res.complete = false;
                return res;
            }
        }

        return res;
    }

private:
    z3::context& ctx_;
};

EquivOracleResult check_equivalence_and_witness(const FuncDecl& orig_fn,
                                                const FuncDecl& mut_fn,
                                                unsigned smt_timeout_ms) {
    EquivOracleResult result;

    if (!is_scalar_equiv_kind(orig_fn.ret_type.kind)) {
        return result;
    }
    for (const auto& p : orig_fn.params) {
        if (!is_scalar_equiv_kind(p.type.kind)) {
            return result;
        }
    }
    if (block_has_while(orig_fn.body) || block_has_while(mut_fn.body)) {
        return result;
    }

    z3::context ctx;
    z3::solver solver(ctx);
    z3::params zparams(ctx);
    zparams.set("timeout", smt_timeout_ms);
    solver.set(zparams);

    ScalarSymEnv entry_env;
    entry_env.push_scope();
    std::vector<z3::expr> param_syms;
    param_syms.reserve(orig_fn.params.size());
    for (const auto& p : orig_fn.params) {
        auto sym = z3_scalar_const(ctx, "p_" + sanitize_ident(p.name), p.type.kind);
        if (!sym.has_value()) {
            return result;
        }
        param_syms.push_back(*sym);
        entry_env.scopes.back().emplace(p.name, ScalarSymVal{p.type.kind, std::move(*sym)});
    }

    ScalarEquivEvaluator eval(ctx);

    z3::expr req_pc = ctx.bool_val(true);
    z3::expr req_safe = ctx.bool_val(true);
    for (const auto& req_e : orig_fn.requires_exprs) {
        z3::expr this_safe = ctx.bool_val(true);
        ScalarSymVal rv = eval.eval_expr(req_e, entry_env, this_safe);
        if (!rv.expr.has_value()) {
            return result;
        }
        req_safe = req_safe && z3::implies(req_pc, this_safe);
        req_pc = req_pc && *rv.expr;
    }

    ScalarSymEnv orig_env = entry_env;
    const auto orig_eval =
        eval.eval_block(orig_fn.body, orig_env, ctx.bool_val(true), orig_fn.ret_type.kind);
    if (!orig_eval.complete) {
        return result;
    }

    ScalarSymEnv mut_env = entry_env;
    const auto mut_eval =
        eval.eval_block(mut_fn.body, mut_env, ctx.bool_val(true), mut_fn.ret_type.kind);
    if (!mut_eval.complete) {
        return result;
    }

    // Query 1: Find a UB-free concrete input where orig_fn and mut_fn return different values.
    solver.push();
    solver.add(req_pc);
    solver.add(req_safe);
    solver.add(orig_eval.safe_cond);
    solver.add(mut_eval.safe_cond);
    solver.add(orig_eval.has_returned);
    solver.add(mut_eval.has_returned);
    solver.add(orig_eval.ret_val != mut_eval.ret_val);
    const z3::check_result cr1 = solver.check();

    if (cr1 == z3::sat) {
        const z3::model model = solver.get_model();
        solver.pop();

        std::vector<Expr> args;
        args.reserve(orig_fn.params.size());
        nlohmann::ordered_json wj = nlohmann::ordered_json::object();
        bool all_ok = true;
        for (size_t k = 0; k < orig_fn.params.size(); ++k) {
            const auto& p = orig_fn.params[k];
            auto arg_expr = z3_model_to_scalar_expr(model, param_syms[k], p.type.kind);
            if (!arg_expr.has_value()) {
                all_ok = false;
                break;
            }
            args.push_back(std::move(*arg_expr));
            const z3::expr mval = model.eval(param_syms[k], /*model_completion=*/true);
            wj[p.name] = z3_val_to_witness_json(mval, p.type.kind);
        }

        result.outcome = EquivOutcome::Distinguished;
        if (all_ok) {
            result.has_witness = true;
            result.distinguishing_args = std::move(args);
            result.distinguishing_args_json = wj.dump();
        }
        return result;
    }
    solver.pop();

    if (cr1 == z3::unknown) {
        result.outcome = EquivOutcome::Unknown;
        return result;
    }

    // Query 2: cr1 was unsat. Only mark Equivalent if BOTH orig and mut are UB-free and return
    // on every input satisfying requires (so contract-less wrapping-arithmetic functions fail
    // closed to Unknown rather than falsely claiming Equivalent).
    solver.push();
    solver.add(req_pc);
    solver.add(!req_safe || !orig_eval.safe_cond || !mut_eval.safe_cond ||
               !orig_eval.has_returned || !mut_eval.has_returned);
    const z3::check_result cr2 = solver.check();
    solver.pop();

    if (cr2 == z3::unsat) {
        result.outcome = EquivOutcome::Equivalent;
    } else {
        result.outcome = EquivOutcome::Unknown;
    }
    return result;
}

// ============================================================================
// Deterministic Single-Site AST Mutant Walker (5 Ordered Passes)
// ============================================================================

enum class MutPass : uint8_t {
    RelFlip,
    ArithSwap,
    LogicSwap,
    ConstNudge,
    RetZero,
};

bool is_zero_or_false_literal_for(const Expr& e, TypeKind ret_kind) noexcept {
    if (ret_kind == TypeKind::I32) {
        if (const auto* lit = std::get_if<Expr::LitI32>(&e.node)) {
            return lit->value == 0;
        }
    } else if (ret_kind == TypeKind::I64) {
        if (const auto* lit = std::get_if<Expr::LitI64>(&e.node)) {
            return lit->value == 0;
        }
    } else if (ret_kind == TypeKind::Bool) {
        if (const auto* lit = std::get_if<Expr::LitBool>(&e.node)) {
            return !lit->value;
        }
    }
    return false;
}

std::optional<Expr> make_zero_boundary_expr(TypeKind ret_kind) {
    switch (ret_kind) {
        case TypeKind::I32:
            return Expr::make_i32(0);
        case TypeKind::I64:
            return Expr::make_i64(0);
        case TypeKind::Bool:
            return Expr::make_bool(false);
        default:
            return std::nullopt;
    }
}

class FunctionMutatorRunner {
public:
    FunctionMutatorRunner(const TelosModule& orig_mod,
                          size_t fn_idx,
                          const MutationAuditOptions& opts,
                          StaticMutationStageResult& out)
        : orig_fn_(orig_mod.functions[fn_idx]),
          fn_idx_(fn_idx),
          opts_(opts),
          out_(out),
          scratch_(orig_mod) {
        // Keep only tests targeting this function so Stage A avoids redundant unrelated test audits
        // and Stage B runs only tests targeting this function.
        scratch_.tests.clear();
        for (const auto& t : orig_mod.tests) {
            if (t.target_fn_id == orig_fn_.id) {
                scratch_.tests.push_back(t);
            }
        }
    }

    void run() {
        if (opts_.max_mutants_per_fn == 0) {
            return;
        }
        const std::string body_path = "$.functions[" + std::to_string(fn_idx_) + "].body";
        constexpr MutPass kPasses[] = {
            MutPass::RelFlip,
            MutPass::ArithSwap,
            MutPass::LogicSwap,
            MutPass::ConstNudge,
            MutPass::RetZero,
        };
        for (MutPass pass : kPasses) {
            if (generated_for_fn_ >= opts_.max_mutants_per_fn) {
                break;
            }
            walk_stmts(scratch_.functions[fn_idx_].body, body_path, pass, 0);
        }
    }

private:
    bool limit_reached() const noexcept {
        return generated_for_fn_ >= opts_.max_mutants_per_fn;
    }

    void evaluate_current_scratch_mutant(const std::string& json_path,
                                         const char* operator_name,
                                         std::string original_sexpr,
                                         std::string mutated_sexpr) {
        if (limit_reached()) {
            return;
        }

        // 1. Validate mutant AST (typecheck + borrowcheck). Skip ill-typed/borrow-invalid edits.
        const TypeCheckResult tc = TelosTypeChecker{}.check(scratch_);
        if (!tc.ok) {
            return;
        }
        const BorrowCheckResult bc = TelosBorrowChecker{}.check(scratch_);
        if (!bc.ok) {
            return;
        }

        // Valid mutant accepted into the budget.
        ++generated_for_fn_;
        ++out_.partial_report.total_mutants;

        const std::string mutant_id =
            "mut:" + orig_fn_.id + ":" + std::to_string(generated_for_fn_);

        // 2. Z3 Equivalent-Mutant Filter & Distinguishing-Input Oracle
        const EquivOracleResult eq = check_equivalence_and_witness(
            orig_fn_, scratch_.functions[fn_idx_], opts_.smt_timeout_ms);
        if (eq.outcome == EquivOutcome::Equivalent) {
            ++out_.partial_report.equivalent_mutants;
            return;
        }

        // 3. Stage A Contract Kill via TelosVerifier::verify
        TelosVerifyOptions vopts;
        vopts.strict_dead_branches = false;
        vopts.strict_dead_code = false;
        vopts.smt_timeout_ms = opts_.smt_timeout_ms;
        vopts.verify_contracts = true;
        vopts.strict_overflow_checks = true;
        vopts.verify_all_functions_overflow = false;
        vopts.strict_tautological_ensures = false;
        vopts.require_path_complete_tests = false;
        vopts.strict_taint = opts_.strict_taint;
        vopts.strict_typestate = opts_.strict_typestate;
        vopts.strict_concurrency = opts_.strict_concurrency;

        TelosVerifyOutcome ver = TelosVerifier::verify(scratch_, vopts);
        if (!ver.ok || !ver.verified.has_value()) {
            bool is_indeterminate = false;
            for (const auto& d : ver.diagnostics) {
                if (d.code == "ProofTimeout" || d.code == "ProofIncomplete") {
                    is_indeterminate = true;
                    out_.partial_report.diagnostics.push_back(d);
                }
            }
            if (is_indeterminate) {
                // Do not inflate killed_by_contract or mutation_score_pct on solver timeout /
                // incomplete proof; fail closed on partial_report.ok.
                out_.partial_report.ok = false;
                return;
            }
            ++out_.partial_report.killed_by_contract;
            return;
        }

        // 4. Survived contracts -> hand off verified mutant to Stage B (telos_llvm)
        SurvivingMutantCandidate cand;
        cand.mutant_id = mutant_id;
        cand.function_id = orig_fn_.id;
        cand.json_path = json_path;
        cand.operator_name = operator_name;
        cand.original_sexpr = std::move(original_sexpr);
        cand.mutated_sexpr = std::move(mutated_sexpr);
        cand.has_distinguishing_witness = eq.has_witness;
        cand.distinguishing_args = eq.distinguishing_args;
        cand.distinguishing_args_json = eq.distinguishing_args_json;
        cand.verified_mutant = std::move(ver.verified);
        out_.contract_survivors.push_back(std::move(cand));
    }

    void walk_expr(Expr& expr, const std::string& path, MutPass pass, uint32_t depth) {
        if (limit_reached() || depth > kMaxIrDepth) {
            return;
        }

        // Apply pass-specific site mutation BEFORE recursing into children.
        if (pass == MutPass::RelFlip) {
            if (auto* bin = std::get_if<Expr::Binary>(&expr.node)) {
                std::optional<BinaryOp> flipped;
                switch (bin->op) {
                    case BinaryOp::Lt:  flipped = BinaryOp::Lte; break;
                    case BinaryOp::Lte: flipped = BinaryOp::Lt;  break;
                    case BinaryOp::Gt:  flipped = BinaryOp::Gte; break;
                    case BinaryOp::Gte: flipped = BinaryOp::Gt;  break;
                    case BinaryOp::Eq:  flipped = BinaryOp::Neq; break;
                    case BinaryOp::Neq: flipped = BinaryOp::Eq;  break;
                    default: break;
                }
                if (flipped.has_value()) {
                    const BinaryOp orig_op = bin->op;
                    std::string orig_s = expr_to_sexpr(expr);
                    bin->op = *flipped;
                    std::string mut_s = expr_to_sexpr(expr);
                    evaluate_current_scratch_mutant(
                        path, "rel_flip", std::move(orig_s), std::move(mut_s));
                    bin->op = orig_op;
                }
            }
        } else if (pass == MutPass::ArithSwap) {
            if (auto* bin = std::get_if<Expr::Binary>(&expr.node)) {
                std::optional<BinaryOp> swapped;
                switch (bin->op) {
                    case BinaryOp::Add: swapped = BinaryOp::Sub; break;
                    case BinaryOp::Sub: swapped = BinaryOp::Add; break;
                    case BinaryOp::Mul: swapped = BinaryOp::Add; break;
                    default: break;
                }
                if (swapped.has_value()) {
                    const BinaryOp orig_op = bin->op;
                    std::string orig_s = expr_to_sexpr(expr);
                    bin->op = *swapped;
                    std::string mut_s = expr_to_sexpr(expr);
                    evaluate_current_scratch_mutant(
                        path, "arith_swap", std::move(orig_s), std::move(mut_s));
                    bin->op = orig_op;
                }
            }
        } else if (pass == MutPass::LogicSwap) {
            if (auto* bin = std::get_if<Expr::Binary>(&expr.node)) {
                std::optional<BinaryOp> swapped;
                if (bin->op == BinaryOp::And) {
                    swapped = BinaryOp::Or;
                } else if (bin->op == BinaryOp::Or) {
                    swapped = BinaryOp::And;
                }
                if (swapped.has_value()) {
                    const BinaryOp orig_op = bin->op;
                    std::string orig_s = expr_to_sexpr(expr);
                    bin->op = *swapped;
                    std::string mut_s = expr_to_sexpr(expr);
                    evaluate_current_scratch_mutant(
                        path, "logic_swap", std::move(orig_s), std::move(mut_s));
                    bin->op = orig_op;
                }
            } else if (auto* un = std::get_if<Expr::Unary>(&expr.node)) {
                if (un->op == UnaryOp::Not && un->operand != nullptr) {
                    std::string orig_s = expr_to_sexpr(expr);
                    Expr saved = std::move(expr);
                    auto& saved_un = std::get<Expr::Unary>(saved.node);
                    expr = *saved_un.operand;
                    std::string mut_s = expr_to_sexpr(expr);
                    evaluate_current_scratch_mutant(
                        path, "logic_swap", std::move(orig_s), std::move(mut_s));
                    expr = std::move(saved);
                }
            }
        } else if (pass == MutPass::ConstNudge) {
            if (auto* lit32 = std::get_if<Expr::LitI32>(&expr.node)) {
                const int32_t orig_val = lit32->value;
                const int32_t nudged = (orig_val != 0) ? 0 : 1;
                std::string orig_s = expr_to_sexpr(expr);
                lit32->value = nudged;
                std::string mut_s = expr_to_sexpr(expr);
                evaluate_current_scratch_mutant(
                    path, "const_nudge", std::move(orig_s), std::move(mut_s));
                lit32->value = orig_val;
            } else if (auto* lit64 = std::get_if<Expr::LitI64>(&expr.node)) {
                const int64_t orig_val = lit64->value;
                const int64_t nudged = (orig_val != 0) ? 0 : 1;
                std::string orig_s = expr_to_sexpr(expr);
                lit64->value = nudged;
                std::string mut_s = expr_to_sexpr(expr);
                evaluate_current_scratch_mutant(
                    path, "const_nudge", std::move(orig_s), std::move(mut_s));
                lit64->value = orig_val;
            }
        }

        if (limit_reached()) {
            return;
        }

        // Recurse into child expressions in deterministic order.
        std::visit(
            [&](auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (node.operand) {
                        walk_expr(*node.operand, path + ".operand", pass, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (node.lhs) {
                        walk_expr(*node.lhs, path + ".lhs", pass, depth + 1);
                    }
                    if (node.rhs) {
                        walk_expr(*node.rhs, path + ".rhs", pass, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        walk_expr(
                            node.args[i], path + ".args[" + std::to_string(i) + "]", pass, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    for (size_t i = 0; i < node.field_values.size(); ++i) {
                        walk_expr(
                            node.field_values[i],
                            path + ".field_values[" + std::to_string(i) + "]",
                            pass,
                            depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (node.base) {
                        walk_expr(*node.base, path + ".base", pass, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    if (node.payload) {
                        walk_expr(*node.payload, path + ".payload", pass, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr>) {
                    if (node.value) {
                        walk_expr(*node.value, path + ".value", pass, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (node.slice) {
                        walk_expr(*node.slice, path + ".slice", pass, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    if (node.slice) {
                        walk_expr(*node.slice, path + ".slice", pass, depth + 1);
                    }
                    if (node.index) {
                        walk_expr(*node.index, path + ".index", pass, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (node.operand) {
                        walk_expr(*node.operand, path + ".operand", pass, depth + 1);
                    }
                }
            },
            expr.node);
    }

    void walk_stmts(std::vector<Stmt>& stmts,
                    const std::string& base_path,
                    MutPass pass,
                    uint32_t depth) {
        if (limit_reached() || depth > kMaxIrDepth) {
            return;
        }
        for (size_t i = 0; i < stmts.size(); ++i) {
            if (limit_reached()) {
                return;
            }
            const std::string p = base_path + "[" + std::to_string(i) + "]";
            std::visit(
                [&](auto& node) {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Stmt::Let>) {
                        if (pass != MutPass::RetZero && node.init.has_value()) {
                            walk_expr(*node.init, p + ".init", pass, depth + 1);
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                         std::is_same_v<T, Stmt::FieldSet> ||
                                         std::is_same_v<T, Stmt::DerefAssign>) {
                        if (pass != MutPass::RetZero) {
                            walk_expr(node.value, p + ".value", pass, depth + 1);
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        if (pass != MutPass::RetZero) {
                            walk_expr(node.cond, p + ".cond", pass, depth + 1);
                        }
                        walk_stmts(node.then_body, p + ".then_body", pass, depth + 1);
                        walk_stmts(node.else_body, p + ".else_body", pass, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::While>) {
                        if (pass != MutPass::RetZero) {
                            walk_expr(node.cond, p + ".cond", pass, depth + 1);
                        }
                        // Never mutate loop invariants or decreases clauses (those are specs!).
                        walk_stmts(node.body, p + ".body", pass, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                        if (pass == MutPass::RetZero) {
                            if (node.value.has_value() &&
                                !is_zero_or_false_literal_for(*node.value, orig_fn_.ret_type.kind)) {
                                if (auto zero_expr = make_zero_boundary_expr(orig_fn_.ret_type.kind);
                                    zero_expr.has_value()) {
                                    std::string orig_s = return_stmt_to_sexpr(node);
                                    Expr saved_val = std::move(*node.value);
                                    node.value = std::move(*zero_expr);
                                    std::string mut_s = return_stmt_to_sexpr(node);
                                    evaluate_current_scratch_mutant(
                                        p, "ret_zero", std::move(orig_s), std::move(mut_s));
                                    node.value = std::move(saved_val);
                                }
                            }
                        } else if (node.value.has_value()) {
                            walk_expr(*node.value, p + ".value", pass, depth + 1);
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                        if (pass != MutPass::RetZero) {
                            walk_expr(node.expr, p + ".expr", pass, depth + 1);
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                        if (pass != MutPass::RetZero) {
                            walk_expr(node.scrutinee, p + ".scrutinee", pass, depth + 1);
                        }
                        for (size_t a = 0; a < node.arms.size(); ++a) {
                            walk_stmts(
                                node.arms[a].body,
                                p + ".arms[" + std::to_string(a) + "].body",
                                pass,
                                depth + 1);
                        }
                    }
                },
                stmts[i].node);
        }
    }

    const FuncDecl& orig_fn_;
    size_t fn_idx_;
    const MutationAuditOptions& opts_;
    StaticMutationStageResult& out_;
    TelosModule scratch_;
    size_t generated_for_fn_ = 0;
};

}  // namespace

StaticMutationStageResult TelosMutator::analyze_static(const TelosModule& mod,
                                                       const MutationAuditOptions& opts) {
    StaticMutationStageResult result;

    for (size_t i = 0; i < mod.functions.size(); ++i) {
        const FuncDecl& fn = mod.functions[i];
        if (!opts.fn_filter.empty() && fn.id != opts.fn_filter && fn.name != opts.fn_filter) {
            continue;
        }
        FunctionMutatorRunner runner(mod, i, opts, result);
        runner.run();
    }

    const size_t non_equiv =
        result.partial_report.total_mutants - result.partial_report.equivalent_mutants;
    result.partial_report.mutation_score_pct =
        (non_equiv == 0)
            ? 100.0
            : (100.0 * static_cast<double>(result.partial_report.killed_by_contract) /
               static_cast<double>(non_equiv));
    return result;
}

}  // namespace telos
