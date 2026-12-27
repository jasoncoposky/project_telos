#include "telos/invariant_synth.hpp"

#include "telos/codec.hpp"
#include "z3_common.hpp"

#include <algorithm>
#include <cstdint>
#include <limits>
#include <map>
#include <optional>
#include <set>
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

constexpr std::string_view kSliceLenPrefix = "__telos_slice_len__";
constexpr std::string_view kVecLenPrefix   = "__telos_vec_len__";
constexpr std::string_view kBufLenPrefix   = "__telos_buf_len__";

bool is_scalar_int_kind(TypeKind k) noexcept {
    return k == TypeKind::I32 || k == TypeKind::I64 ||
           k == TypeKind::U32 || k == TypeKind::U64 ||
           k == TypeKind::U8;
}

bool is_houdini_int_kind(TypeKind k) noexcept {
    return k == TypeKind::I32 || k == TypeKind::I64 ||
           k == TypeKind::U32 || k == TypeKind::U64;
}

const TelosType* unwrap_ptr_like(const TelosType& t) noexcept {
    const TelosType* cur = &t;
    uint32_t hops = 0;
    while ((cur->kind == TypeKind::Own || cur->kind == TypeKind::Ref ||
            cur->kind == TypeKind::MutRef) &&
           cur->elem != nullptr && hops < kMaxTypeDepth) {
        cur = cur->elem.get();
        ++hops;
    }
    return cur;
}

std::optional<Expr> make_container_len_expr(const std::string& name, const TelosType& t) {
    const TelosType* u = unwrap_ptr_like(t);
    if (u == nullptr) {
        return std::nullopt;
    }
    if (u->kind == TypeKind::Slice || u->kind == TypeKind::MutSlice) {
        return Expr::make_slice_len(Expr::make_var(name));
    }
    if (u->kind == TypeKind::Vec) {
        return Expr::make_vec_len(Expr::make_var(name));
    }
    if (u->kind == TypeKind::Buf || u->kind == TypeKind::StackBuf) {
        return Expr::make_buf_len(Expr::make_var(name));
    }
    return std::nullopt;
}

std::optional<std::string> container_len_synth_name(const std::string& name, const TelosType& t) {
    const TelosType* u = unwrap_ptr_like(t);
    if (u == nullptr) {
        return std::nullopt;
    }
    if (u->kind == TypeKind::Slice || u->kind == TypeKind::MutSlice) {
        return std::string(kSliceLenPrefix) + name;
    }
    if (u->kind == TypeKind::Vec) {
        return std::string(kVecLenPrefix) + name;
    }
    if (u->kind == TypeKind::Buf || u->kind == TypeKind::StackBuf) {
        return std::string(kBufLenPrefix) + name;
    }
    return std::nullopt;
}

std::optional<Expr> make_int_lit_for_kind(TypeKind k, __int128 val) {
    switch (k) {
        case TypeKind::I32: {
            if (val < std::numeric_limits<int32_t>::min() ||
                val > std::numeric_limits<int32_t>::max()) {
                return std::nullopt;
            }
            return Expr::make_i32(static_cast<int32_t>(val));
        }
        case TypeKind::I64: {
            if (val < std::numeric_limits<int64_t>::min() ||
                val > std::numeric_limits<int64_t>::max()) {
                return std::nullopt;
            }
            return Expr::make_i64(static_cast<int64_t>(val));
        }
        case TypeKind::U32: {
            if (val < 0 || val > std::numeric_limits<uint32_t>::max()) {
                return std::nullopt;
            }
            return Expr::make_u32(static_cast<uint32_t>(val));
        }
        case TypeKind::U64: {
            if (val < 0 || val > static_cast<__int128>(std::numeric_limits<uint64_t>::max())) {
                return std::nullopt;
            }
            return Expr::make_u64(static_cast<uint64_t>(val));
        }
        default:
            return std::nullopt;
    }
}

std::optional<TypeKind> infer_simple_expr_type(
    const Expr& expr,
    const std::unordered_map<std::string, TelosType>& var_types,
    uint32_t depth = 0) {
    if (depth > 64u) {
        return std::nullopt;
    }
    return std::visit(
        [&](const auto& node) -> std::optional<TypeKind> {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool>) {
                return TypeKind::Bool;
            } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                return TypeKind::I32;
            } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                return TypeKind::I64;
            } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                return TypeKind::U32;
            } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                return TypeKind::U64;
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                auto it = var_types.find(node.name);
                if (it != var_types.end()) {
                    return it->second.kind;
                }
                return std::nullopt;
            } else if constexpr (std::is_same_v<T, Expr::SliceLen> ||
                                 std::is_same_v<T, Expr::VecLen> ||
                                 std::is_same_v<T, Expr::VecCap> ||
                                 std::is_same_v<T, Expr::BufLen>) {
                return TypeKind::I64;
            } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                return node.target_type.kind;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (node.op == UnaryOp::Not) {
                    return TypeKind::Bool;
                }
                if (node.operand) {
                    return infer_simple_expr_type(*node.operand, var_types, depth + 1);
                }
                return std::nullopt;
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                switch (node.op) {
                    case BinaryOp::Eq:
                    case BinaryOp::Neq:
                    case BinaryOp::Lt:
                    case BinaryOp::Lte:
                    case BinaryOp::Gt:
                    case BinaryOp::Gte:
                    case BinaryOp::And:
                    case BinaryOp::Or:
                        return TypeKind::Bool;
                    default:
                        if (node.lhs) {
                            return infer_simple_expr_type(*node.lhs, var_types, depth + 1);
                        }
                        return std::nullopt;
                }
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex> ||
                                 std::is_same_v<T, Expr::VecGet>) {
                const Expr* target = nullptr;
                if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    target = node.slice.get();
                } else {
                    target = node.vec.get();
                }
                if (target != nullptr) {
                    if (const auto* v = std::get_if<Expr::Var>(&target->node)) {
                        auto it = var_types.find(v->name);
                        if (it != var_types.end()) {
                            const TelosType* u = unwrap_ptr_like(it->second);
                            if (u != nullptr && u->elem != nullptr) {
                                return u->elem->kind;
                            }
                        }
                    }
                }
                return std::nullopt;
            } else {
                return std::nullopt;
            }
        },
        expr.node);
}

bool expr_is_loop_invariant(const Expr& expr,
                            const std::set<std::string>& modified_vars,
                            const std::set<std::string>& length_may_change,
                            uint32_t depth = 0) {
    if (depth > 64u) {
        return false;
    }
    return std::visit(
        [&](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool> ||
                          std::is_same_v<T, Expr::LitI32> ||
                          std::is_same_v<T, Expr::LitI64> ||
                          std::is_same_v<T, Expr::LitU32> ||
                          std::is_same_v<T, Expr::LitU64>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                return !modified_vars.contains(node.name);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (!node.slice) return false;
                if (const auto* v = std::get_if<Expr::Var>(&node.slice->node)) {
                    return !length_may_change.contains(v->name);
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::VecLen>) {
                if (!node.vec) return false;
                if (const auto* v = std::get_if<Expr::Var>(&node.vec->node)) {
                    return !length_may_change.contains(v->name);
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (!node.buf) return false;
                if (const auto* v = std::get_if<Expr::Var>(&node.buf->node)) {
                    return !length_may_change.contains(v->name);
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                return node.operand != nullptr &&
                       expr_is_loop_invariant(*node.operand, modified_vars, length_may_change, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                return node.lhs != nullptr && node.rhs != nullptr &&
                       expr_is_loop_invariant(*node.lhs, modified_vars, length_may_change, depth + 1) &&
                       expr_is_loop_invariant(*node.rhs, modified_vars, length_may_change, depth + 1);
            } else {
                return false;
            }
        },
        expr.node);
}

void compute_modified_and_len_vars(const LoopSynthContext& ctx,
                                   std::set<std::string>& modified_out,
                                   std::set<std::string>& len_change_out) {
    if (!ctx.modified_vars.empty()) {
        modified_out = ctx.modified_vars;
        len_change_out = ctx.length_may_change;
        return;
    }
    if (ctx.loop == nullptr) {
        return;
    }
    std::unordered_set<std::string> outer_names;
    outer_names.reserve(ctx.var_types.size());
    for (const auto& [k, _] : ctx.var_types) {
        outer_names.insert(k);
    }
    std::vector<std::unordered_set<std::string>> local_scopes;
    detail::collect_mut_borrowed_outer_vars_expr(
        ctx.loop->cond, outer_names, local_scopes, modified_out);
    detail::collect_modified_outer_vars_block(
        ctx.loop->body, outer_names, local_scopes, modified_out);

    // Also inspect Vec/Slice mutations for length_may_change and modified_out
    std::vector<std::unordered_set<std::string>> scopes;
    auto is_sh = [&](const std::string& n) {
        for (const auto& s : scopes) {
            if (s.contains(n)) return true;
        }
        return false;
    };
    auto scan_expr = [&](auto& self_e, const Expr& e) -> void {
        std::visit(
            [&](const auto& node) {
                using E = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<E, Expr::BorrowMut> ||
                              std::is_same_v<E, Expr::VarAddrMut>) {
                    if (!is_sh(node.var_name) && outer_names.contains(node.var_name)) {
                        modified_out.insert(node.var_name);
                        len_change_out.insert(node.var_name);
                    }
                } else if constexpr (std::is_same_v<E, Expr::VecPush> ||
                                     std::is_same_v<E, Expr::VecPop> ||
                                     std::is_same_v<E, Expr::VecRemove> ||
                                     std::is_same_v<E, Expr::VecExtendSlice>) {
                    if (node.vec) {
                        if (const auto* vv = std::get_if<Expr::Var>(&node.vec->node)) {
                            if (!is_sh(vv->name) && outer_names.contains(vv->name)) {
                                modified_out.insert(vv->name);
                                len_change_out.insert(vv->name);
                            }
                        }
                        self_e(self_e, *node.vec);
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
                    for (const auto& a : node.args) self_e(self_e, a);
                }
            },
            e.node);
    };
    auto scan_block = [&](auto& self, const std::vector<Stmt>& stmts) -> void {
        scopes.emplace_back();
        for (const auto& s : stmts) {
            if (const auto* ls = std::get_if<Stmt::Let>(&s.node)) {
                if (ls->init.has_value()) scan_expr(scan_expr, *ls->init);
                scopes.back().insert(ls->name);
            } else if (const auto* asg = std::get_if<Stmt::Assign>(&s.node)) {
                scan_expr(scan_expr, asg->value);
                if (!is_sh(asg->name) && outer_names.contains(asg->name)) {
                    modified_out.insert(asg->name);
                    len_change_out.insert(asg->name);
                }
            } else if (const auto* vs = std::get_if<Stmt::VecSet>(&s.node)) {
                if (const auto* vv = std::get_if<Expr::Var>(&vs->vec.node)) {
                    if (!is_sh(vv->name) && outer_names.contains(vv->name)) {
                        modified_out.insert(vv->name);
                    }
                }
            } else if (const auto* vc = std::get_if<Stmt::VecClear>(&s.node)) {
                if (const auto* vv = std::get_if<Expr::Var>(&vc->vec.node)) {
                    if (!is_sh(vv->name) && outer_names.contains(vv->name)) {
                        modified_out.insert(vv->name);
                        len_change_out.insert(vv->name);
                    }
                }
            } else if (const auto* vt = std::get_if<Stmt::VecTruncate>(&s.node)) {
                if (const auto* vv = std::get_if<Expr::Var>(&vt->vec.node)) {
                    if (!is_sh(vv->name) && outer_names.contains(vv->name)) {
                        modified_out.insert(vv->name);
                        len_change_out.insert(vv->name);
                    }
                }
            } else if (const auto* es = std::get_if<Stmt::ExprStmt>(&s.node)) {
                scan_expr(scan_expr, es->expr);
            } else if (const auto* ifs = std::get_if<Stmt::If>(&s.node)) {
                scan_expr(scan_expr, ifs->cond);
                self(self, ifs->then_body);
                self(self, ifs->else_body);
            } else if (const auto* ws = std::get_if<Stmt::While>(&s.node)) {
                scan_expr(scan_expr, ws->cond);
                self(self, ws->body);
            }
        }
        scopes.pop_back();
    };
    scan_expr(scan_expr, ctx.loop->cond);
    scan_block(scan_block, ctx.loop->body);
}

// Helper: count distinct Var references in an Expr (for ordering simple bounds before relational).
void collect_var_names_expr(const Expr& e, std::set<std::string>& out, uint32_t depth = 0) {
    if (depth > 64u) return;
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Var>) {
                out.insert(node.name);
            } else if constexpr (std::is_same_v<T, Expr::Unary> ||
                                 std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::Deref>) {
                if (node.operand) collect_var_names_expr(*node.operand, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) collect_var_names_expr(*node.lhs, out, depth + 1);
                if (node.rhs) collect_var_names_expr(*node.rhs, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) collect_var_names_expr(*node.slice, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecLen>) {
                if (node.vec) collect_var_names_expr(*node.vec, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) collect_var_names_expr(*node.buf, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) collect_var_names_expr(*node.slice, out, depth + 1);
                if (node.index) collect_var_names_expr(*node.index, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecGet>) {
                if (node.vec) collect_var_names_expr(*node.vec, out, depth + 1);
                if (node.index) collect_var_names_expr(*node.index, out, depth + 1);
            }
        },
        e.node);
}

bool expr_has_mul_or_add(const Expr& e, uint32_t depth = 0) {
    if (depth > 64u) return false;
    return std::visit(
        [&](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.op == BinaryOp::Add || node.op == BinaryOp::Sub ||
                    node.op == BinaryOp::Mul || node.op == BinaryOp::Div ||
                    node.op == BinaryOp::Rem) {
                    return true;
                }
                return (node.lhs && expr_has_mul_or_add(*node.lhs, depth + 1)) ||
                       (node.rhs && expr_has_mul_or_add(*node.rhs, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                return node.operand && expr_has_mul_or_add(*node.operand, depth + 1);
            } else {
                return false;
            }
        },
        e.node);
}

int invariant_sort_rank(const Expr& e) {
    std::set<std::string> vars;
    collect_var_names_expr(e, vars);
    const bool has_arith = expr_has_mul_or_add(e);
    if (!has_arith && vars.size() <= 1) {
        return 0;  // Single-variable constant bound (e.g. i >= 0)
    }
    if (!has_arith && vars.size() == 2) {
        return 1;  // Simple two-term bound (e.g. i <= n, i <= slice_len(s))
    }
    if (!has_arith) {
        return 2;
    }
    return 3;  // Arithmetic / relational invariants (e.g. acc == 2 * i, i + j == n)
}

// ============================================================================
// Z3 Expr -> Canonical Telos IR Expr Translator (LIA + Bool)
// ============================================================================

struct LinearForm {
    __int128 constant = 0;
    std::map<std::string, __int128> coeffs;
};

bool try_extract_z3_int128(const z3::expr& e, __int128& out) {
    if (!e.is_numeral()) {
        return false;
    }
    int64_t i64_val = 0;
    if (Z3_get_numeral_int64(e.ctx(), e, &i64_val)) {
        out = static_cast<__int128>(i64_val);
        return true;
    }
    uint64_t u64_val = 0;
    if (Z3_get_numeral_uint64(e.ctx(), e, &u64_val)) {
        out = static_cast<__int128>(u64_val);
        return true;
    }
    // Parse decimal string for values outside int64/uint64 (e.g., negative large)
    const char* s = Z3_get_numeral_string(e.ctx(), e);
    if (s == nullptr || *s == '\0') {
        return false;
    }
    std::string_view sv(s);
    bool neg = false;
    if (sv.front() == '-') {
        neg = true;
        sv.remove_prefix(1);
    }
    if (sv.empty()) {
        return false;
    }
    __int128 acc = 0;
    for (char c : sv) {
        if (c < '0' || c > '9') {
            return false;
        }
        if (acc > (static_cast<__int128>(1) << 120)) {
            return false;
        }
        acc = acc * 10 + (c - '0');
    }
    out = neg ? -acc : acc;
    return true;
}

bool symbol_is_known(const std::string& name,
                     const std::unordered_map<std::string, TelosType>& var_types,
                     TypeKind& out_kind) {
    if (name.starts_with(kSliceLenPrefix)) {
        const std::string base = name.substr(kSliceLenPrefix.size());
        if (var_types.contains(base)) {
            out_kind = TypeKind::I64;
            return true;
        }
        return false;
    }
    if (name.starts_with(kVecLenPrefix)) {
        const std::string base = name.substr(kVecLenPrefix.size());
        if (var_types.contains(base)) {
            out_kind = TypeKind::I64;
            return true;
        }
        return false;
    }
    if (name.starts_with(kBufLenPrefix)) {
        const std::string base = name.substr(kBufLenPrefix.size());
        if (var_types.contains(base)) {
            out_kind = TypeKind::I64;
            return true;
        }
        return false;
    }
    auto it = var_types.find(name);
    if (it != var_types.end()) {
        out_kind = it->second.kind;
        return true;
    }
    return false;
}

std::optional<Expr> make_symbol_expr(const std::string& name,
                                     TypeKind target_kind,
                                     const std::unordered_map<std::string, TelosType>& var_types) {
    if (name.starts_with(kSliceLenPrefix)) {
        const std::string base = name.substr(kSliceLenPrefix.size());
        if (!var_types.contains(base)) return std::nullopt;
        Expr e = Expr::make_slice_len(Expr::make_var(base));
        if (target_kind != TypeKind::I64) {
            return Expr::make_cast(TelosType{target_kind}, std::move(e));
        }
        return e;
    }
    if (name.starts_with(kVecLenPrefix)) {
        const std::string base = name.substr(kVecLenPrefix.size());
        if (!var_types.contains(base)) return std::nullopt;
        Expr e = Expr::make_vec_len(Expr::make_var(base));
        if (target_kind != TypeKind::I64) {
            return Expr::make_cast(TelosType{target_kind}, std::move(e));
        }
        return e;
    }
    if (name.starts_with(kBufLenPrefix)) {
        const std::string base = name.substr(kBufLenPrefix.size());
        if (!var_types.contains(base)) return std::nullopt;
        Expr e = Expr::make_buf_len(Expr::make_var(base));
        if (target_kind != TypeKind::I64) {
            return Expr::make_cast(TelosType{target_kind}, std::move(e));
        }
        return e;
    }
    auto it = var_types.find(name);
    if (it == var_types.end()) {
        return std::nullopt;
    }
    Expr v = Expr::make_var(name);
    if (it->second.kind != target_kind) {
        if (is_scalar_int_kind(it->second.kind) && is_houdini_int_kind(target_kind)) {
            return Expr::make_cast(TelosType{target_kind}, std::move(v));
        }
        return std::nullopt;
    }
    return v;
}

bool extract_linear_form(const z3::expr& e,
                         __int128 scale,
                         LinearForm& out,
                         const std::unordered_map<std::string, TelosType>& var_types,
                         uint32_t depth = 0) {
    if (depth > 64u || !e.is_app()) {
        return false;
    }
    const Z3_decl_kind dk = e.decl().decl_kind();
    if (dk == Z3_OP_ANUM) {
        __int128 v = 0;
        if (!try_extract_z3_int128(e, v)) return false;
        out.constant += scale * v;
        return true;
    }
    if (dk == Z3_OP_UNINTERPRETED && e.num_args() == 0) {
        const std::string name = e.decl().name().str();
        TypeKind tk = TypeKind::Void;
        if (!symbol_is_known(name, var_types, tk) || !is_scalar_int_kind(tk)) {
            return false;
        }
        out.coeffs[name] += scale;
        return true;
    }
    if (dk == Z3_OP_UMINUS && e.num_args() == 1) {
        return extract_linear_form(e.arg(0), -scale, out, var_types, depth + 1);
    }
    if (dk == Z3_OP_ADD) {
        for (unsigned i = 0; i < e.num_args(); ++i) {
            if (!extract_linear_form(e.arg(i), scale, out, var_types, depth + 1)) {
                return false;
            }
        }
        return true;
    }
    if (dk == Z3_OP_SUB && e.num_args() >= 1) {
        if (!extract_linear_form(e.arg(0), scale, out, var_types, depth + 1)) {
            return false;
        }
        for (unsigned i = 1; i < e.num_args(); ++i) {
            if (!extract_linear_form(e.arg(i), -scale, out, var_types, depth + 1)) {
                return false;
            }
        }
        return true;
    }
    if (dk == Z3_OP_MUL && e.num_args() == 2) {
        __int128 c = 0;
        if (try_extract_z3_int128(e.arg(0), c)) {
            return extract_linear_form(e.arg(1), scale * c, out, var_types, depth + 1);
        }
        if (try_extract_z3_int128(e.arg(1), c)) {
            return extract_linear_form(e.arg(0), scale * c, out, var_types, depth + 1);
        }
        return false;
    }
    return false;
}

bool collect_z3_arith_var_kinds(const z3::expr& e,
                                const std::unordered_map<std::string, TelosType>& var_types,
                                std::set<TypeKind>& kinds,
                                uint32_t depth = 0) {
    if (depth > 64u || !e.is_app()) {
        return false;
    }
    const Z3_decl_kind dk = e.decl().decl_kind();
    if (dk == Z3_OP_UNINTERPRETED && e.num_args() == 0) {
        const std::string name = e.decl().name().str();
        TypeKind tk = TypeKind::Void;
        if (!symbol_is_known(name, var_types, tk)) {
            return false;
        }
        if (is_scalar_int_kind(tk)) {
            kinds.insert(tk);
        }
        return true;
    }
    for (unsigned i = 0; i < e.num_args(); ++i) {
        if (!collect_z3_arith_var_kinds(e.arg(i), var_types, kinds, depth + 1)) {
            return false;
        }
    }
    return true;
}

TypeKind pick_target_int_kind(const std::set<TypeKind>& kinds) {
    if (kinds.size() == 1) {
        const TypeKind only = *kinds.begin();
        if (is_houdini_int_kind(only)) {
            return only;
        }
    }
    return TypeKind::I64;
}

BinaryOp flip_cmp_op(BinaryOp op) noexcept {
    switch (op) {
        case BinaryOp::Lt: return BinaryOp::Gt;
        case BinaryOp::Lte: return BinaryOp::Gte;
        case BinaryOp::Gt: return BinaryOp::Lt;
        case BinaryOp::Gte: return BinaryOp::Lte;
        case BinaryOp::Eq: return BinaryOp::Eq;
        case BinaryOp::Neq: return BinaryOp::Neq;
        default: return op;
    }
}

std::optional<BinaryOp> negate_cmp_op(BinaryOp op) noexcept {
    switch (op) {
        case BinaryOp::Lt: return BinaryOp::Gte;
        case BinaryOp::Lte: return BinaryOp::Gt;
        case BinaryOp::Gt: return BinaryOp::Lte;
        case BinaryOp::Gte: return BinaryOp::Lt;
        case BinaryOp::Eq: return BinaryOp::Neq;
        case BinaryOp::Neq: return BinaryOp::Eq;
        default: return std::nullopt;
    }
}

std::optional<Expr> build_sum_side(const std::vector<std::pair<std::string, __int128>>& terms,
                                   __int128 pos_const,
                                   TypeKind target_kind,
                                   const std::unordered_map<std::string, TelosType>& var_types) {
    std::vector<Expr> parts;
    parts.reserve(terms.size() + (pos_const > 0 ? 1u : 0u));
    for (const auto& [name, coeff] : terms) {
        auto sym = make_symbol_expr(name, target_kind, var_types);
        if (!sym.has_value()) {
            return std::nullopt;
        }
        if (coeff == 1) {
            parts.push_back(std::move(*sym));
        } else {
            auto clit = make_int_lit_for_kind(target_kind, coeff);
            if (!clit.has_value()) {
                return std::nullopt;
            }
            parts.push_back(Expr::make_binary(BinaryOp::Mul, std::move(*clit), std::move(*sym)));
        }
    }
    if (pos_const > 0) {
        auto clit = make_int_lit_for_kind(target_kind, pos_const);
        if (!clit.has_value()) {
            return std::nullopt;
        }
        parts.push_back(std::move(*clit));
    }
    if (parts.empty()) {
        return make_int_lit_for_kind(target_kind, 0);
    }
    Expr acc = std::move(parts[0]);
    for (size_t i = 1; i < parts.size(); ++i) {
        acc = Expr::make_binary(BinaryOp::Add, std::move(acc), std::move(parts[i]));
    }
    return acc;
}

std::optional<Expr> translate_z3_arith(const z3::expr& e,
                                       TypeKind target_kind,
                                       const std::unordered_map<std::string, TelosType>& var_types,
                                       uint32_t depth = 0) {
    if (depth > 64u || !e.is_app()) {
        return std::nullopt;
    }
    const Z3_decl_kind dk = e.decl().decl_kind();
    if (dk == Z3_OP_ANUM) {
        __int128 v = 0;
        if (!try_extract_z3_int128(e, v)) {
            return std::nullopt;
        }
        if (v < 0 && detail::is_signed_int(target_kind)) {
            if (auto lit = make_int_lit_for_kind(target_kind, v); lit.has_value()) {
                return lit;
            }
        }
        return make_int_lit_for_kind(target_kind, v);
    }
    if (dk == Z3_OP_UNINTERPRETED && e.num_args() == 0) {
        return make_symbol_expr(e.decl().name().str(), target_kind, var_types);
    }
    if (dk == Z3_OP_UMINUS && e.num_args() == 1) {
        if (!detail::is_signed_int(target_kind)) {
            return std::nullopt;
        }
        __int128 v = 0;
        if (try_extract_z3_int128(e.arg(0), v)) {
            return make_int_lit_for_kind(target_kind, -v);
        }
        auto inner = translate_z3_arith(e.arg(0), target_kind, var_types, depth + 1);
        if (!inner.has_value()) return std::nullopt;
        return Expr::make_unary(UnaryOp::Neg, std::move(*inner));
    }
    if (dk == Z3_OP_ADD && e.num_args() >= 2) {
        auto acc = translate_z3_arith(e.arg(0), target_kind, var_types, depth + 1);
        if (!acc.has_value()) return std::nullopt;
        for (unsigned i = 1; i < e.num_args(); ++i) {
            auto rhs = translate_z3_arith(e.arg(i), target_kind, var_types, depth + 1);
            if (!rhs.has_value()) return std::nullopt;
            acc = Expr::make_binary(BinaryOp::Add, std::move(*acc), std::move(*rhs));
        }
        return acc;
    }
    if (dk == Z3_OP_SUB && e.num_args() >= 2) {
        auto acc = translate_z3_arith(e.arg(0), target_kind, var_types, depth + 1);
        if (!acc.has_value()) return std::nullopt;
        for (unsigned i = 1; i < e.num_args(); ++i) {
            auto rhs = translate_z3_arith(e.arg(i), target_kind, var_types, depth + 1);
            if (!rhs.has_value()) return std::nullopt;
            acc = Expr::make_binary(BinaryOp::Sub, std::move(*acc), std::move(*rhs));
        }
        return acc;
    }
    if (dk == Z3_OP_MUL && e.num_args() >= 2) {
        auto acc = translate_z3_arith(e.arg(0), target_kind, var_types, depth + 1);
        if (!acc.has_value()) return std::nullopt;
        for (unsigned i = 1; i < e.num_args(); ++i) {
            auto rhs = translate_z3_arith(e.arg(i), target_kind, var_types, depth + 1);
            if (!rhs.has_value()) return std::nullopt;
            acc = Expr::make_binary(BinaryOp::Mul, std::move(*acc), std::move(*rhs));
        }
        return acc;
    }
    if ((dk == Z3_OP_IDIV || dk == Z3_OP_MOD) && e.num_args() == 2) {
        // Only allow positive constant divisor so Euclidean div/mod matches C/Telos on >=0
        __int128 divisor = 0;
        if (!try_extract_z3_int128(e.arg(1), divisor) || divisor <= 0) {
            return std::nullopt;
        }
        auto lhs = translate_z3_arith(e.arg(0), target_kind, var_types, depth + 1);
        auto rhs = make_int_lit_for_kind(target_kind, divisor);
        if (!lhs.has_value() || !rhs.has_value()) return std::nullopt;
        return Expr::make_binary(
            dk == Z3_OP_IDIV ? BinaryOp::Div : BinaryOp::Rem,
            std::move(*lhs),
            std::move(*rhs));
    }
    return std::nullopt;
}

std::optional<Expr> translate_z3_int_cmp(const z3::expr& lhs_z3,
                                         const z3::expr& rhs_z3,
                                         BinaryOp op,
                                         const std::unordered_map<std::string, TelosType>& var_types,
                                         uint32_t depth) {
    std::set<TypeKind> kinds;
    if (!collect_z3_arith_var_kinds(lhs_z3, var_types, kinds) ||
        !collect_z3_arith_var_kinds(rhs_z3, var_types, kinds)) {
        return std::nullopt;
    }
    const TypeKind target_kind = pick_target_int_kind(kinds);

    // Attempt clean linear normalization: move negative terms to the opposite side so
    // `(+ acc (* (- 2) i)) == 0` becomes `(eq (var acc) (mul (i64 2) (var i)))`!
    LinearForm lf;
    if (extract_linear_form(lhs_z3, 1, lf, var_types) &&
        extract_linear_form(rhs_z3, -1, lf, var_types)) {
        std::vector<std::pair<std::string, __int128>> pos_terms;
        std::vector<std::pair<std::string, __int128>> neg_terms;
        for (const auto& [name, coeff] : lf.coeffs) {
            if (coeff > 0) {
                pos_terms.emplace_back(name, coeff);
            } else if (coeff < 0) {
                neg_terms.emplace_back(name, -coeff);
            }
        }
        // Special case: pure constant comparison (no remaining vars)
        if (pos_terms.empty() && neg_terms.empty()) {
            bool res = false;
            switch (op) {
                case BinaryOp::Eq:  res = (lf.constant == 0); break;
                case BinaryOp::Neq: res = (lf.constant != 0); break;
                case BinaryOp::Lt:  res = (lf.constant < 0);  break;
                case BinaryOp::Lte: res = (lf.constant <= 0); break;
                case BinaryOp::Gt:  res = (lf.constant > 0);  break;
                case BinaryOp::Gte: res = (lf.constant >= 0); break;
                default: return std::nullopt;
            }
            return Expr::make_bool(res);
        }

        __int128 pos_c = lf.constant > 0 ? lf.constant : 0;
        __int128 neg_c = lf.constant < 0 ? -lf.constant : 0;

        // If pos side has NO variables (just constant) and neg side HAS variables,
        // flip so variables appear on LHS: e.g. `0 <= i` -> `i >= 0`!
        if (pos_terms.empty() && !neg_terms.empty()) {
            std::swap(pos_terms, neg_terms);
            std::swap(pos_c, neg_c);
            op = flip_cmp_op(op);
        }

        // If a negative constant makes unsigned impossible, fall through or flip:
        auto lhs_e = build_sum_side(pos_terms, pos_c, target_kind, var_types);
        auto rhs_e = build_sum_side(neg_terms, neg_c, target_kind, var_types);
        if (lhs_e.has_value() && rhs_e.has_value()) {
            return Expr::make_binary(op, std::move(*lhs_e), std::move(*rhs_e));
        }
    }

    // Fallback: direct recursive arithmetic translation
    auto lhs_e = translate_z3_arith(lhs_z3, target_kind, var_types, depth + 1);
    auto rhs_e = translate_z3_arith(rhs_z3, target_kind, var_types, depth + 1);
    if (!lhs_e.has_value() || !rhs_e.has_value()) {
        return std::nullopt;
    }
    return Expr::make_binary(op, std::move(*lhs_e), std::move(*rhs_e));
}

std::optional<Expr> translate_z3_bool(const z3::expr& e,
                                      const std::unordered_map<std::string, TelosType>& var_types,
                                      uint32_t depth = 0) {
    if (depth > 64u || !e.is_app()) {
        return std::nullopt;
    }
    const Z3_decl_kind dk = e.decl().decl_kind();
    switch (dk) {
        case Z3_OP_TRUE:
            return Expr::make_bool(true);
        case Z3_OP_FALSE:
            return Expr::make_bool(false);
        case Z3_OP_UNINTERPRETED:
            if (e.num_args() == 0) {
                const std::string name = e.decl().name().str();
                auto it = var_types.find(name);
                if (it != var_types.end() && it->second.kind == TypeKind::Bool) {
                    return Expr::make_var(name);
                }
            }
            return std::nullopt;
        case Z3_OP_NOT: {
            if (e.num_args() != 1) return std::nullopt;
            const z3::expr inner = e.arg(0);
            if (inner.is_app()) {
                const Z3_decl_kind idk = inner.decl().decl_kind();
                if (idk == Z3_OP_NOT && inner.num_args() == 1) {
                    return translate_z3_bool(inner.arg(0), var_types, depth + 1);
                }
                if (inner.num_args() == 2 && inner.arg(0).is_int() && inner.arg(1).is_int()) {
                    std::optional<BinaryOp> inner_op;
                    if (idk == Z3_OP_LE) inner_op = BinaryOp::Lte;
                    else if (idk == Z3_OP_LT) inner_op = BinaryOp::Lt;
                    else if (idk == Z3_OP_GE) inner_op = BinaryOp::Gte;
                    else if (idk == Z3_OP_GT) inner_op = BinaryOp::Gt;
                    else if (idk == Z3_OP_EQ) inner_op = BinaryOp::Eq;
                    if (inner_op.has_value()) {
                        if (auto neg_op = negate_cmp_op(*inner_op); neg_op.has_value()) {
                            return translate_z3_int_cmp(
                                inner.arg(0), inner.arg(1), *neg_op, var_types, depth + 1);
                        }
                    }
                }
            }
            auto sub = translate_z3_bool(inner, var_types, depth + 1);
            if (!sub.has_value()) return std::nullopt;
            return Expr::make_unary(UnaryOp::Not, std::move(*sub));
        }
        case Z3_OP_AND: {
            if (e.num_args() == 0) return Expr::make_bool(true);
            auto acc = translate_z3_bool(e.arg(0), var_types, depth + 1);
            if (!acc.has_value()) return std::nullopt;
            for (unsigned i = 1; i < e.num_args(); ++i) {
                auto rhs = translate_z3_bool(e.arg(i), var_types, depth + 1);
                if (!rhs.has_value()) return std::nullopt;
                acc = Expr::make_binary(BinaryOp::And, std::move(*acc), std::move(*rhs));
            }
            return acc;
        }
        case Z3_OP_OR: {
            if (e.num_args() == 0) return Expr::make_bool(false);
            auto acc = translate_z3_bool(e.arg(0), var_types, depth + 1);
            if (!acc.has_value()) return std::nullopt;
            for (unsigned i = 1; i < e.num_args(); ++i) {
                auto rhs = translate_z3_bool(e.arg(i), var_types, depth + 1);
                if (!rhs.has_value()) return std::nullopt;
                acc = Expr::make_binary(BinaryOp::Or, std::move(*acc), std::move(*rhs));
            }
            return acc;
        }
        case Z3_OP_IMPLIES: {
            if (e.num_args() != 2) return std::nullopt;
            auto a = translate_z3_bool(e.arg(0), var_types, depth + 1);
            auto b = translate_z3_bool(e.arg(1), var_types, depth + 1);
            if (!a.has_value() || !b.has_value()) return std::nullopt;
            return Expr::make_binary(
                BinaryOp::Or,
                Expr::make_unary(UnaryOp::Not, std::move(*a)),
                std::move(*b));
        }
        case Z3_OP_XOR: {
            if (e.num_args() != 2) return std::nullopt;
            auto a = translate_z3_bool(e.arg(0), var_types, depth + 1);
            auto b = translate_z3_bool(e.arg(1), var_types, depth + 1);
            if (!a.has_value() || !b.has_value()) return std::nullopt;
            return Expr::make_binary(BinaryOp::Neq, std::move(*a), std::move(*b));
        }
        case Z3_OP_ITE: {
            if (e.num_args() != 3 || !e.is_bool()) return std::nullopt;
            auto c = translate_z3_bool(e.arg(0), var_types, depth + 1);
            auto t = translate_z3_bool(e.arg(1), var_types, depth + 1);
            auto f = translate_z3_bool(e.arg(2), var_types, depth + 1);
            if (!c.has_value() || !t.has_value() || !f.has_value()) return std::nullopt;
            Expr branch_t = Expr::make_binary(BinaryOp::And, c->clone(), std::move(*t));
            Expr branch_f = Expr::make_binary(
                BinaryOp::And,
                Expr::make_unary(UnaryOp::Not, std::move(*c)),
                std::move(*f));
            return Expr::make_binary(BinaryOp::Or, std::move(branch_t), std::move(branch_f));
        }
        case Z3_OP_EQ:
        case Z3_OP_IFF: {
            if (e.num_args() != 2) return std::nullopt;
            if (e.arg(0).is_bool() && e.arg(1).is_bool()) {
                auto a = translate_z3_bool(e.arg(0), var_types, depth + 1);
                auto b = translate_z3_bool(e.arg(1), var_types, depth + 1);
                if (!a.has_value() || !b.has_value()) return std::nullopt;
                return Expr::make_binary(BinaryOp::Eq, std::move(*a), std::move(*b));
            }
            if (e.arg(0).is_int() && e.arg(1).is_int()) {
                return translate_z3_int_cmp(e.arg(0), e.arg(1), BinaryOp::Eq, var_types, depth + 1);
            }
            return std::nullopt;
        }
        case Z3_OP_DISTINCT: {
            if (e.num_args() < 2) return std::nullopt;
            std::optional<Expr> acc;
            for (unsigned i = 0; i < e.num_args(); ++i) {
                for (unsigned j = i + 1; j < e.num_args(); ++j) {
                    std::optional<Expr> pair_e;
                    if (e.arg(i).is_bool() && e.arg(j).is_bool()) {
                        auto a = translate_z3_bool(e.arg(i), var_types, depth + 1);
                        auto b = translate_z3_bool(e.arg(j), var_types, depth + 1);
                        if (a.has_value() && b.has_value()) {
                            pair_e = Expr::make_binary(BinaryOp::Neq, std::move(*a), std::move(*b));
                        }
                    } else if (e.arg(i).is_int() && e.arg(j).is_int()) {
                        pair_e = translate_z3_int_cmp(
                            e.arg(i), e.arg(j), BinaryOp::Neq, var_types, depth + 1);
                    }
                    if (!pair_e.has_value()) return std::nullopt;
                    acc = acc.has_value()
                              ? Expr::make_binary(BinaryOp::And, std::move(*acc), std::move(*pair_e))
                              : std::move(*pair_e);
                }
            }
            return acc;
        }
        case Z3_OP_LE:
            if (e.num_args() == 2 && e.arg(0).is_int() && e.arg(1).is_int()) {
                return translate_z3_int_cmp(e.arg(0), e.arg(1), BinaryOp::Lte, var_types, depth + 1);
            }
            return std::nullopt;
        case Z3_OP_LT:
            if (e.num_args() == 2 && e.arg(0).is_int() && e.arg(1).is_int()) {
                return translate_z3_int_cmp(e.arg(0), e.arg(1), BinaryOp::Lt, var_types, depth + 1);
            }
            return std::nullopt;
        case Z3_OP_GE:
            if (e.num_args() == 2 && e.arg(0).is_int() && e.arg(1).is_int()) {
                return translate_z3_int_cmp(e.arg(0), e.arg(1), BinaryOp::Gte, var_types, depth + 1);
            }
            return std::nullopt;
        case Z3_OP_GT:
            if (e.num_args() == 2 && e.arg(0).is_int() && e.arg(1).is_int()) {
                return translate_z3_int_cmp(e.arg(0), e.arg(1), BinaryOp::Gt, var_types, depth + 1);
            }
            return std::nullopt;
        default:
            return std::nullopt;
    }
}

void collect_z3_conjuncts(const z3::expr& e, std::vector<z3::expr>& out, uint32_t depth = 0) {
    if (depth > 64u) {
        out.push_back(e);
        return;
    }
    if (e.is_app() && e.decl().decl_kind() == Z3_OP_AND) {
        for (unsigned i = 0; i < e.num_args(); ++i) {
            collect_z3_conjuncts(e.arg(i), out, depth + 1);
        }
        return;
    }
    out.push_back(e);
}

// ============================================================================
// Tier 1: Fast Houdini Template Mining + BitVector Fixed-Point Pruning
// ============================================================================

struct BvVal {
    TelosType type{TypeKind::Void};
    std::optional<z3::expr> expr;
    std::optional<z3::expr> len;  // bv64 >= 0 for Slice / MutSlice / Buf / StackBuf / Vec
};

struct BvEnv {
    std::vector<std::unordered_map<std::string, BvVal>> scopes;

    void push_scope() { scopes.emplace_back(); }
    void pop_scope() { scopes.pop_back(); }

    const BvVal* lookup(const std::string& name) const {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) return &found->second;
        }
        return nullptr;
    }

    BvVal* lookup_mut(const std::string& name) {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) return &found->second;
        }
        return nullptr;
    }

    bool assign(const std::string& name, BvVal v) {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) {
                found->second = std::move(v);
                return true;
            }
        }
        return false;
    }
};

class BvEvaluator {
public:
    explicit BvEvaluator(z3::context& zctx) : ctx_(zctx) {}

    BvVal make_fresh(const std::string& prefix, const TelosType& ty, z3::expr& pc) {
        BvVal v;
        v.type = ty;
        const std::string sym =
            prefix + "_" + std::to_string(++fresh_id_);
        if (auto sc = detail::z3_scalar_const(ctx_, sym, ty.kind); sc.has_value()) {
            v.expr = std::move(*sc);
            return v;
        }
        const TelosType* u = unwrap_ptr_like(ty);
        if (u != nullptr &&
            (u->kind == TypeKind::Slice || u->kind == TypeKind::MutSlice ||
             u->kind == TypeKind::Buf || u->kind == TypeKind::StackBuf ||
             u->kind == TypeKind::Vec)) {
            if (u->kind == TypeKind::StackBuf) {
                v.len = ctx_.bv_val(static_cast<uint64_t>(u->array_len), 64);
            } else {
                z3::expr l = ctx_.bv_const((sym + "_len").c_str(), 64);
                pc = pc && z3::sge(l, ctx_.bv_val(0, 64));
                v.len = std::move(l);
            }
        }
        return v;
    }

    BvVal eval_expr(const Expr& expr, BvEnv& env, z3::expr& pc, uint32_t depth = 0) {
        if (depth > 64u) {
            return BvVal{};
        }
        return std::visit(
            [&](const auto& node) -> BvVal {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool>) {
                    return BvVal{TelosType{TypeKind::Bool}, ctx_.bool_val(node.value), std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                    return BvVal{TelosType{TypeKind::I32},
                                 ctx_.bv_val(static_cast<uint32_t>(node.value), 32), std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                    return BvVal{TelosType{TypeKind::I64},
                                 ctx_.bv_val(static_cast<uint64_t>(node.value), 64), std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                    return BvVal{TelosType{TypeKind::U32}, ctx_.bv_val(node.value, 32), std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                    return BvVal{TelosType{TypeKind::U64}, ctx_.bv_val(node.value, 64), std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    if (const BvVal* found = env.lookup(node.name)) {
                        return *found;
                    }
                    return BvVal{};
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (!node.slice) return BvVal{};
                    BvVal sv = eval_expr(*node.slice, env, pc, depth + 1);
                    if (sv.len.has_value()) {
                        return BvVal{TelosType{TypeKind::I64}, sv.len, std::nullopt};
                    }
                    return BvVal{};
                } else if constexpr (std::is_same_v<T, Expr::VecLen>) {
                    if (!node.vec) return BvVal{};
                    BvVal vv = eval_expr(*node.vec, env, pc, depth + 1);
                    if (vv.len.has_value()) {
                        return BvVal{TelosType{TypeKind::I64}, vv.len, std::nullopt};
                    }
                    return BvVal{};
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (!node.buf) return BvVal{};
                    BvVal bv = eval_expr(*node.buf, env, pc, depth + 1);
                    if (bv.len.has_value()) {
                        return BvVal{TelosType{TypeKind::I64}, bv.len, std::nullopt};
                    }
                    return BvVal{};
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex> ||
                                     std::is_same_v<T, Expr::VecGet>) {
                    const Expr* container = nullptr;
                    if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                        container = node.slice.get();
                    } else {
                        container = node.vec.get();
                    }
                    if (container == nullptr) return BvVal{};
                    BvVal cv = eval_expr(*container, env, pc, depth + 1);
                    const TelosType* u = unwrap_ptr_like(cv.type);
                    if (u != nullptr && u->elem != nullptr) {
                        return make_fresh("elem", *u->elem, pc);
                    }
                    return BvVal{};
                } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                    BvVal v;
                    v.type = TelosType::make_vec(node.elem_type);
                    v.len = ctx_.bv_val(0, 64);
                    return v;
                } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                    if (node.vec) {
                        if (const auto* vv = std::get_if<Expr::Var>(&node.vec->node)) {
                            if (BvVal* slot = env.lookup_mut(vv->name);
                                slot != nullptr && slot->len.has_value()) {
                                slot->len = *slot->len + ctx_.bv_val(1, 64);
                            }
                        }
                    }
                    return BvVal{};
                } else if constexpr (std::is_same_v<T, Expr::VecPop> ||
                                     std::is_same_v<T, Expr::VecRemove>) {
                    if (node.vec) {
                        if (const auto* vv = std::get_if<Expr::Var>(&node.vec->node)) {
                            if (BvVal* slot = env.lookup_mut(vv->name);
                                slot != nullptr && slot->len.has_value()) {
                                slot->len = z3::ite(
                                    z3::sgt(*slot->len, ctx_.bv_val(0, 64)),
                                    *slot->len - ctx_.bv_val(1, 64),
                                    ctx_.bv_val(0, 64));
                            }
                        }
                    }
                    return BvVal{};
                } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                    if (!node.operand) return BvVal{};
                    BvVal op = eval_expr(*node.operand, env, pc, depth + 1);
                    if (!op.expr.has_value()) {
                        return make_fresh("cast", node.target_type, pc);
                    }
                    const unsigned src_w = detail::int_bit_width(op.type.kind);
                    const unsigned dst_w = detail::int_bit_width(node.target_type.kind);
                    if (src_w > 0 && dst_w > 0) {
                        z3::expr e = *op.expr;
                        if (dst_w > src_w) {
                            e = detail::is_signed_int(op.type.kind)
                                    ? z3::sext(e, dst_w - src_w)
                                    : z3::zext(e, dst_w - src_w);
                        } else if (dst_w < src_w) {
                            e = e.extract(dst_w - 1, 0);
                        }
                        return BvVal{node.target_type, std::move(e), std::nullopt};
                    }
                    return make_fresh("cast", node.target_type, pc);
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (!node.operand) return BvVal{};
                    BvVal op = eval_expr(*node.operand, env, pc, depth + 1);
                    if (!op.expr.has_value()) return BvVal{};
                    switch (node.op) {
                        case UnaryOp::Not:
                            return BvVal{TelosType{TypeKind::Bool}, !(*op.expr), std::nullopt};
                        case UnaryOp::Neg:
                            return BvVal{op.type, -(*op.expr), std::nullopt};
                        case UnaryOp::BitNot:
                            return BvVal{op.type, ~(*op.expr), std::nullopt};
                        default:
                            return BvVal{};
                    }
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (!node.lhs || !node.rhs) return BvVal{};
                    BvVal l = eval_expr(*node.lhs, env, pc, depth + 1);
                    BvVal r = eval_expr(*node.rhs, env, pc, depth + 1);
                    if (!l.expr.has_value() || !r.expr.has_value()) return BvVal{};
                    const z3::expr a = *l.expr;
                    const z3::expr b = *r.expr;
                    const bool is_u = detail::is_unsigned_int(l.type.kind);
                    switch (node.op) {
                        case BinaryOp::Add: return BvVal{l.type, a + b, std::nullopt};
                        case BinaryOp::Sub: return BvVal{l.type, a - b, std::nullopt};
                        case BinaryOp::Mul: return BvVal{l.type, a * b, std::nullopt};
                        case BinaryOp::Div:
                            return BvVal{l.type, is_u ? z3::udiv(a, b) : (a / b), std::nullopt};
                        case BinaryOp::Rem:
                            return BvVal{l.type, is_u ? z3::urem(a, b) : z3::srem(a, b), std::nullopt};
                        case BinaryOp::BitAnd: return BvVal{l.type, a & b, std::nullopt};
                        case BinaryOp::BitOr:  return BvVal{l.type, a | b, std::nullopt};
                        case BinaryOp::BitXor: return BvVal{l.type, a ^ b, std::nullopt};
                        case BinaryOp::Shl:    return BvVal{l.type, z3::shl(a, b), std::nullopt};
                        case BinaryOp::Shr:
                            return BvVal{l.type, is_u ? z3::lshr(a, b) : z3::ashr(a, b), std::nullopt};
                        case BinaryOp::Eq:  return BvVal{TelosType{TypeKind::Bool}, a == b, std::nullopt};
                        case BinaryOp::Neq: return BvVal{TelosType{TypeKind::Bool}, a != b, std::nullopt};
                        case BinaryOp::Lt:
                            return BvVal{TelosType{TypeKind::Bool}, is_u ? z3::ult(a, b) : z3::slt(a, b), std::nullopt};
                        case BinaryOp::Lte:
                            return BvVal{TelosType{TypeKind::Bool}, is_u ? z3::ule(a, b) : z3::sle(a, b), std::nullopt};
                        case BinaryOp::Gt:
                            return BvVal{TelosType{TypeKind::Bool}, is_u ? z3::ugt(a, b) : z3::sgt(a, b), std::nullopt};
                        case BinaryOp::Gte:
                            return BvVal{TelosType{TypeKind::Bool}, is_u ? z3::uge(a, b) : z3::sge(a, b), std::nullopt};
                        case BinaryOp::And: return BvVal{TelosType{TypeKind::Bool}, a && b, std::nullopt};
                        case BinaryOp::Or:  return BvVal{TelosType{TypeKind::Bool}, a || b, std::nullopt};
                    }
                    return BvVal{};
                } else {
                    return BvVal{};
                }
            },
            expr.node);
    }

    static BvVal ite_bvval(const z3::expr& cond, const BvVal& t, const BvVal& f) {
        BvVal out = t;
        if (t.expr.has_value() && f.expr.has_value()) {
            out.expr = z3::ite(cond, *t.expr, *f.expr);
        } else {
            out.expr = std::nullopt;
        }
        if (t.len.has_value() && f.len.has_value()) {
            out.len = z3::ite(cond, *t.len, *f.len);
        } else {
            out.len = std::nullopt;
        }
        return out;
    }

    // Returns true if block unconditionally terminates via Return.
    bool exec_block(const std::vector<Stmt>& stmts, BvEnv& env, z3::expr& pc, uint32_t depth = 0) {
        if (depth > 32u) return false;
        for (const auto& s : stmts) {
            if (exec_stmt(s, env, pc, depth)) {
                return true;
            }
        }
        return false;
    }

    bool exec_stmt(const Stmt& stmt, BvEnv& env, z3::expr& pc, uint32_t depth = 0) {
        return std::visit(
            [&](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    BvVal v;
                    if (node.init.has_value()) {
                        v = eval_expr(*node.init, env, pc);
                    }
                    if (!v.expr.has_value() && !v.len.has_value()) {
                        v = make_fresh("let_" + detail::sanitize_ident(node.name), node.type, pc);
                    } else {
                        v.type = node.type;
                    }
                    env.scopes.back().insert_or_assign(node.name, std::move(v));
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    BvVal v = eval_expr(node.value, env, pc);
                    if (const BvVal* existing = env.lookup(node.name)) {
                        if (!v.expr.has_value() && !v.len.has_value()) {
                            v = make_fresh("asg_" + detail::sanitize_ident(node.name), existing->type, pc);
                        } else {
                            v.type = existing->type;
                        }
                        env.assign(node.name, std::move(v));
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    (void)eval_expr(node.expr, env, pc);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    if (const auto* vv = std::get_if<Expr::Var>(&node.vec.node)) {
                        if (BvVal* slot = env.lookup_mut(vv->name);
                            slot != nullptr && slot->len.has_value()) {
                            slot->len = ctx_.bv_val(0, 64);
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    BvVal nl = eval_expr(node.new_len, env, pc);
                    if (const auto* vv = std::get_if<Expr::Var>(&node.vec.node)) {
                        if (BvVal* slot = env.lookup_mut(vv->name);
                            slot != nullptr && slot->len.has_value()) {
                            if (nl.expr.has_value()) {
                                slot->len = z3::ite(z3::slt(*nl.expr, *slot->len), *nl.expr, *slot->len);
                            } else {
                                z3::expr fl = ctx_.bv_const(("vtrunc_" + std::to_string(++fresh_id_)).c_str(), 64);
                                pc = pc && z3::sge(fl, ctx_.bv_val(0, 64));
                                slot->len = std::move(fl);
                            }
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    BvVal cv = eval_expr(node.cond, env, pc);
                    if (!cv.expr.has_value()) {
                        return false;
                    }
                    const z3::expr c = *cv.expr;
                    const size_t base_scopes = env.scopes.size();

                    BvEnv then_env = env;
                    then_env.push_scope();
                    z3::expr then_pc = pc && c;
                    const bool then_term = exec_block(node.then_body, then_env, then_pc, depth + 1);
                    then_env.pop_scope();

                    BvEnv else_env = env;
                    else_env.push_scope();
                    z3::expr else_pc = pc && !c;
                    const bool else_term = exec_block(node.else_body, else_env, else_pc, depth + 1);
                    else_env.pop_scope();

                    if (then_term && else_term) {
                        return true;
                    }
                    if (!then_term && else_term) {
                        env = std::move(then_env);
                        pc = then_pc;
                        return false;
                    }
                    if (then_term && !else_term) {
                        env = std::move(else_env);
                        pc = else_pc;
                        return false;
                    }
                    for (size_t si = 0; si < base_scopes; ++si) {
                        for (auto& [k, val] : env.scopes[si]) {
                            val = ite_bvval(c, then_env.scopes[si].at(k), else_env.scopes[si].at(k));
                        }
                    }
                    pc = (c && then_pc) || (!c && else_pc);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    // Inner while: havoc its modified outer vars conservatively
                    std::unordered_set<std::string> outer_names;
                    for (const auto& sc : env.scopes) {
                        for (const auto& [k, _] : sc) outer_names.insert(k);
                    }
                    std::vector<std::unordered_set<std::string>> lsc;
                    std::set<std::string> inner_mod;
                    detail::collect_mut_borrowed_outer_vars_expr(node.cond, outer_names, lsc, inner_mod);
                    detail::collect_modified_outer_vars_block(node.body, outer_names, lsc, inner_mod);
                    for (const auto& nm : inner_mod) {
                        if (const BvVal* cur = env.lookup(nm)) {
                            env.assign(nm, make_fresh("inner_w_" + detail::sanitize_ident(nm), cur->type, pc));
                        }
                    }
                    return false;
                } else {
                    return false;
                }
            },
            stmt.node);
    }

private:
    z3::context& ctx_;
    uint64_t fresh_id_ = 0;
};

// Detect if loop body accumulates a u8 cast into signed i64 var `acc`
bool body_adds_cast_u8_to_var(const std::vector<Stmt>& body,
                              const std::string& acc_var,
                              const std::unordered_map<std::string, TelosType>& var_types) {
    std::unordered_set<std::string> u8_cast_locals;
    auto is_u8_expr = [&](const Expr& e) -> bool {
        auto tk = infer_simple_expr_type(e, var_types);
        return tk.has_value() && *tk == TypeKind::U8;
    };
    auto is_cast_u8_to_i64 = [&](const Expr& e) -> bool {
        if (const auto* c = std::get_if<Expr::Cast>(&e.node)) {
            return c->target_type.kind == TypeKind::I64 && c->operand && is_u8_expr(*c->operand);
        }
        if (const auto* v = std::get_if<Expr::Var>(&e.node)) {
            return u8_cast_locals.contains(v->name);
        }
        return false;
    };
    for (const auto& s : body) {
        if (const auto* ls = std::get_if<Stmt::Let>(&s.node)) {
            if (ls->type.kind == TypeKind::I64 && ls->init.has_value() && is_cast_u8_to_i64(*ls->init)) {
                u8_cast_locals.insert(ls->name);
            }
        } else if (const auto* asg = std::get_if<Stmt::Assign>(&s.node)) {
            if (asg->name == acc_var) {
                if (const auto* bin = std::get_if<Expr::Binary>(&asg->value.node)) {
                    if (bin->op == BinaryOp::Add && bin->lhs && bin->rhs) {
                        const auto* lv = std::get_if<Expr::Var>(&bin->lhs->node);
                        const auto* rv = std::get_if<Expr::Var>(&bin->rhs->node);
                        if ((lv != nullptr && lv->name == acc_var && is_cast_u8_to_i64(*bin->rhs)) ||
                            (rv != nullptr && rv->name == acc_var && is_cast_u8_to_i64(*bin->lhs))) {
                            return true;
                        }
                    }
                }
            }
        }
    }
    return false;
}

void mine_guard_bounds(const Expr& cond,
                       const std::set<std::string>& modified_vars,
                       const std::set<std::string>& length_may_change,
                       const std::unordered_map<std::string, TelosType>& var_types,
                       std::vector<Expr>& out,
                       uint32_t depth = 0) {
    if (depth > 16u) return;
    const auto* bin = std::get_if<Expr::Binary>(&cond.node);
    if (bin == nullptr || !bin->lhs || !bin->rhs) return;

    if (bin->op == BinaryOp::And || bin->op == BinaryOp::Or) {
        mine_guard_bounds(*bin->lhs, modified_vars, length_may_change, var_types, out, depth + 1);
        mine_guard_bounds(*bin->rhs, modified_vars, length_may_change, var_types, out, depth + 1);
        return;
    }

    const bool is_cmp =
        bin->op == BinaryOp::Lt || bin->op == BinaryOp::Lte ||
        bin->op == BinaryOp::Gt || bin->op == BinaryOp::Gte ||
        bin->op == BinaryOp::Neq;
    if (!is_cmp) return;

    auto emit_for_var_and_lim = [&](const std::string& vname, const Expr& lim) {
        auto vit = var_types.find(vname);
        if (vit == var_types.end() || !is_houdini_int_kind(vit->second.kind)) return;
        if (!modified_vars.contains(vname)) return;
        if (!expr_is_loop_invariant(lim, modified_vars, length_may_change)) return;
        auto lim_ty = infer_simple_expr_type(lim, var_types);
        if (!lim_ty.has_value() || *lim_ty != vit->second.kind) return;

        if (detail::is_signed_int(vit->second.kind)) {
            if (auto zero = make_int_lit_for_kind(vit->second.kind, 0); zero.has_value()) {
                out.push_back(Expr::make_binary(BinaryOp::Gte, Expr::make_var(vname), std::move(*zero)));
            }
        }
        out.push_back(Expr::make_binary(BinaryOp::Lte, Expr::make_var(vname), lim.clone()));
        out.push_back(Expr::make_binary(BinaryOp::Lt, Expr::make_var(vname), lim.clone()));
        out.push_back(Expr::make_binary(BinaryOp::Gte, Expr::make_var(vname), lim.clone()));
        out.push_back(Expr::make_binary(BinaryOp::Gt, Expr::make_var(vname), lim.clone()));
    };

    if (const auto* lv = std::get_if<Expr::Var>(&bin->lhs->node)) {
        emit_for_var_and_lim(lv->name, *bin->rhs);
    }
    if (const auto* rv = std::get_if<Expr::Var>(&bin->rhs->node)) {
        emit_for_var_and_lim(rv->name, *bin->lhs);
    }
}

std::vector<Expr> mine_houdini_candidates(
    const LoopSynthContext& ctx,
    const std::set<std::string>& modified_vars,
    const std::set<std::string>& length_may_change) {
    std::vector<Expr> raw;
    const auto& vt = ctx.var_types;

    // Collect last pre-loop initializer expression for each var (if simple)
    std::unordered_map<std::string, Expr> last_init;
    for (const auto& s : ctx.pre_stmts) {
        if (const auto* ls = std::get_if<Stmt::Let>(&s.node)) {
            if (ls->init.has_value()) {
                last_init.insert_or_assign(ls->name, ls->init->clone());
            }
        } else if (const auto* asg = std::get_if<Stmt::Assign>(&s.node)) {
            last_init.insert_or_assign(asg->name, asg->value.clone());
        }
    }

    // Collect unmodified scalar vars and unmodified container length exprs
    std::vector<std::pair<std::string, TypeKind>> unmod_scalars;
    std::vector<std::pair<std::string, Expr>> container_lens;
    std::vector<std::pair<std::string, TypeKind>> mod_scalars;
    std::vector<std::string> mod_vecs_len_preserved;

    // Deterministic order via sorted keys
    std::vector<std::string> sorted_names;
    sorted_names.reserve(vt.size());
    for (const auto& [k, _] : vt) sorted_names.push_back(k);
    std::sort(sorted_names.begin(), sorted_names.end());

    for (const auto& name : sorted_names) {
        const TelosType& ty = vt.at(name);
        if (is_houdini_int_kind(ty.kind)) {
            if (modified_vars.contains(name)) {
                mod_scalars.emplace_back(name, ty.kind);
            } else if (unmod_scalars.size() < 16u) {
                unmod_scalars.emplace_back(name, ty.kind);
            }
        }
        if (auto len_e = make_container_len_expr(name, ty); len_e.has_value()) {
            if (!length_may_change.contains(name)) {
                container_lens.emplace_back(name, std::move(*len_e));
            }
            const TelosType* u = unwrap_ptr_like(ty);
            if (u != nullptr && u->kind == TypeKind::Vec &&
                modified_vars.contains(name) && !length_may_change.contains(name)) {
                mod_vecs_len_preserved.push_back(name);
            }
        }
    }

    // 1. Single-variable templates for modified scalars
    for (const auto& [v, vk] : mod_scalars) {
        if (detail::is_signed_int(vk)) {
            if (auto zero = make_int_lit_for_kind(vk, 0); zero.has_value()) {
                raw.push_back(Expr::make_binary(BinaryOp::Gte, Expr::make_var(v), std::move(*zero)));
            }
        }
        // Bounds against pre-loop initializer if literal or loop-invariant
        if (auto it = last_init.find(v); it != last_init.end()) {
            if (expr_is_loop_invariant(it->second, modified_vars, length_may_change)) {
                auto ity = infer_simple_expr_type(it->second, vt);
                if (ity.has_value() && *ity == vk) {
                    raw.push_back(Expr::make_binary(BinaryOp::Gte, Expr::make_var(v), it->second.clone()));
                    raw.push_back(Expr::make_binary(BinaryOp::Lte, Expr::make_var(v), it->second.clone()));
                }
            }
        }
        // Bounds against every unmodified container length (for i64 scalars)
        if (vk == TypeKind::I64) {
            for (const auto& [_, len_e] : container_lens) {
                raw.push_back(Expr::make_binary(BinaryOp::Lte, Expr::make_var(v), len_e.clone()));
                raw.push_back(Expr::make_binary(BinaryOp::Lt, Expr::make_var(v), len_e.clone()));
            }
        }
        // Bounds against unmodified scalar vars of matching type
        for (const auto& [u, uk] : unmod_scalars) {
            if (uk == vk) {
                raw.push_back(Expr::make_binary(BinaryOp::Lte, Expr::make_var(v), Expr::make_var(u)));
                raw.push_back(Expr::make_binary(BinaryOp::Gte, Expr::make_var(v), Expr::make_var(u)));
            }
        }
    }

    // 2. Guard-mined bounds
    if (ctx.loop != nullptr) {
        mine_guard_bounds(ctx.loop->cond, modified_vars, length_may_change, vt, raw);
    }

    // 3. Byte-sum signed i64 accumulator bound (ONLY when body adds cast(i64, u8) to acc)
    if (ctx.loop != nullptr) {
        for (const auto& [acc, ak] : mod_scalars) {
            if (ak != TypeKind::I64) continue;
            if (!body_adds_cast_u8_to_var(ctx.loop->body, acc, vt)) continue;
            for (const auto& [idx, ik] : mod_scalars) {
                if (idx == acc || ik != TypeKind::I64) continue;
                raw.push_back(Expr::make_binary(
                    BinaryOp::Lte,
                    Expr::make_var(acc),
                    Expr::make_binary(BinaryOp::Mul, Expr::make_i64(255), Expr::make_var(idx))));
            }
        }
    }

    // 4. Relational pairs of modified scalars (v1, v2)
    for (size_t i = 0; i < mod_scalars.size(); ++i) {
        for (size_t j = i + 1; j < mod_scalars.size(); ++j) {
            const auto& [v1, k1] = mod_scalars[i];
            const auto& [v2, k2] = mod_scalars[j];
            if (k1 != k2) continue;
            raw.push_back(Expr::make_binary(BinaryOp::Lte, Expr::make_var(v1), Expr::make_var(v2)));
            raw.push_back(Expr::make_binary(BinaryOp::Gte, Expr::make_var(v1), Expr::make_var(v2)));
            raw.push_back(Expr::make_binary(BinaryOp::Eq, Expr::make_var(v1), Expr::make_var(v2)));

            for (const auto& [n, nk] : unmod_scalars) {
                if (nk != k1) continue;
                raw.push_back(Expr::make_binary(
                    BinaryOp::Eq,
                    Expr::make_binary(BinaryOp::Add, Expr::make_var(v1), Expr::make_var(v2)),
                    Expr::make_var(n)));
            }
            if (k1 == TypeKind::I64) {
                for (const auto& [_, len_e] : container_lens) {
                    raw.push_back(Expr::make_binary(
                        BinaryOp::Eq,
                        Expr::make_binary(BinaryOp::Add, Expr::make_var(v1), Expr::make_var(v2)),
                        len_e.clone()));
                }
            }
        }
    }

    // 5. Frame preservation for Vec variables modified only via VecSet
    for (const auto& vname : mod_vecs_len_preserved) {
        for (const auto& [u, uk] : unmod_scalars) {
            if (uk == TypeKind::I64) {
                raw.push_back(Expr::make_binary(
                    BinaryOp::Eq,
                    Expr::make_vec_len(Expr::make_var(vname)),
                    Expr::make_var(u)));
            }
        }
    }

    // Deduplicate against existing invariants and against each other
    std::unordered_set<std::string> seen;
    if (ctx.loop != nullptr) {
        for (const auto& inv : ctx.loop->invariants) {
            seen.insert(encode_expr_sexpr(inv));
        }
    }
    std::vector<Expr> unique;
    unique.reserve(raw.size());
    for (auto& c : raw) {
        const std::string sx = encode_expr_sexpr(c);
        if (seen.insert(sx).second) {
            unique.push_back(std::move(c));
        }
    }
    std::stable_sort(unique.begin(), unique.end(), [](const Expr& a, const Expr& b) {
        return invariant_sort_rank(a) < invariant_sort_rank(b);
    });
    return unique;
}

// ============================================================================
// Tier 2: Z3 Spacer CHC LIA Encoder
// ============================================================================

struct LiaStateVar {
    std::string name;      // Telos var name OR __telos_*_len__<name>
    TypeKind kind = TypeKind::I64;
    bool is_bool = false;
    bool is_unsigned = false;
    bool is_container_len = false;
};

struct LiaBranchPath {
    z3::expr guard;
    std::unordered_map<std::string, z3::expr> env;
    bool terminated = false;
    std::optional<z3::expr> ret_val;
};

class LiaChcEncoder {
public:
    explicit LiaChcEncoder(z3::context& zctx) : ctx_(zctx) {}

    z3::expr fresh_int(const std::string& prefix) {
        const std::string nm = prefix + "_" + std::to_string(++fresh_id_);
        z3::expr e = ctx_.int_const(nm.c_str());
        aux_vars_.push_back(e);
        return e;
    }

    z3::expr fresh_bool(const std::string& prefix) {
        const std::string nm = prefix + "_" + std::to_string(++fresh_id_);
        z3::expr e = ctx_.bool_const(nm.c_str());
        aux_vars_.push_back(e);
        return e;
    }

    const std::vector<z3::expr>& aux_vars() const noexcept { return aux_vars_; }
    const std::vector<z3::expr>& safety_bad_conds() const noexcept { return bad_conds_; }
    void clear_safety_bad_conds() { bad_conds_.clear(); }

    std::optional<z3::expr> eval_expr(
        const Expr& expr,
        const std::unordered_map<std::string, z3::expr>& env,
        const z3::expr& path_cond,
        bool collect_bad,
        uint32_t depth = 0) {
        if (depth > 64u) return std::nullopt;
        return std::visit(
            [&](const auto& node) -> std::optional<z3::expr> {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool>) {
                    return ctx_.bool_val(node.value);
                } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                    return ctx_.int_val(node.value);
                } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                    return ctx_.int_val(std::to_string(node.value).c_str());
                } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                    return ctx_.int_val(static_cast<uint64_t>(node.value));
                } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                    return ctx_.int_val(std::to_string(node.value).c_str());
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    auto it = env.find(node.name);
                    if (it != env.end()) {
                        return it->second;
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (node.slice) {
                        if (const auto* v = std::get_if<Expr::Var>(&node.slice->node)) {
                            const std::string key = std::string(kSliceLenPrefix) + v->name;
                            if (auto it = env.find(key); it != env.end()) return it->second;
                        }
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::VecLen>) {
                    if (node.vec) {
                        if (const auto* v = std::get_if<Expr::Var>(&node.vec->node)) {
                            const std::string key = std::string(kVecLenPrefix) + v->name;
                            if (auto it = env.find(key); it != env.end()) return it->second;
                        }
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (node.buf) {
                        if (const auto* v = std::get_if<Expr::Var>(&node.buf->node)) {
                            const std::string key = std::string(kBufLenPrefix) + v->name;
                            if (auto it = env.find(key); it != env.end()) return it->second;
                        }
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex> ||
                                     std::is_same_v<T, Expr::VecGet>) {
                    const Expr* container = nullptr;
                    std::string_view pfx;
                    if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                        container = node.slice.get();
                        pfx = kSliceLenPrefix;
                    } else {
                        container = node.vec.get();
                        pfx = kVecLenPrefix;
                    }
                    if (collect_bad && container != nullptr && node.index != nullptr) {
                        if (const auto* v = std::get_if<Expr::Var>(&container->node)) {
                            const std::string key = std::string(pfx) + v->name;
                            auto lit = env.find(key);
                            auto idx = eval_expr(*node.index, env, path_cond, collect_bad, depth + 1);
                            if (lit != env.end() && idx.has_value() && idx->is_int()) {
                                bad_conds_.push_back(
                                    path_cond && ((*idx < ctx_.int_val(0)) || (*idx >= lit->second)));
                            }
                        }
                    }
                    return fresh_int("elem");
                } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                    if (!node.operand) return std::nullopt;
                    auto inner = eval_expr(*node.operand, env, path_cond, collect_bad, depth + 1);
                    if (inner.has_value() && inner->is_int() && is_scalar_int_kind(node.target_type.kind)) {
                        return inner;
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (!node.operand) return std::nullopt;
                    auto op = eval_expr(*node.operand, env, path_cond, collect_bad, depth + 1);
                    if (!op.has_value()) return std::nullopt;
                    if (node.op == UnaryOp::Not && op->is_bool()) {
                        return !(*op);
                    }
                    if (node.op == UnaryOp::Neg && op->is_int()) {
                        return -(*op);
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (!node.lhs || !node.rhs) return std::nullopt;
                    auto a = eval_expr(*node.lhs, env, path_cond, collect_bad, depth + 1);
                    auto b = eval_expr(*node.rhs, env, path_cond, collect_bad, depth + 1);
                    if (!a.has_value() || !b.has_value()) return std::nullopt;
                    if (a->is_bool() && b->is_bool()) {
                        switch (node.op) {
                            case BinaryOp::And: return (*a) && (*b);
                            case BinaryOp::Or:  return (*a) || (*b);
                            case BinaryOp::Eq:  return (*a) == (*b);
                            case BinaryOp::Neq: return (*a) != (*b);
                            default: return std::nullopt;
                        }
                    }
                    if (a->is_int() && b->is_int()) {
                        switch (node.op) {
                            case BinaryOp::Add:
                                return (*a) + (*b);
                            case BinaryOp::Sub:
                                return (*a) - (*b);
                            case BinaryOp::Mul:
                                // Only allow linear multiplication (at least one numeral) for LIA Spacer!
                                if (!a->is_numeral() && !b->is_numeral()) {
                                    return std::nullopt;
                                }
                                return (*a) * (*b);
                            case BinaryOp::Div: {
                                if (collect_bad) {
                                    bad_conds_.push_back(path_cond && ((*b) == ctx_.int_val(0)));
                                }
                                if (b->is_numeral()) {
                                    return (*a) / (*b);
                                }
                                return std::nullopt;
                            }
                            case BinaryOp::Rem: {
                                if (collect_bad) {
                                    bad_conds_.push_back(path_cond && ((*b) == ctx_.int_val(0)));
                                }
                                if (b->is_numeral()) {
                                    return z3::mod(*a, *b);
                                }
                                return std::nullopt;
                            }
                            case BinaryOp::Eq:  return (*a) == (*b);
                            case BinaryOp::Neq: return (*a) != (*b);
                            case BinaryOp::Lt:  return (*a) < (*b);
                            case BinaryOp::Lte: return (*a) <= (*b);
                            case BinaryOp::Gt:  return (*a) > (*b);
                            case BinaryOp::Gte: return (*a) >= (*b);
                            default: return std::nullopt;
                        }
                    }
                    return std::nullopt;
                } else {
                    return std::nullopt;
                }
            },
            expr.node);
    }

    // Symbolically execute a block into up to `max_paths` branch paths.
    std::vector<LiaBranchPath> exec_block(
        const std::vector<Stmt>& stmts,
        const LiaBranchPath& start,
        bool collect_bad,
        size_t max_paths = 8,
        uint32_t depth = 0) {
        std::vector<LiaBranchPath> active = {start};
        if (depth > 16u) return active;

        for (const auto& s : stmts) {
            std::vector<LiaBranchPath> next_active;
            for (auto& st : active) {
                if (st.terminated) {
                    next_active.push_back(std::move(st));
                    continue;
                }
                std::visit(
                    [&](const auto& node) {
                        using T = std::decay_t<decltype(node)>;
                        if constexpr (std::is_same_v<T, Stmt::Let>) {
                            std::optional<z3::expr> val;
                            if (node.init.has_value()) {
                                val = eval_expr(*node.init, st.env, st.guard, collect_bad);
                            }
                            if (val.has_value()) {
                                st.env.insert_or_assign(node.name, std::move(*val));
                            } else if (is_scalar_int_kind(node.type.kind)) {
                                st.env.insert_or_assign(node.name, fresh_int("let_" + detail::sanitize_ident(node.name)));
                            } else if (node.type.kind == TypeKind::Bool) {
                                st.env.insert_or_assign(node.name, fresh_bool("let_" + detail::sanitize_ident(node.name)));
                            }
                            next_active.push_back(std::move(st));
                        } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                            auto val = eval_expr(node.value, st.env, st.guard, collect_bad);
                            if (val.has_value()) {
                                st.env.insert_or_assign(node.name, std::move(*val));
                            } else if (auto it = st.env.find(node.name); it != st.env.end()) {
                                it->second = it->second.is_bool()
                                                 ? fresh_bool("asg_" + detail::sanitize_ident(node.name))
                                                 : fresh_int("asg_" + detail::sanitize_ident(node.name));
                            }
                            next_active.push_back(std::move(st));
                        } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                            (void)eval_expr(node.expr, st.env, st.guard, collect_bad);
                            next_active.push_back(std::move(st));
                        } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                            if (collect_bad) {
                                const std::string key = std::string(kSliceLenPrefix) + node.var_name;
                                auto lit = st.env.find(key);
                                auto idx = eval_expr(node.index, st.env, st.guard, collect_bad);
                                if (lit != st.env.end() && idx.has_value() && idx->is_int()) {
                                    bad_conds_.push_back(
                                        st.guard && ((*idx < ctx_.int_val(0)) || (*idx >= lit->second)));
                                }
                            }
                            (void)eval_expr(node.value, st.env, st.guard, collect_bad);
                            next_active.push_back(std::move(st));
                        } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                            if (collect_bad) {
                                if (const auto* vv = std::get_if<Expr::Var>(&node.vec.node)) {
                                    const std::string key = std::string(kVecLenPrefix) + vv->name;
                                    auto lit = st.env.find(key);
                                    auto idx = eval_expr(node.index, st.env, st.guard, collect_bad);
                                    if (lit != st.env.end() && idx.has_value() && idx->is_int()) {
                                        bad_conds_.push_back(
                                            st.guard && ((*idx < ctx_.int_val(0)) || (*idx >= lit->second)));
                                    }
                                }
                            }
                            (void)eval_expr(node.value, st.env, st.guard, collect_bad);
                            next_active.push_back(std::move(st));
                        } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                            if (node.value.has_value()) {
                                st.ret_val = eval_expr(*node.value, st.env, st.guard, collect_bad);
                            }
                            st.terminated = true;
                            next_active.push_back(std::move(st));
                        } else if constexpr (std::is_same_v<T, Stmt::If>) {
                            auto c = eval_expr(node.cond, st.env, st.guard, collect_bad);
                            if (!c.has_value() || !c->is_bool()) {
                                next_active.push_back(std::move(st));
                                return;
                            }
                            LiaBranchPath then_in = st;
                            then_in.guard = st.guard && (*c);
                            LiaBranchPath else_in = st;
                            else_in.guard = st.guard && !(*c);

                            auto then_out = exec_block(node.then_body, then_in, collect_bad, max_paths, depth + 1);
                            auto else_out = exec_block(node.else_body, else_in, collect_bad, max_paths, depth + 1);
                            if (next_active.size() + then_out.size() + else_out.size() <= max_paths) {
                                for (auto& p : then_out) next_active.push_back(std::move(p));
                                for (auto& p : else_out) next_active.push_back(std::move(p));
                            } else {
                                // Merge single fallthroughs with ITE to avoid path explosion
                                if (then_out.size() == 1 && else_out.size() == 1 &&
                                    !then_out[0].terminated && !else_out[0].terminated) {
                                    LiaBranchPath merged = st;
                                    for (auto& [k, val] : merged.env) {
                                        auto tit = then_out[0].env.find(k);
                                        auto eit = else_out[0].env.find(k);
                                        if (tit != then_out[0].env.end() && eit != else_out[0].env.end()) {
                                            val = z3::ite(*c, tit->second, eit->second);
                                        }
                                    }
                                    next_active.push_back(std::move(merged));
                                } else {
                                    next_active.push_back(std::move(st));
                                }
                            }
                        } else {
                            next_active.push_back(std::move(st));
                        }
                    },
                    s.node);
            }
            active = std::move(next_active);
        }
        return active;
    }

private:
    z3::context& ctx_;
    uint64_t fresh_id_ = 0;
    std::vector<z3::expr> aux_vars_;
    std::vector<z3::expr> bad_conds_;
};

// Extract the body formula of Inv(s_0, ..., s_{k-1}) from fp.get_cover_delta / fp.get_answer
std::optional<z3::expr> extract_spacer_inv_formula(
    z3::context& zctx,
    z3::fixedpoint& fp,
    z3::func_decl& inv_decl,
    const std::vector<z3::expr>& state_syms) {
    const unsigned arity = static_cast<unsigned>(state_syms.size());
    std::vector<Z3_ast> to_asts(arity);
    for (unsigned i = 0; i < arity; ++i) {
        to_asts[i] = state_syms[i];
    }

    // 1. Primary: Spacer's cover at level -1 (inductive oo frame) for Inv
    try {
        z3::expr cover = fp.get_cover_delta(-1, inv_decl);
        if (cover.is_bool() && !cover.is_true()) {
            z3::expr subst(
                zctx,
                Z3_substitute_vars(zctx, cover, arity, to_asts.data()));
            z3::expr simp = subst.simplify();
            if (!simp.is_true()) {
                return simp;
            }
        }
    } catch (const z3::exception&) {
        // Fall through to get_answer()
    }

    // 2. Fallback: fp.get_answer()
    try {
        z3::expr ans = fp.get_answer();
        std::vector<z3::expr> conjuncts;
        collect_z3_conjuncts(ans, conjuncts);
        for (const auto& c : conjuncts) {
            if (c.is_quantifier()) {
                Z3_ast body_ast = Z3_get_quantifier_body(zctx, c);
                z3::expr body(zctx, body_ast);
                // Look for (= (Inv a_0 ... a_{k-1}) Formula) or (= Formula (Inv ...))
                if (body.is_app() &&
                    (body.decl().decl_kind() == Z3_OP_EQ || body.decl().decl_kind() == Z3_OP_IFF) &&
                    body.num_args() == 2) {
                    auto match_inv_eq = [&](const z3::expr& app_side,
                                            const z3::expr& def_side) -> std::optional<z3::expr> {
                        if (!app_side.is_app() || app_side.num_args() != arity) {
                            return std::nullopt;
                        }
                        if (app_side.decl().name().str() != inv_decl.name().str()) {
                            return std::nullopt;
                        }
                        const unsigned num_bound = Z3_get_quantifier_num_bound(zctx, c);
                        std::vector<Z3_ast> q_to(num_bound, nullptr);
                        for (unsigned j = 0; j < arity; ++j) {
                            const z3::expr arg = app_side.arg(j);
                            if (arg.is_var()) {
                                const unsigned bidx = Z3_get_index_value(zctx, arg);
                                if (bidx < num_bound) {
                                    q_to[bidx] = state_syms[j];
                                }
                            }
                        }
                        // Fill any unmapped bound vars with themselves? Only substitute if all mapped
                        for (unsigned b = 0; b < num_bound; ++b) {
                            if (q_to[b] == nullptr) {
                                return std::nullopt;
                            }
                        }
                        z3::expr subst(
                            zctx,
                            Z3_substitute_vars(zctx, def_side, num_bound, q_to.data()));
                        return subst.simplify();
                    };
                    if (auto r = match_inv_eq(body.arg(0), body.arg(1)); r.has_value()) {
                        return r;
                    }
                    if (auto r = match_inv_eq(body.arg(1), body.arg(0)); r.has_value()) {
                        return r;
                    }
                }
            } else if (c.is_bool() && !c.is_true()) {
                z3::expr subst(
                    zctx,
                    Z3_substitute_vars(zctx, c, arity, to_asts.data()));
                return subst.simplify();
            }
        }
    } catch (const z3::exception&) {
        return std::nullopt;
    }

    return std::nullopt;
}

// ============================================================================
// AST Materialization Helper
// ============================================================================

void splice_invariants_in_block(
    std::vector<Stmt>& stmts,
    const std::string& base_path,
    const std::string& fn_id,
    const std::vector<SynthesizedLoopInvariants>& synth) {
    for (size_t i = 0; i < stmts.size(); ++i) {
        const std::string sp = base_path + "[" + std::to_string(i) + "]";
        std::visit(
            [&](auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::While>) {
                    for (const auto& entry : synth) {
                        if (entry.loop_json_path != sp) {
                            continue;
                        }
                        if (!entry.function_id.empty() && entry.function_id != fn_id) {
                            continue;
                        }
                        std::unordered_set<std::string> existing_sexprs;
                        existing_sexprs.reserve(node.invariants.size());
                        for (const auto& inv : node.invariants) {
                            existing_sexprs.insert(encode_expr_sexpr(inv));
                        }
                        for (const auto& cand : entry.invariants) {
                            const std::string sx = encode_expr_sexpr(cand);
                            if (existing_sexprs.insert(sx).second) {
                                node.invariants.push_back(cand.clone());
                            }
                        }
                    }
                    splice_invariants_in_block(node.body, sp + ".body", fn_id, synth);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    splice_invariants_in_block(node.then_body, sp + ".then_body", fn_id, synth);
                    splice_invariants_in_block(node.else_body, sp + ".else_body", fn_id, synth);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    for (size_t a = 0; a < node.arms.size(); ++a) {
                        splice_invariants_in_block(
                            node.arms[a].body,
                            sp + ".arms[" + std::to_string(a) + "].body",
                            fn_id,
                            synth);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::WithLock> ||
                                     std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    splice_invariants_in_block(node.body, sp + ".body", fn_id, synth);
                }
            },
            stmts[i].node);
    }
}

}  // namespace

std::optional<Expr> InvariantSynthesizer::z3_expr_to_telos_expr(
    const z3::expr& e,
    const std::unordered_map<std::string, TelosType>& var_types) {
    try {
        if (e.is_bool()) {
            return translate_z3_bool(e, var_types, 0);
        }
        if (e.is_int()) {
            std::set<TypeKind> kinds;
            if (!collect_z3_arith_var_kinds(e, var_types, kinds)) {
                return std::nullopt;
            }
            return translate_z3_arith(e, pick_target_int_kind(kinds), var_types, 0);
        }
    } catch (const z3::exception&) {
        return std::nullopt;
    }
    return std::nullopt;
}

LoopSynthResult InvariantSynthesizer::synthesize_houdini(const LoopSynthContext& ctx) {
    LoopSynthResult res;
    if (ctx.loop == nullptr) {
        res.diagnostic = "LoopSynthContext has null loop pointer";
        return res;
    }

    std::set<std::string> modified_vars;
    std::set<std::string> length_may_change;
    compute_modified_and_len_vars(ctx, modified_vars, length_may_change);

    std::vector<Expr> candidates = mine_houdini_candidates(ctx, modified_vars, length_may_change);
    if (candidates.empty()) {
        res.diagnostic = "Houdini mined 0 candidate invariants";
        return res;
    }

    try {
        z3::config zcfg;
        if (ctx.synth_timeout_ms > 0) {
            zcfg.set("timeout", static_cast<int>(ctx.synth_timeout_ms));
        }
        z3::context zctx(zcfg);
        z3::solver solver(zctx);
        if (ctx.synth_timeout_ms > 0) {
            z3::params p(zctx);
            p.set("timeout", ctx.synth_timeout_ms);
            solver.set(p);
        }

        BvEvaluator eval(zctx);
        z3::expr pre_pc = zctx.bool_val(true);
        BvEnv pre_env;
        pre_env.push_scope();

        // Populate initial symbolic environment for params/globals/in-scope vars
        if (ctx.mod != nullptr) {
            for (const auto& g : ctx.mod->globals) {
                pre_env.scopes.back().emplace(
                    g.name, eval.make_fresh("g_" + detail::sanitize_ident(g.name), g.type, pre_pc));
            }
        }
        if (ctx.fn != nullptr) {
            for (const auto& param : ctx.fn->params) {
                pre_env.scopes.back().insert_or_assign(
                    param.name,
                    eval.make_fresh("p_" + detail::sanitize_ident(param.name), param.type, pre_pc));
            }
        }
        // Any remaining vars in ctx.var_types not yet created (e.g. direct unit-test ctx)
        std::vector<std::string> sorted_vt;
        sorted_vt.reserve(ctx.var_types.size());
        for (const auto& [k, _] : ctx.var_types) sorted_vt.push_back(k);
        std::sort(sorted_vt.begin(), sorted_vt.end());
        for (const auto& k : sorted_vt) {
            if (pre_env.lookup(k) == nullptr) {
                pre_env.scopes.back().emplace(
                    k, eval.make_fresh("v_" + detail::sanitize_ident(k), ctx.var_types.at(k), pre_pc));
            }
        }

        // Assume function requires
        if (ctx.fn != nullptr) {
            for (const auto& req : ctx.fn->requires_exprs) {
                BvVal rv = eval.eval_expr(req, pre_env, pre_pc);
                if (rv.expr.has_value() && rv.expr->is_bool()) {
                    pre_pc = pre_pc && *rv.expr;
                }
            }
        }

        // Execute pre-loop statements
        (void)eval.exec_block(ctx.pre_stmts, pre_env, pre_pc);

        // Assume additional pre-loop facts (e.g. enclosing branch guards)
        for (const auto& fact : ctx.pre_facts) {
            BvVal fv = eval.eval_expr(fact, pre_env, pre_pc);
            if (fv.expr.has_value() && fv.expr->is_bool()) {
                pre_pc = pre_pc && *fv.expr;
            }
        }

        // Step 1: Base case filter — drop any candidate not valid at loop entry
        std::vector<size_t> surviving;
        surviving.reserve(candidates.size());
        for (size_t i = 0; i < candidates.size(); ++i) {
            z3::expr tmp_pc = pre_pc;
            BvVal cv = eval.eval_expr(candidates[i], pre_env, tmp_pc);
            if (!cv.expr.has_value() || !cv.expr->is_bool()) {
                continue;
            }
            solver.push();
            solver.add(tmp_pc);
            solver.add(!(*cv.expr));
            const z3::check_result cr = solver.check();
            solver.pop();
            if (cr == z3::unsat) {
                surviving.push_back(i);
            }
        }

        if (surviving.empty()) {
            res.diagnostic = "No Houdini candidates held on loop entry";
            return res;
        }

        // Step 2: Build symbolic loop-head state (havoc modified outer vars) and execute body once
        BvEnv loop_env = pre_env;
        z3::expr loop_base_pc = pre_pc;
        for (const auto& name : modified_vars) {
            const BvVal* cur = loop_env.lookup(name);
            if (cur == nullptr) continue;
            const TelosType* u = unwrap_ptr_like(cur->type);
            if (u != nullptr &&
                (u->kind == TypeKind::MutSlice || u->kind == TypeKind::Buf ||
                 u->kind == TypeKind::StackBuf) &&
                !length_may_change.contains(name) && cur->len.has_value()) {
                // Length preserved across loop (matches vc_prover.cpp!)
                continue;
            }
            BvVal fresh = eval.make_fresh("loop_" + detail::sanitize_ident(name), cur->type, loop_base_pc);
            loop_env.assign(name, std::move(fresh));
        }

        // Assume existing user invariants at loop header
        for (const auto& uinv : ctx.loop->invariants) {
            BvVal uv = eval.eval_expr(uinv, loop_env, loop_base_pc);
            if (uv.expr.has_value() && uv.expr->is_bool()) {
                loop_base_pc = loop_base_pc && *uv.expr;
            }
        }

        // Assume loop guard holds when entering body
        BvVal cond_v = eval.eval_expr(ctx.loop->cond, loop_env, loop_base_pc);
        if (cond_v.expr.has_value() && cond_v.expr->is_bool()) {
            loop_base_pc = loop_base_pc && *cond_v.expr;
        }

        // Pre-evaluate surviving candidates at loop header
        std::vector<std::optional<z3::expr>> c_head(candidates.size());
        for (size_t idx : surviving) {
            z3::expr tmp = loop_base_pc;
            BvVal hv = eval.eval_expr(candidates[idx], loop_env, tmp);
            if (hv.expr.has_value() && hv.expr->is_bool()) {
                c_head[idx] = *hv.expr;
            }
        }

        // Execute loop body symbolically
        BvEnv post_env = loop_env;
        z3::expr step_pc = loop_base_pc;
        post_env.push_scope();
        const bool body_terminated = eval.exec_block(ctx.loop->body, post_env, step_pc);
        post_env.pop_scope();

        // Pre-evaluate surviving candidates at post-body state
        std::vector<std::optional<z3::expr>> c_post(candidates.size());
        if (!body_terminated) {
            for (size_t idx : surviving) {
                z3::expr tmp = step_pc;
                BvVal pv = eval.eval_expr(candidates[idx], post_env, tmp);
                if (pv.expr.has_value() && pv.expr->is_bool()) {
                    c_post[idx] = *pv.expr;
                }
            }

            // Filter out any candidate that failed evaluation at head or post
            std::vector<size_t> valid_surv;
            for (size_t idx : surviving) {
                if (c_head[idx].has_value() && c_post[idx].has_value()) {
                    valid_surv.push_back(idx);
                }
            }
            surviving = std::move(valid_surv);

            // Classic Houdini fixed-point pruning loop
            bool changed = true;
            while (changed && !surviving.empty()) {
                changed = false;
                z3::expr conj = zctx.bool_val(true);
                for (size_t idx : surviving) {
                    conj = conj && *c_head[idx];
                }
                std::vector<size_t> next_surviving;
                next_surviving.reserve(surviving.size());
                for (size_t idx : surviving) {
                    solver.push();
                    solver.add(step_pc);
                    solver.add(conj);
                    solver.add(!(*c_post[idx]));
                    const z3::check_result cr = solver.check();
                    solver.pop();
                    if (cr == z3::unsat) {
                        next_surviving.push_back(idx);
                    } else {
                        changed = true;
                    }
                }
                surviving = std::move(next_surviving);
            }
        }

        if (surviving.empty()) {
            res.diagnostic = "No Houdini candidates survived inductive fixed-point pruning";
            return res;
        }

        res.synthesized_invariants.reserve(surviving.size());
        for (size_t idx : surviving) {
            res.synthesized_invariants.push_back(candidates[idx].clone());
        }
        res.ok = true;
        res.engine = "houdini";
        return res;
    } catch (const z3::exception& ex) {
        res.ok = false;
        res.diagnostic = std::string("Houdini Z3 exception: ") + ex.msg();
        return res;
    }
}

LoopSynthResult InvariantSynthesizer::synthesize_spacer(const LoopSynthContext& ctx) {
    LoopSynthResult res;
    if (ctx.loop == nullptr) {
        res.diagnostic = "LoopSynthContext has null loop pointer";
        return res;
    }

    std::set<std::string> modified_vars;
    std::set<std::string> length_may_change;
    compute_modified_and_len_vars(ctx, modified_vars, length_may_change);

    // Build deterministic ordered list of LIA/Bool state variables for Inv(...)
    std::vector<std::string> sorted_names;
    sorted_names.reserve(ctx.var_types.size());
    for (const auto& [k, _] : ctx.var_types) sorted_names.push_back(k);
    std::sort(sorted_names.begin(), sorted_names.end());

    std::vector<LiaStateVar> state_vars;
    for (const auto& name : sorted_names) {
        const TelosType& ty = ctx.var_types.at(name);
        if (is_scalar_int_kind(ty.kind)) {
            state_vars.push_back(LiaStateVar{
                name,
                ty.kind,
                /*is_bool=*/false,
                detail::is_unsigned_int(ty.kind),
                /*is_container_len=*/false,
            });
        } else if (ty.kind == TypeKind::Bool) {
            state_vars.push_back(LiaStateVar{
                name,
                TypeKind::Bool,
                /*is_bool=*/true,
                /*is_unsigned=*/false,
                /*is_container_len=*/false,
            });
        } else if (auto synth_len = container_len_synth_name(name, ty); synth_len.has_value()) {
            state_vars.push_back(LiaStateVar{
                *synth_len,
                TypeKind::I64,
                /*is_bool=*/false,
                /*is_unsigned=*/false,
                /*is_container_len=*/true,
            });
        }
    }

    if (state_vars.empty()) {
        res.diagnostic = "No scalar or container-length state variables for Spacer CHC";
        return res;
    }
    if (state_vars.size() > 24u) {
        res.diagnostic = "Too many state variables for Spacer CHC";
        return res;
    }

    try {
        z3::config zcfg;
        if (ctx.synth_timeout_ms > 0) {
            zcfg.set("timeout", static_cast<int>(ctx.synth_timeout_ms));
        }
        z3::context zctx(zcfg);
        z3::fixedpoint fp(zctx);
        {
            z3::params p(zctx);
            p.set("engine", "spacer");
            if (ctx.synth_timeout_ms > 0) {
                p.set("timeout", ctx.synth_timeout_ms);
            }
            fp.set(p);
        }

        // Declare Inv(s_0, ..., s_{k-1}) -> Bool and Bad() -> Bool
        z3::sort_vector inv_domain(zctx);
        std::vector<z3::expr> state_syms;
        state_syms.reserve(state_vars.size());
        for (const auto& sv : state_vars) {
            if (sv.is_bool) {
                inv_domain.push_back(zctx.bool_sort());
                state_syms.push_back(zctx.bool_const(sv.name.c_str()));
            } else {
                inv_domain.push_back(zctx.int_sort());
                state_syms.push_back(zctx.int_const(sv.name.c_str()));
            }
        }
        z3::func_decl inv_decl = zctx.function("Inv", inv_domain, zctx.bool_sort());
        z3::func_decl bad_decl = zctx.function("Bad", 0, nullptr, zctx.bool_sort());
        fp.register_relation(inv_decl);
        fp.register_relation(bad_decl);

        auto apply_inv = [&](const std::vector<z3::expr>& args) -> z3::expr {
            z3::expr_vector ev(zctx);
            for (const auto& a : args) ev.push_back(a);
            return inv_decl(ev);
        };
        const z3::expr inv_curr = apply_inv(state_syms);

        auto make_quant_vars = [&](const std::vector<z3::expr>& base,
                                   const std::vector<z3::expr>& extra) -> z3::expr_vector {
            z3::expr_vector qv(zctx);
            std::unordered_set<Z3_ast> seen;
            for (const auto& e : base) {
                if (seen.insert(static_cast<Z3_ast>(e)).second) qv.push_back(e);
            }
            for (const auto& e : extra) {
                if (seen.insert(static_cast<Z3_ast>(e)).second) qv.push_back(e);
            }
            return qv;
        };

        // ------------------------------------------------------------------
        // Rule 1: Init rule — forall vars. Init(S) => Inv(S)
        // ------------------------------------------------------------------
        {
            LiaChcEncoder init_enc(zctx);
            LiaBranchPath init_start{zctx.bool_val(true), {}, false, std::nullopt};
            std::vector<z3::expr> init_free_vars;

            // Create initial symbols for params/globals/uninitialized vars
            for (size_t i = 0; i < state_vars.size(); ++i) {
                const auto& sv = state_vars[i];
                z3::expr v0 = sv.is_bool
                                  ? zctx.bool_const(("init_" + sv.name).c_str())
                                  : zctx.int_const(("init_" + sv.name).c_str());
                init_free_vars.push_back(v0);
                init_start.env.emplace(sv.name, v0);
                if (sv.is_unsigned || sv.is_container_len) {
                    init_start.guard = init_start.guard && (v0 >= zctx.int_val(0));
                }
                if (sv.kind == TypeKind::U8) {
                    init_start.guard = init_start.guard && (v0 <= zctx.int_val(255));
                }
                // Constrain static StackBuf length
                if (sv.is_container_len && sv.name.starts_with(kBufLenPrefix)) {
                    const std::string base = sv.name.substr(kBufLenPrefix.size());
                    if (auto it = ctx.var_types.find(base); it != ctx.var_types.end()) {
                        const TelosType* u = unwrap_ptr_like(it->second);
                        if (u != nullptr && u->kind == TypeKind::StackBuf) {
                            init_start.guard = init_start.guard &&
                                               (v0 == zctx.int_val(std::to_string(u->array_len).c_str()));
                        }
                    }
                }
            }

            if (ctx.fn != nullptr) {
                for (const auto& req : ctx.fn->requires_exprs) {
                    if (auto rv = init_enc.eval_expr(req, init_start.env, init_start.guard, false);
                        rv.has_value() && rv->is_bool()) {
                        init_start.guard = init_start.guard && (*rv);
                    }
                }
            }

            auto init_paths = init_enc.exec_block(ctx.pre_stmts, init_start, /*collect_bad=*/false);
            size_t init_rule_idx = 0;
            for (auto& ip : init_paths) {
                if (ip.terminated) continue;
                z3::expr guard = ip.guard;
                for (const auto& fact : ctx.pre_facts) {
                    if (auto fv = init_enc.eval_expr(fact, ip.env, guard, false);
                        fv.has_value() && fv->is_bool()) {
                        guard = guard && (*fv);
                    }
                }
                std::vector<z3::expr> head_args;
                head_args.reserve(state_vars.size());
                for (const auto& sv : state_vars) {
                    auto it = ip.env.find(sv.name);
                    if (it != ip.env.end()) {
                        head_args.push_back(it->second);
                    } else {
                        head_args.push_back(sv.is_bool ? init_enc.fresh_bool("u") : init_enc.fresh_int("u"));
                    }
                }
                z3::expr_vector qv = make_quant_vars(init_free_vars, init_enc.aux_vars());
                z3::expr rule = z3::forall(qv, z3::implies(guard, apply_inv(head_args)));
                const std::string rname = "init_" + std::to_string(init_rule_idx++);
                fp.add_rule(rule, zctx.str_symbol(rname.c_str()));
            }
        }

        // ------------------------------------------------------------------
        // Rule 2: Transition rule(s) + In-Loop Safety Bad rules
        // ------------------------------------------------------------------
        size_t bad_rules_emitted = 0;
        {
            LiaChcEncoder body_enc(zctx);
            LiaBranchPath body_start{zctx.bool_val(true), {}, false, std::nullopt};
            for (size_t i = 0; i < state_vars.size(); ++i) {
                body_start.env.emplace(state_vars[i].name, state_syms[i]);
            }

            // Existing user invariants assumed at loop header
            z3::expr head_assump = inv_curr;
            for (const auto& uinv : ctx.loop->invariants) {
                if (auto uv = body_enc.eval_expr(uinv, body_start.env, body_start.guard, false);
                    uv.has_value() && uv->is_bool()) {
                    head_assump = head_assump && (*uv);
                }
            }

            auto guard_opt = body_enc.eval_expr(ctx.loop->cond, body_start.env, body_start.guard, false);
            if (!guard_opt.has_value() || !guard_opt->is_bool()) {
                res.diagnostic = "Spacer could not encode while loop condition in LIA";
                return res;
            }
            const z3::expr guard_z3 = *guard_opt;
            body_start.guard = guard_z3;

            // Check decreases >= 0 (and overflow of decreases if enabled)
            if (ctx.loop->decreases.has_value()) {
                if (auto dv = body_enc.eval_expr(*ctx.loop->decreases, body_start.env, guard_z3, true);
                    dv.has_value() && dv->is_int()) {
                    // Add decreases < 0 as bad state inside loop
                    z3::expr_vector qv = make_quant_vars(state_syms, body_enc.aux_vars());
                    z3::expr bad_dec = z3::forall(
                        qv,
                        z3::implies(head_assump && guard_z3 && (*dv < zctx.int_val(0)), bad_decl()));
                    const std::string bname = "bad_dec_" + std::to_string(bad_rules_emitted++);
                    fp.add_rule(bad_dec, zctx.str_symbol(bname.c_str()));
                }
            }

            // Execute loop body symbolically
            auto body_paths = body_enc.exec_block(ctx.loop->body, body_start, /*collect_bad=*/true);

            // Emit transition rules for every fallthrough path
            size_t trans_idx = 0;
            for (const auto& bp : body_paths) {
                if (bp.terminated) continue;
                std::vector<z3::expr> next_args;
                next_args.reserve(state_vars.size());
                for (size_t i = 0; i < state_vars.size(); ++i) {
                    const auto& sv = state_vars[i];
                    auto it = bp.env.find(sv.name);
                    if (it != bp.env.end()) {
                        next_args.push_back(it->second);
                    } else {
                        next_args.push_back(state_syms[i]);
                    }
                }
                z3::expr_vector qv = make_quant_vars(state_syms, body_enc.aux_vars());
                z3::expr tr = z3::forall(qv, z3::implies(head_assump && bp.guard, apply_inv(next_args)));
                const std::string tname = "trans_" + std::to_string(trans_idx++);
                fp.add_rule(tr, zctx.str_symbol(tname.c_str()));
            }

            // Emit in-loop safety Bad rules
            for (const auto& bc : body_enc.safety_bad_conds()) {
                z3::expr_vector qv = make_quant_vars(state_syms, body_enc.aux_vars());
                z3::expr br = z3::forall(qv, z3::implies(head_assump && bc, bad_decl()));
                const std::string bname = "bad_body_" + std::to_string(bad_rules_emitted++);
                fp.add_rule(br, zctx.str_symbol(bname.c_str()));
            }

            // ------------------------------------------------------------------
            // Rule 3: Post-loop Safety / Ensures Bad rules
            // ------------------------------------------------------------------
            LiaChcEncoder post_enc(zctx);
            LiaBranchPath post_start{!guard_z3, {}, false, std::nullopt};
            for (size_t i = 0; i < state_vars.size(); ++i) {
                post_start.env.emplace(state_vars[i].name, state_syms[i]);
            }

            auto post_paths = post_enc.exec_block(ctx.post_stmts, post_start, /*collect_bad=*/true);

            // Post-loop body safety bad conditions (e.g. slice_index/div after loop)
            for (const auto& bc : post_enc.safety_bad_conds()) {
                z3::expr_vector qv = make_quant_vars(state_syms, post_enc.aux_vars());
                z3::expr br = z3::forall(qv, z3::implies(head_assump && bc, bad_decl()));
                const std::string bname = "bad_post_safe_" + std::to_string(bad_rules_emitted++);
                fp.add_rule(br, zctx.str_symbol(bname.c_str()));
            }

            // Post-loop ensures clauses at Return sites (or fallthrough for Void)
            if (ctx.fn != nullptr && !ctx.fn->ensures_exprs.empty()) {
                for (const auto& pp : post_paths) {
                    if (!pp.terminated && ctx.fn->ret_type.kind != TypeKind::Void) {
                        continue;
                    }
                    std::unordered_map<std::string, z3::expr> ens_env = pp.env;
                    if (pp.ret_val.has_value()) {
                        ens_env.insert_or_assign("result", *pp.ret_val);
                    }
                    for (const auto& ens : ctx.fn->ensures_exprs) {
                        if (auto ev = post_enc.eval_expr(ens, ens_env, pp.guard, false);
                            ev.has_value() && ev->is_bool()) {
                            z3::expr_vector qv = make_quant_vars(state_syms, post_enc.aux_vars());
                            z3::expr br = z3::forall(
                                qv,
                                z3::implies(head_assump && pp.guard && !(*ev), bad_decl()));
                            const std::string bname = "bad_ens_" + std::to_string(bad_rules_emitted++);
                            fp.add_rule(br, zctx.str_symbol(bname.c_str()));
                        }
                    }
                }
            }
        }

        if (bad_rules_emitted == 0) {
            res.diagnostic = "No safety or postcondition goal available for Spacer CHC query";
            return res;
        }

        // Solve CHC query: Bad()
        z3::expr query_expr = bad_decl();
        const z3::check_result cr = fp.query(query_expr);
        if (cr != z3::unsat) {
            res.diagnostic = (cr == z3::sat)
                                 ? "Spacer found counterexample trace (Bad reachable)"
                                 : ("Spacer returned unknown: " + fp.reason_unknown());
            return res;
        }

        auto inv_z3 = extract_spacer_inv_formula(zctx, fp, inv_decl, state_syms);
        if (!inv_z3.has_value()) {
            res.diagnostic = "Spacer proved UNSAT but inductive invariant extraction returned empty";
            return res;
        }

        // Split top-level conjunction and translate each clause to canonical Telos IR Expr
        std::vector<z3::expr> raw_conjuncts;
        collect_z3_conjuncts(*inv_z3, raw_conjuncts);

        std::unordered_set<std::string> seen;
        for (const auto& inv : ctx.loop->invariants) {
            seen.insert(encode_expr_sexpr(inv));
        }

        std::vector<Expr> translated;
        for (const auto& cj : raw_conjuncts) {
            auto te = z3_expr_to_telos_expr(cj.simplify(), ctx.var_types);
            if (!te.has_value()) {
                res.diagnostic = "Failed to translate Spacer invariant clause to Telos IR: " + cj.to_string();
                return res;
            }
            if (const auto* lb = std::get_if<Expr::LitBool>(&te->node)) {
                if (lb->value) {
                    continue;  // Skip trivial `true`
                }
                res.diagnostic = "Spacer produced trivial `false` invariant clause";
                return res;
            }
            const std::string sx = encode_expr_sexpr(*te);
            if (seen.insert(sx).second) {
                translated.push_back(std::move(*te));
            }
        }

        if (translated.empty()) {
            res.diagnostic = "Spacer synthesized no new non-trivial invariant clauses";
            return res;
        }

        // Coalesce matching (gte A B) + (lte A B) pairs into canonical (eq A B)
        std::vector<Expr> coalesced;
        std::vector<bool> consumed(translated.size(), false);
        for (size_t i = 0; i < translated.size(); ++i) {
            if (consumed[i]) continue;
            if (const auto* bi = std::get_if<Expr::Binary>(&translated[i].node);
                bi != nullptr && (bi->op == BinaryOp::Gte || bi->op == BinaryOp::Lte) &&
                bi->lhs && bi->rhs) {
                const BinaryOp want = (bi->op == BinaryOp::Gte) ? BinaryOp::Lte : BinaryOp::Gte;
                bool merged = false;
                for (size_t j = i + 1; j < translated.size(); ++j) {
                    if (consumed[j]) continue;
                    if (const auto* bj = std::get_if<Expr::Binary>(&translated[j].node);
                        bj != nullptr && bj->op == want && bj->lhs && bj->rhs &&
                        *bi->lhs == *bj->lhs && *bi->rhs == *bj->rhs) {
                        consumed[i] = true;
                        consumed[j] = true;
                        coalesced.push_back(
                            Expr::make_binary(BinaryOp::Eq, bi->lhs->clone(), bi->rhs->clone()));
                        merged = true;
                        break;
                    }
                }
                if (merged) continue;
            }
            coalesced.push_back(std::move(translated[i]));
        }
        translated = std::move(coalesced);

        std::stable_sort(translated.begin(), translated.end(), [](const Expr& a, const Expr& b) {
            return invariant_sort_rank(a) < invariant_sort_rank(b);
        });

        res.ok = true;
        res.engine = "spacer";
        res.synthesized_invariants = std::move(translated);
        return res;
    } catch (const z3::exception& ex) {
        res.ok = false;
        res.diagnostic = std::string("Spacer Z3 exception: ") + ex.msg();
        return res;
    }
}

TelosModule InvariantSynthesizer::apply_synthesized_invariants(
    const TelosModule& mod,
    const std::vector<SynthesizedLoopInvariants>& synth) {
    TelosModule out = mod;
    if (synth.empty()) {
        return out;
    }
    for (size_t fi = 0; fi < out.functions.size(); ++fi) {
        const std::string body_path = "$.functions[" + std::to_string(fi) + "].body";
        splice_invariants_in_block(out.functions[fi].body, body_path, out.functions[fi].id, synth);
    }
    return out;
}

}  // namespace telos
