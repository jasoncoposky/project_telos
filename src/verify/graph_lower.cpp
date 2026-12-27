#include "telos/graph_lower.hpp"

#include "telos/codec.hpp"

#include "insight/graph/edge.hpp"
#include "insight/graph/node.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <functional>
#include <limits>
#include <map>
#include <optional>
#include <queue>
#include <set>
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

using VarNameResolver = std::function<std::string(std::string_view)>;
using VarTypeResolver = std::function<std::optional<TelosType>(std::string_view)>;
using StructLookupMap = std::unordered_map<std::string, const StructDecl*>;

constexpr bool is_unsigned_scalar(TypeKind k) noexcept {
    return k == TypeKind::U8 || k == TypeKind::U32 || k == TypeKind::U64;
}

constexpr bool is_float_scalar(TypeKind k) noexcept {
    return k == TypeKind::F32 || k == TypeKind::F64;
}

std::optional<TelosType> infer_smt_expr_type(const Expr& expr,
                                             const VarTypeResolver& type_resolver,
                                             const StructLookupMap* structs,
                                             uint32_t depth = 0) {
    if (depth > kMaxIrDepth) {
        return std::nullopt;
    }
    return std::visit(
        [&](const auto& node) -> std::optional<TelosType> {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool>) {
                return TelosType{TypeKind::Bool};
            } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                return TelosType{TypeKind::I32};
            } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                return TelosType{TypeKind::I64};
            } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                return TelosType{TypeKind::U32};
            } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                return TelosType{TypeKind::U64};
            } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                return TelosType{TypeKind::F32};
            } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                return TelosType{TypeKind::F64};
            } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                return TelosType{TypeKind::StrZ};
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                return type_resolver ? type_resolver(node.name) : std::nullopt;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (!node.operand) return std::nullopt;
                if (node.op == UnaryOp::Not) return TelosType{TypeKind::Bool};
                return infer_smt_expr_type(*node.operand, type_resolver, structs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.op == BinaryOp::Eq || node.op == BinaryOp::Neq ||
                    node.op == BinaryOp::Lt || node.op == BinaryOp::Lte ||
                    node.op == BinaryOp::Gt || node.op == BinaryOp::Gte ||
                    node.op == BinaryOp::And || node.op == BinaryOp::Or) {
                    return TelosType{TypeKind::Bool};
                }
                if (node.lhs) {
                    return infer_smt_expr_type(*node.lhs, type_resolver, structs, depth + 1);
                }
                return std::nullopt;
            } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                return node.target_type;
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (!node.slice) return std::nullopt;
                return infer_smt_expr_type(*node.slice, type_resolver, structs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen> ||
                                 std::is_same_v<T, Expr::BufLen>) {
                return TelosType{TypeKind::I64};
            } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                return TelosType::make_stack_buf(node.elem_type, node.len);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                return TelosType::make_result(TelosType{TypeKind::Arena},
                                              TelosType{TypeKind::I32});
            } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                return TelosType::make_result(TelosType::make_mut_slice(node.elem_type),
                                              TelosType{TypeKind::I32});
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                 std::is_same_v<T, Expr::ArenaCap> ||
                                 std::is_same_v<T, Expr::ArcStrongCount> ||
                                 std::is_same_v<T, Expr::ClockMonotonicNs> ||
                                 std::is_same_v<T, Expr::ClockRealtimeNs> ||
                                 std::is_same_v<T, Expr::VecLen> ||
                                 std::is_same_v<T, Expr::VecCap>) {
                return TelosType{TypeKind::I64};
            } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull> ||
                                 std::is_same_v<T, Expr::CondVarWaitTimeout> ||
                                 std::is_same_v<T, Expr::HandleIsNull>) {
                return TelosType{TypeKind::Bool};
            } else if constexpr (std::is_same_v<T, Expr::OsErrnoGet>) {
                return TelosType{TypeKind::I32};
            } else if constexpr (std::is_same_v<T, Expr::CpuCount>) {
                return TelosType{TypeKind::U32};
            } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                return TelosType::make_vec(node.elem_type);
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                return TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                return TelosType::make_result(TelosType::make_arc(node.elem_type), TelosType{TypeKind::I32});
            } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw> || std::is_same_v<T, Expr::HandleNull>) {
                return TelosType::make_handle(node.tag);
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> || std::is_same_v<T, Expr::ArcCloneRaw>) {
                return TelosType::make_arc(node.elem_type);
            } else if constexpr (std::is_same_v<T, Expr::ArcBorrowRaw>) {
                return TelosType::make_ref(node.elem_type);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice>) {
                return TelosType::make_slice(TelosType{TypeKind::U8});
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                return TelosType::make_mut_slice(TelosType{TypeKind::U8});
            } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr> || std::is_same_v<T, Expr::AlignedAllocBytes>) {
                return TelosType::make_handle("RawBuf");
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                return TelosType::make_slice(TelosType{TypeKind::U8});
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp>) {
                return TelosType{TypeKind::I32};
            } else if constexpr (std::is_same_v<T, Expr::SliceEq>) {
                return TelosType{TypeKind::Bool};
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                return TelosType{TypeKind::I64};
            } else if constexpr (std::is_same_v<T, Expr::VecReserve> || std::is_same_v<T, Expr::VecExtendSlice>) {
                return TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe>) {
                return node.target_type;
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadU16>) {
                return TelosType{TypeKind::U32};
            } else if constexpr (std::is_same_v<T, Expr::VarAddrMut> ||
                                 std::is_same_v<T, Expr::RawPtrOffset> ||
                                 std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                return TelosType::make_handle("RawBuf");
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                return node.value_type;
            } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                return TelosType{TypeKind::U64};
            } else if constexpr (std::is_same_v<T, Expr::CondVarNew>) {
                return TelosType::make_condvar();
            } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                return TelosType::make_rwlock(node.elem_type);
            } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                return TelosType::make_arc(node.elem_type);
            } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                if (!node.arc) return std::nullopt;
                auto inner = infer_smt_expr_type(*node.arc, type_resolver, structs, depth + 1);
                if (inner.has_value() && inner->elem != nullptr && inner->kind == TypeKind::Arc) {
                    return TelosType::make_ref(*inner->elem);
                }
                return std::nullopt;
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                if (!node.operand) return std::nullopt;
                auto inner = infer_smt_expr_type(*node.operand, type_resolver, structs, depth + 1);
                if (inner.has_value() && inner->elem != nullptr &&
                    (inner->kind == TypeKind::Ref || inner->kind == TypeKind::MutRef ||
                     inner->kind == TypeKind::Box)) {
                    return *inner->elem;
                }
                return std::nullopt;
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (!node.base || structs == nullptr) return std::nullopt;
                auto bty = infer_smt_expr_type(*node.base, type_resolver, structs, depth + 1);
                if (!bty.has_value()) return std::nullopt;
                const TelosType* u = &(*bty);
                while ((u->kind == TypeKind::Own || u->kind == TypeKind::Box ||
                        u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef) &&
                       u->elem != nullptr) {
                    u = u->elem.get();
                }
                if (u->kind == TypeKind::Struct) {
                    if (auto sit = structs->find(u->name); sit != structs->end()) {
                        for (const auto& f : sit->second->fields) {
                            if (f.name == node.field_name) {
                                return f.type;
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
                                 const VarNameResolver& var_resolver,
                                 const VarTypeResolver& type_resolver = {},
                                 const StructLookupMap* structs = nullptr) {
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
            } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                if (node.value > static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) {
                    return "__u64_" + std::to_string(opaque_counter++);
                }
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitF32> ||
                                 std::is_same_v<T, Expr::LitF64>) {
                return "__fp_" + std::to_string(opaque_counter++);
            } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                return "__str_" + std::to_string(opaque_counter++);
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                return var_resolver ? var_resolver(node.name) : sanitize_smt_ident(node.name);
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (!node.operand) {
                    return "0";
                }
                if (node.op == UnaryOp::Neg) {
                    const auto op_ty =
                        infer_smt_expr_type(*node.operand, type_resolver, structs, depth + 1);
                    if (op_ty.has_value() && is_float_scalar(op_ty->kind)) {
                        return "__fp_neg_" + std::to_string(opaque_counter++);
                    }
                }
                const std::string sub = format_smt_expr_impl(
                    *node.operand, opaque_counter, depth + 1, var_resolver, type_resolver, structs);
                switch (node.op) {
                    case UnaryOp::Neg:
                        return "(- " + sub + ")";
                    case UnaryOp::Not:
                        return "(! " + sub + ")";
                    default:
                        break;
                }
                return "__unary_" + std::to_string(opaque_counter++);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (!node.lhs || !node.rhs) {
                    return "0";
                }
                // Guard Z3 unbounded-Int SMTPathVerifier against IEEE-754 float semantics (NaN != NaN)
                // and unsigned modular wrapping arithmetic/comparisons (e.g. u + 1u == 0u, u == UINT64_MAX).
                if (node.op != BinaryOp::And && node.op != BinaryOp::Or) {
                    const auto lhs_ty =
                        infer_smt_expr_type(*node.lhs, type_resolver, structs, depth + 1);
                    const auto rhs_ty =
                        infer_smt_expr_type(*node.rhs, type_resolver, structs, depth + 1);
                    if ((lhs_ty.has_value() && is_float_scalar(lhs_ty->kind)) ||
                        (rhs_ty.has_value() && is_float_scalar(rhs_ty->kind))) {
                        return "__fp_bin_" + std::to_string(opaque_counter++);
                    }
                    if ((lhs_ty.has_value() && is_unsigned_scalar(lhs_ty->kind)) ||
                        (rhs_ty.has_value() && is_unsigned_scalar(rhs_ty->kind))) {
                        return "__uint_bin_" + std::to_string(opaque_counter++);
                    }
                }
                const std::string lhs = format_smt_expr_impl(
                    *node.lhs, opaque_counter, depth + 1, var_resolver, type_resolver, structs);
                const std::string rhs = format_smt_expr_impl(
                    *node.rhs, opaque_counter, depth + 1, var_resolver, type_resolver, structs);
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
                    default: break;
                }
                if (op_str.empty()) {
                    return "__bin_" + std::to_string(opaque_counter++);
                }
                return "(" + lhs + " " + std::string(op_str) + " " + rhs + ")";
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                return "__call_" + std::to_string(opaque_counter++);
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base != nullptr) {
                    if (const auto* v = std::get_if<Expr::Var>(&node.base->node)) {
                        const std::string base_name =
                            var_resolver ? var_resolver(v->name) : sanitize_smt_ident(v->name);
                        return base_name + "__field_" + sanitize_smt_ident(node.field_name);
                    }
                }
                return "__field_" + std::to_string(opaque_counter++);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice != nullptr) {
                    if (const auto* v = std::get_if<Expr::Var>(&node.slice->node)) {
                        const std::string base_name =
                            var_resolver ? var_resolver(v->name) : sanitize_smt_ident(v->name);
                        return base_name + "__len";
                    }
                }
                return "__slice_len_" + std::to_string(opaque_counter++);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf != nullptr) {
                    if (const auto* v = std::get_if<Expr::Var>(&node.buf->node)) {
                        const std::string base_name =
                            var_resolver ? var_resolver(v->name) : sanitize_smt_ident(v->name);
                        return base_name + "__len";
                    }
                }
                return "__buf_len_" + std::to_string(opaque_counter++);
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                if (node.operand != nullptr) {
                    if (const auto* v = std::get_if<Expr::Var>(&node.operand->node)) {
                        const std::string base_name =
                            var_resolver ? var_resolver(v->name) : sanitize_smt_ident(v->name);
                        return base_name + "__deref";
                    }
                }
                return "__deref_" + std::to_string(opaque_counter++);
            } else {
                (void)node;
                return "__v3_" + std::to_string(opaque_counter++);
            }
        },
        expr.node);
}

std::string format_smt_condition_scoped(const Expr& expr,
                                        const VarNameResolver& var_resolver,
                                        size_t& opaque_counter,
                                        const VarTypeResolver& type_resolver = {},
                                        const StructLookupMap* structs = nullptr) {
    return format_smt_expr_impl(expr, opaque_counter, 0, var_resolver, type_resolver, structs);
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

std::optional<int64_t> safe_neg_i64(int64_t v) noexcept {
    if (v == std::numeric_limits<int64_t>::min()) {
        return std::nullopt;
    }
    return -v;
}

std::optional<int64_t> safe_add_i64(int64_t a, int64_t b) noexcept {
    constexpr int64_t kMin = std::numeric_limits<int64_t>::min();
    constexpr int64_t kMax = std::numeric_limits<int64_t>::max();
    if (b > 0 && a > kMax - b) {
        return std::nullopt;
    }
    if (b < 0 && a < kMin - b) {
        return std::nullopt;
    }
    return a + b;
}

std::optional<int64_t> safe_sub_i64(int64_t a, int64_t b) noexcept {
    constexpr int64_t kMin = std::numeric_limits<int64_t>::min();
    constexpr int64_t kMax = std::numeric_limits<int64_t>::max();
    if (b < 0 && a > kMax + b) {
        return std::nullopt;
    }
    if (b > 0 && a < kMin + b) {
        return std::nullopt;
    }
    return a - b;
}

std::optional<int64_t> safe_mul_i64(int64_t a, int64_t b) noexcept {
    if (a == 0 || b == 0) {
        return 0;
    }
    constexpr int64_t kMin = std::numeric_limits<int64_t>::min();
    constexpr int64_t kMax = std::numeric_limits<int64_t>::max();
    if (a > 0) {
        if (b > 0) {
            if (a > kMax / b) return std::nullopt;
        } else {
            if (b < kMin / a) return std::nullopt;
        }
    } else {
        if (b > 0) {
            if (a < kMin / b) return std::nullopt;
        } else {
            if (a < kMax / b) return std::nullopt;
        }
    }
    return a * b;
}

struct AffineIntExpr {
    enum class Kind : uint8_t { Unknown, Const, Affine };
    Kind kind = Kind::Unknown;
    int64_t coeff = 0;     // a in a * src_var + constant
    int64_t constant = 0;  // b in a * src_var + constant (or c for Const)
    insight::NodeId src_var = 0;
};

using VarIdLookup = std::function<std::optional<insight::NodeId>(const std::string&)>;

AffineIntExpr extract_affine_int_expr(const Expr& expr,
                                      const VarIdLookup& lookup,
                                      uint32_t depth = 0) {
    if (depth > kMaxIrDepth) {
        return {};
    }
    return std::visit(
        [&](const auto& node) -> AffineIntExpr {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitI32>) {
                return AffineIntExpr{
                    AffineIntExpr::Kind::Const, 0, static_cast<int64_t>(node.value), 0};
            } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                return AffineIntExpr{AffineIntExpr::Kind::Const, 0, node.value, 0};
            } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                return AffineIntExpr{
                    AffineIntExpr::Kind::Const, 0, static_cast<int64_t>(node.value), 0};
            } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                if (node.value <= static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) {
                    return AffineIntExpr{
                        AffineIntExpr::Kind::Const, 0, static_cast<int64_t>(node.value), 0};
                }
                return {};
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                if (lookup) {
                    if (const auto vid = lookup(node.name); vid.has_value() && *vid != 0) {
                        return AffineIntExpr{AffineIntExpr::Kind::Affine, 1, 0, *vid};
                    }
                }
                return {};
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (node.op != UnaryOp::Neg || !node.operand) {
                    return {};
                }
                const AffineIntExpr sub =
                    extract_affine_int_expr(*node.operand, lookup, depth + 1);
                if (sub.kind == AffineIntExpr::Kind::Const) {
                    if (const auto nv = safe_neg_i64(sub.constant); nv.has_value()) {
                        return AffineIntExpr{AffineIntExpr::Kind::Const, 0, *nv, 0};
                    }
                    return {};
                }
                if (sub.kind == AffineIntExpr::Kind::Affine) {
                    const auto na = safe_neg_i64(sub.coeff);
                    const auto nb = safe_neg_i64(sub.constant);
                    if (na.has_value() && nb.has_value()) {
                        return AffineIntExpr{
                            AffineIntExpr::Kind::Affine, *na, *nb, sub.src_var};
                    }
                }
                return {};
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (!node.lhs || !node.rhs) {
                    return {};
                }
                if (node.op != BinaryOp::Add && node.op != BinaryOp::Sub &&
                    node.op != BinaryOp::Mul) {
                    return {};
                }
                const AffineIntExpr lhs = extract_affine_int_expr(*node.lhs, lookup, depth + 1);
                const AffineIntExpr rhs = extract_affine_int_expr(*node.rhs, lookup, depth + 1);
                if (lhs.kind == AffineIntExpr::Kind::Unknown ||
                    rhs.kind == AffineIntExpr::Kind::Unknown) {
                    return {};
                }
                if (node.op == BinaryOp::Add) {
                    if (lhs.kind == AffineIntExpr::Kind::Const &&
                        rhs.kind == AffineIntExpr::Kind::Const) {
                        if (const auto s = safe_add_i64(lhs.constant, rhs.constant); s.has_value()) {
                            return AffineIntExpr{AffineIntExpr::Kind::Const, 0, *s, 0};
                        }
                        return {};
                    }
                    if (lhs.kind == AffineIntExpr::Kind::Affine &&
                        rhs.kind == AffineIntExpr::Kind::Const) {
                        if (const auto nb = safe_add_i64(lhs.constant, rhs.constant);
                            nb.has_value()) {
                            return AffineIntExpr{
                                AffineIntExpr::Kind::Affine, lhs.coeff, *nb, lhs.src_var};
                        }
                        return {};
                    }
                    if (lhs.kind == AffineIntExpr::Kind::Const &&
                        rhs.kind == AffineIntExpr::Kind::Affine) {
                        if (const auto nb = safe_add_i64(lhs.constant, rhs.constant);
                            nb.has_value()) {
                            return AffineIntExpr{
                                AffineIntExpr::Kind::Affine, rhs.coeff, *nb, rhs.src_var};
                        }
                        return {};
                    }
                    if (lhs.kind == AffineIntExpr::Kind::Affine &&
                        rhs.kind == AffineIntExpr::Kind::Affine &&
                        lhs.src_var == rhs.src_var) {
                        const auto na = safe_add_i64(lhs.coeff, rhs.coeff);
                        const auto nb = safe_add_i64(lhs.constant, rhs.constant);
                        if (na.has_value() && nb.has_value()) {
                            if (*na == 0) {
                                return AffineIntExpr{AffineIntExpr::Kind::Const, 0, *nb, 0};
                            }
                            return AffineIntExpr{
                                AffineIntExpr::Kind::Affine, *na, *nb, lhs.src_var};
                        }
                    }
                    return {};
                }
                if (node.op == BinaryOp::Sub) {
                    if (lhs.kind == AffineIntExpr::Kind::Const &&
                        rhs.kind == AffineIntExpr::Kind::Const) {
                        if (const auto d = safe_sub_i64(lhs.constant, rhs.constant); d.has_value()) {
                            return AffineIntExpr{AffineIntExpr::Kind::Const, 0, *d, 0};
                        }
                        return {};
                    }
                    if (lhs.kind == AffineIntExpr::Kind::Affine &&
                        rhs.kind == AffineIntExpr::Kind::Const) {
                        if (const auto nb = safe_sub_i64(lhs.constant, rhs.constant);
                            nb.has_value()) {
                            return AffineIntExpr{
                                AffineIntExpr::Kind::Affine, lhs.coeff, *nb, lhs.src_var};
                        }
                        return {};
                    }
                    if (lhs.kind == AffineIntExpr::Kind::Const &&
                        rhs.kind == AffineIntExpr::Kind::Affine) {
                        const auto na = safe_neg_i64(rhs.coeff);
                        const auto nb = safe_sub_i64(lhs.constant, rhs.constant);
                        if (na.has_value() && nb.has_value()) {
                            return AffineIntExpr{
                                AffineIntExpr::Kind::Affine, *na, *nb, rhs.src_var};
                        }
                        return {};
                    }
                    if (lhs.kind == AffineIntExpr::Kind::Affine &&
                        rhs.kind == AffineIntExpr::Kind::Affine &&
                        lhs.src_var == rhs.src_var) {
                        const auto na = safe_sub_i64(lhs.coeff, rhs.coeff);
                        const auto nb = safe_sub_i64(lhs.constant, rhs.constant);
                        if (na.has_value() && nb.has_value()) {
                            if (*na == 0) {
                                return AffineIntExpr{AffineIntExpr::Kind::Const, 0, *nb, 0};
                            }
                            return AffineIntExpr{
                                AffineIntExpr::Kind::Affine, *na, *nb, lhs.src_var};
                        }
                    }
                    return {};
                }
                // BinaryOp::Mul
                if (lhs.kind == AffineIntExpr::Kind::Const &&
                    rhs.kind == AffineIntExpr::Kind::Const) {
                    if (const auto p = safe_mul_i64(lhs.constant, rhs.constant); p.has_value()) {
                        return AffineIntExpr{AffineIntExpr::Kind::Const, 0, *p, 0};
                    }
                    return {};
                }
                if (lhs.kind == AffineIntExpr::Kind::Affine &&
                    rhs.kind == AffineIntExpr::Kind::Const) {
                    if (rhs.constant == 0) {
                        return AffineIntExpr{AffineIntExpr::Kind::Const, 0, 0, 0};
                    }
                    const auto na = safe_mul_i64(lhs.coeff, rhs.constant);
                    const auto nb = safe_mul_i64(lhs.constant, rhs.constant);
                    if (na.has_value() && nb.has_value()) {
                        return AffineIntExpr{
                            AffineIntExpr::Kind::Affine, *na, *nb, lhs.src_var};
                    }
                    return {};
                }
                if (lhs.kind == AffineIntExpr::Kind::Const &&
                    rhs.kind == AffineIntExpr::Kind::Affine) {
                    if (lhs.constant == 0) {
                        return AffineIntExpr{AffineIntExpr::Kind::Const, 0, 0, 0};
                    }
                    const auto na = safe_mul_i64(lhs.constant, rhs.coeff);
                    const auto nb = safe_mul_i64(lhs.constant, rhs.constant);
                    if (na.has_value() && nb.has_value()) {
                        return AffineIntExpr{
                            AffineIntExpr::Kind::Affine, *na, *nb, rhs.src_var};
                    }
                    return {};
                }
                return {};
            } else {
                (void)node;
                return {};
            }
        },
        expr.node);
}

class GraphLowerer {
public:
    GraphLowerer(const TelosModule& mod,
                 uint32_t module_index,
                 const ImportedSymbolTable* imports)
        : workspace_mode_(false) {
        mods_.emplace_back();
        auto& mc = mods_.back();
        mc.mod = &mod;
        mc.module_index = module_index;
        mc.imports = imports;
        init_mod_type_maps(mc);
    }

    GraphLowerer(const std::vector<TelosModule>& ordered_modules,
                 const std::unordered_map<std::string, ImportedSymbolTable>& import_tables)
        : workspace_mode_(true) {
        mods_.reserve(ordered_modules.size());
        for (size_t i = 0; i < ordered_modules.size(); ++i) {
            mods_.emplace_back();
            auto& mc = mods_.back();
            mc.mod = &ordered_modules[i];
            mc.module_index = static_cast<uint32_t>(i + 1);
            if (const auto it = import_tables.find(ordered_modules[i].module_name);
                it != import_tables.end()) {
                mc.imports = &it->second;
            }
            mod_index_by_name_.emplace(ordered_modules[i].module_name, i);
            init_mod_type_maps(mc);
        }
    }

    LoweredGraph run_single() {
        pass1_create_symbols();
        pass1b_wire_imports();
        pass2_lower_bodies();
        pass3_wire_call_returns();

        LoweredGraph res;
        res.graph = std::move(ws_out_.graph);
        res.node_id_to_json_path = std::move(ws_out_.node_id_to_json_path);
        res.symbol_id_to_node_id = std::move(ws_out_.symbol_id_to_node_id);
        res.fn_entry_nodes = std::move(ws_out_.fn_entry_nodes);
        res.branches.reserve(ws_out_.branches.size());
        for (auto& wb : ws_out_.branches) {
            res.branches.push_back(std::move(wb.branch));
        }
        return res;
    }

    LoweredWorkspaceGraph run_workspace() {
        pass1_create_symbols();
        pass1b_wire_imports();
        pass2_lower_bodies();
        pass3_wire_call_returns();
        return std::move(ws_out_);
    }

private:
    static constexpr size_t kMaxSpecializationsPerFn = 64;

    using ScopeMap = std::unordered_map<std::string, insight::NodeId>;
    using ScopeStack = std::vector<ScopeMap>;

    struct ModCtx {
        const TelosModule* mod = nullptr;
        uint32_t module_index = 0;
        uint64_t next_local_id = 1;
        const ImportedSymbolTable* imports = nullptr;

        StructLookupMap structs;
        std::unordered_map<std::string, const EnumDecl*> enums;

        ScopeMap local_globals;
        ScopeMap local_globals_by_id;
        ScopeMap scope0_globals;

        std::unordered_map<std::string, insight::NodeId> sym_nodes;
        std::unordered_map<std::string, insight::NodeId> fn_exits;
        std::unordered_map<std::string, std::pair<size_t, size_t>> fn_ref_by_callee_id;
        std::unordered_map<std::string, TaintRole> callee_taint_role;
        std::unordered_map<std::string, TypestateOp> callee_typestate_op;
        std::unordered_map<std::string, std::string> callee_name;

        std::vector<insight::NodeId> fn_sym_nodes;
        std::vector<insight::NodeId> fn_entry_by_index;
        std::vector<insight::NodeId> fn_exit_by_index;
        std::vector<ScopeMap> fn_param_scopes;
    };

    struct SpecResult {
        insight::NodeId sym = 0;
        insight::NodeId entry = 0;
        insight::NodeId exit = 0;
    };

    ModCtx& cur_mod() noexcept { return mods_[active_mod_idx_]; }
    const ModCtx& cur_mod() const noexcept { return mods_[active_mod_idx_]; }

    std::string format_node_json_path(const std::string& local_path) const {
        if (!workspace_mode_) {
            return local_path;
        }
        return cur_mod().mod->module_name + ":" + local_path;
    }

    std::string format_symbol_key(const std::string& local_id) const {
        if (!workspace_mode_) {
            return local_id;
        }
        return cur_mod().mod->module_name + "::" + local_id;
    }

    insight::NodeId alloc_node_id() {
        auto& mc = cur_mod();
        if (mc.module_index == 0) {
            return ws_out_.graph.allocate_node_id();
        }
        return (static_cast<uint64_t>(mc.module_index) << 32) | (mc.next_local_id++);
    }

    insight::NodeId add_symbol_node(insight::SymbolKind kind, std::string name) {
        const insight::NodeId id = alloc_node_id();
        insight::Node node;
        node.id = id;
        node.category = insight::NodeCategory::Symbol;
        node.subkind = static_cast<uint32_t>(kind);
        node.name = std::move(name);
        ws_out_.graph.add_node(std::move(node));
        return id;
    }

    insight::NodeId add_control_node(insight::ControlKind kind, std::string label) {
        const insight::NodeId id = alloc_node_id();
        insight::Node node;
        node.id = id;
        node.category = insight::NodeCategory::Control;
        node.subkind = static_cast<uint32_t>(kind);
        node.name = std::move(label);
        ws_out_.graph.add_node(std::move(node));
        return id;
    }

    insight::NodeId add_data_node(insight::DataKind kind, std::string expr_repr) {
        const insight::NodeId id = alloc_node_id();
        insight::Node node;
        node.id = id;
        node.category = insight::NodeCategory::Data;
        node.subkind = static_cast<uint32_t>(kind);
        node.name = std::move(expr_repr);
        ws_out_.graph.add_node(std::move(node));
        return id;
    }

    static void init_mod_type_maps(ModCtx& mc) {
        const TelosModule& mod = *mc.mod;
        mc.structs.reserve(mod.structs.size() * 2 +
                           (mc.imports != nullptr ? mc.imports->canonical_structs.size() * 2 : 0));
        for (const auto& s : mod.structs) {
            mc.structs.emplace(s.name, &s);
            if (!mod.module_name.empty()) {
                mc.structs.emplace(mod.module_name + "::" + s.name, &s);
            }
        }
        mc.enums.reserve(mod.enums.size() * 2 +
                         (mc.imports != nullptr ? mc.imports->canonical_enums.size() * 2 : 0));
        for (const auto& e : mod.enums) {
            mc.enums.emplace(e.name, &e);
            if (!mod.module_name.empty()) {
                mc.enums.emplace(mod.module_name + "::" + e.name, &e);
            }
        }
        if (mc.imports != nullptr) {
            for (const auto& [ckey, sd] : mc.imports->canonical_structs) {
                mc.structs.emplace(ckey, &sd);
            }
            for (const auto& [ckey, ed] : mc.imports->canonical_enums) {
                mc.enums.emplace(ckey, &ed);
            }
            for (const auto& [alias, view] : mc.imports->modules_by_alias) {
                for (const auto& s : view.structs) {
                    const std::string ckey = view.module_name + "::" + s.name;
                    const StructDecl* ptr = &s;
                    if (const auto it = mc.imports->canonical_structs.find(ckey);
                        it != mc.imports->canonical_structs.end()) {
                        ptr = &it->second;
                    }
                    mc.structs.insert_or_assign(alias + "::" + s.name, ptr);
                    mc.structs.try_emplace(ckey, ptr);
                }
                for (const auto& e : view.enums) {
                    const std::string ckey = view.module_name + "::" + e.name;
                    const EnumDecl* ptr = &e;
                    if (const auto it = mc.imports->canonical_enums.find(ckey);
                        it != mc.imports->canonical_enums.end()) {
                        ptr = &it->second;
                    }
                    mc.enums.insert_or_assign(alias + "::" + e.name, ptr);
                    mc.enums.try_emplace(ckey, ptr);
                }
            }
        }
    }

    static bool is_mutex_value_type(const TelosType& t) {
        const TelosType* u = &t;
        uint32_t hops = 0;
        while ((u->kind == TypeKind::Own || u->kind == TypeKind::Box) &&
               u->elem != nullptr && hops < kMaxTypeDepth) {
            u = u->elem.get();
            ++hops;
        }
        return u->kind == TypeKind::Mutex;
    }

    static bool is_ref_mutex_type(const TelosType& t) {
        return t.kind == TypeKind::Ref && t.elem != nullptr && is_mutex_value_type(*t.elem);
    }

    bool struct_contains_mutex(const StructLookupMap& structs,
                               const std::string& struct_name,
                               uint32_t depth = 0) const {
        if (depth > kMaxTypeDepth) {
            return false;
        }
        auto it = structs.find(struct_name);
        if (it == structs.end()) {
            return false;
        }
        for (const auto& f : it->second->fields) {
            if (is_mutex_value_type(f.type)) {
                return true;
            }
            const TelosType* u = &f.type;
            uint32_t hops = 0;
            while ((u->kind == TypeKind::Own || u->kind == TypeKind::Box) &&
                   u->elem != nullptr && hops < kMaxTypeDepth) {
                u = u->elem.get();
                ++hops;
            }
            if (u->kind == TypeKind::Struct && struct_contains_mutex(structs, u->name, depth + 1)) {
                return true;
            }
        }
        return false;
    }

    bool is_lock_carrying_ref_param(const StructLookupMap& structs, const TelosType& t) const {
        if (is_ref_mutex_type(t)) {
            return true;
        }
        if (t.kind == TypeKind::Ref && t.elem != nullptr) {
            const TelosType* u = t.elem.get();
            uint32_t hops = 0;
            while ((u->kind == TypeKind::Own || u->kind == TypeKind::Box) &&
                   u->elem != nullptr && hops < kMaxTypeDepth) {
                u = u->elem.get();
                ++hops;
            }
            if (u->kind == TypeKind::Struct && struct_contains_mutex(structs, u->name)) {
                return true;
            }
        }
        return false;
    }

    insight::NodeId resolve_canonical_lock_root(insight::NodeId nid) const {
        insight::NodeId curr = nid;
        for (uint32_t hops = 0; hops < kMaxTypeDepth; ++hops) {
            auto it = canonical_lock_target_.find(curr);
            if (it == canonical_lock_target_.end() || it->second == 0 || it->second == curr) {
                break;
            }
            curr = it->second;
        }
        return curr;
    }

    insight::NodeId get_or_create_struct_field_node(insight::NodeId base_node,
                                                     const std::string& field_name,
                                                     const TelosType& field_type,
                                                     const std::string& stmt_path) {
        const insight::NodeId root = resolve_canonical_lock_root(base_node);
        const std::pair<insight::NodeId, std::string> key{root, field_name};
        if (auto it = struct_field_nodes_.find(key); it != struct_field_nodes_.end()) {
            return it->second;
        }
        const insight::Node* root_node = ws_out_.graph.get_node(root);
        const std::string base_label =
            (root_node != nullptr && !root_node->name.empty())
                ? root_node->name
                : ("struct_" + std::to_string(root));
        const std::string full_name = base_label + "." + field_name;
        const insight::NodeId fid = add_data_node(insight::DataKind::Variable, full_name);
        ws_out_.graph.set_node_property(fid, "var_name", full_name);
        ws_out_.graph.set_node_property(fid, "has_init", "true");
        if (is_mutex_value_type(field_type)) {
            ws_out_.graph.set_node_property(fid, "type", "pthread_mutex_t");
            concrete_mutex_nodes_.insert(fid);
        } else {
            ws_out_.graph.set_node_property(fid, "type", std::string(type_to_string(field_type)));
        }
        var_node_types_[fid] = field_type;
        struct_field_nodes_.emplace(key, fid);
        ws_out_.node_id_to_json_path[fid] = format_node_json_path(stmt_path);
        return fid;
    }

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
        const insight::NodeId bb = add_control_node(insight::ControlKind::BasicBlock, std::move(label));
        ws_out_.graph.add_edge(fn_sym, bb, insight::EdgeKind::CONTAINS);
        ws_out_.node_id_to_json_path[bb] = format_node_json_path(json_path);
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

    static void collect_mut_borrowed_outer_vars_expr(
        const Expr& expr,
        const ScopeStack& outer_scopes,
        const std::vector<std::unordered_set<std::string>>& inner_scopes,
        std::unordered_set<insight::NodeId>& modified_vars,
        uint32_t depth) {
        if (depth > kMaxIrDepth) {
            return;
        }
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::BorrowMut> ||
                              std::is_same_v<T, Expr::BufAsMutSlice>) {
                    if (!is_shadowed(inner_scopes, node.var_name)) {
                        if (const auto vid = lookup_var(outer_scopes, node.var_name); vid.has_value()) {
                            modified_vars.insert(*vid);
                        }
                    }
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (node.operand) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.operand, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (node.lhs) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.lhs, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                    if (node.rhs) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.rhs, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    for (const auto& arg : node.args) {
                        collect_mut_borrowed_outer_vars_expr(
                            arg, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    for (const auto& fv : node.field_values) {
                        collect_mut_borrowed_outer_vars_expr(
                            fv, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (node.base) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.base, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    if (node.payload) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.payload, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr>) {
                    if (node.value) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.value, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (node.slice) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.slice, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    if (node.slice) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.slice, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                    if (node.index) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.index, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                    if (node.slice) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.slice, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                    if (node.offset) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.offset, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    if (node.slice) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.slice, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                    if (node.start) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.start, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                    if (node.len) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.len, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Deref> ||
                                     std::is_same_v<T, Expr::Cast> ||
                                     std::is_same_v<T, Expr::BitCast>) {
                    if (node.operand) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.operand, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                    if (node.value) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.value, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    if (node.len) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.len, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (node.buf) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.buf, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                     std::is_same_v<T, Expr::AtomicNew>) {
                    if (node.init) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.init, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    if (node.target) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.target, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    if (node.target) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.target, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                    if (node.delta) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.delta, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    if (node.target) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.target, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                    if (node.expected) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.expected, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                    if (node.desired) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.desired, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                    for (const auto& arg : node.args) {
                        collect_mut_borrowed_outer_vars_expr(
                            arg, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    }
                }
            },
            expr.node);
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
                        if (node.init.has_value()) {
                            collect_mut_borrowed_outer_vars_expr(
                                *node.init, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        }
                        inner_scopes.back().insert(node.name);
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        collect_mut_borrowed_outer_vars_expr(
                            node.value, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        if (!is_shadowed(inner_scopes, node.name)) {
                            if (const auto vid = lookup_var(outer_scopes, node.name); vid.has_value()) {
                                modified_vars.insert(*vid);
                            }
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                         std::is_same_v<T, Stmt::DerefAssign>) {
                        collect_mut_borrowed_outer_vars_expr(
                            node.value, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        if (!is_shadowed(inner_scopes, node.var_name)) {
                            if (const auto vid = lookup_var(outer_scopes, node.var_name); vid.has_value()) {
                                modified_vars.insert(*vid);
                            }
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                        if (node.value.has_value()) {
                            collect_mut_borrowed_outer_vars_expr(
                                *node.value, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                        collect_mut_borrowed_outer_vars_expr(
                            node.expr, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        collect_mut_borrowed_outer_vars_expr(
                            node.cond, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        inner_scopes.emplace_back();
                        collect_assigned_outer_vars_impl(
                            node.then_body, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        inner_scopes.pop_back();
                        inner_scopes.emplace_back();
                        collect_assigned_outer_vars_impl(
                            node.else_body, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        inner_scopes.pop_back();
                    } else if constexpr (std::is_same_v<T, Stmt::While>) {
                        collect_mut_borrowed_outer_vars_expr(
                            node.cond, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        inner_scopes.emplace_back();
                        collect_assigned_outer_vars_impl(
                            node.body, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        inner_scopes.pop_back();
                    } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                        collect_mut_borrowed_outer_vars_expr(
                            node.scrutinee, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        for (const auto& arm : node.arms) {
                            inner_scopes.emplace_back();
                            if (arm.bind_name.has_value()) {
                                inner_scopes.back().insert(*arm.bind_name);
                            }
                            collect_assigned_outer_vars_impl(
                                arm.body, outer_scopes, inner_scopes, modified_vars, depth + 1);
                            inner_scopes.pop_back();
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                        collect_mut_borrowed_outer_vars_expr(
                            node.index, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        collect_mut_borrowed_outer_vars_expr(
                            node.value, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        if (!is_shadowed(inner_scopes, node.var_name)) {
                            if (const auto vid = lookup_var(outer_scopes, node.var_name); vid.has_value()) {
                                modified_vars.insert(*vid);
                            }
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                        collect_mut_borrowed_outer_vars_expr(
                            node.offset, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        collect_mut_borrowed_outer_vars_expr(
                            node.value, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        if (!is_shadowed(inner_scopes, node.var_name)) {
                            if (const auto vid = lookup_var(outer_scopes, node.var_name); vid.has_value()) {
                                modified_vars.insert(*vid);
                            }
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                        collect_mut_borrowed_outer_vars_expr(
                            node.dst, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        collect_mut_borrowed_outer_vars_expr(
                            node.dst_ofs, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        collect_mut_borrowed_outer_vars_expr(
                            node.src, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        collect_mut_borrowed_outer_vars_expr(
                            node.src_ofs, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        collect_mut_borrowed_outer_vars_expr(
                            node.len, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        const Expr* cur_dst = &node.dst;
                        uint32_t hops = 0;
                        while (cur_dst != nullptr && hops < kMaxIrDepth) {
                            if (const auto* ss = std::get_if<Expr::SubSlice>(&cur_dst->node)) {
                                cur_dst = ss->slice.get();
                                ++hops;
                                continue;
                            }
                            if (const auto* v = std::get_if<Expr::Var>(&cur_dst->node)) {
                                if (!is_shadowed(inner_scopes, v->name)) {
                                    if (const auto vid = lookup_var(outer_scopes, v->name);
                                        vid.has_value()) {
                                        modified_vars.insert(*vid);
                                    }
                                }
                            } else if (const auto* bms =
                                           std::get_if<Expr::BufAsMutSlice>(&cur_dst->node)) {
                                if (!is_shadowed(inner_scopes, bms->var_name)) {
                                    if (const auto vid = lookup_var(outer_scopes, bms->var_name);
                                        vid.has_value()) {
                                        modified_vars.insert(*vid);
                                    }
                                }
                            }
                            break;
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                        collect_mut_borrowed_outer_vars_expr(
                            node.target, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        collect_mut_borrowed_outer_vars_expr(
                            node.value, outer_scopes, inner_scopes, modified_vars, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                        collect_mut_borrowed_outer_vars_expr(
                            node.mutex_expr, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        inner_scopes.emplace_back();
                        inner_scopes.back().insert(node.guard_name);
                        collect_assigned_outer_vars_impl(
                            node.body, outer_scopes, inner_scopes, modified_vars, depth + 1);
                        inner_scopes.pop_back();
                    }
                },
                stmt.node);
        }
    }

    static void collect_assigned_outer_vars(const Expr& while_cond,
                                            const std::vector<Stmt>& stmts,
                                            const ScopeStack& outer_scopes,
                                            std::unordered_set<insight::NodeId>& modified_vars,
                                            uint32_t depth) {
        std::vector<std::unordered_set<std::string>> inner_scopes;
        inner_scopes.emplace_back();
        collect_mut_borrowed_outer_vars_expr(
            while_cond, outer_scopes, inner_scopes, modified_vars, depth);
        collect_assigned_outer_vars_impl(stmts, outer_scopes, inner_scopes, modified_vars, depth);
    }

    void pass1_create_symbols() {
        for (size_t m_idx = 0; m_idx < mods_.size(); ++m_idx) {
            active_mod_idx_ = m_idx;
            auto& mc = mods_[m_idx];
            const TelosModule& mod = *mc.mod;

            for (size_t i = 0; i < mod.globals.size(); ++i) {
                const auto& g = mod.globals[i];
                const std::string g_path = "$.globals[" + std::to_string(i) + "]";
                const std::string g_label =
                    workspace_mode_ ? (mod.module_name + "::" + g.name) : g.name;
                const insight::NodeId gid =
                    add_symbol_node(insight::SymbolKind::GlobalVar, g_label);
                ws_out_.graph.set_node_property(gid, "var_name", g_label);
                ws_out_.graph.set_node_property(gid, "has_init", "true");
                ws_out_.graph.set_node_property(gid, "telos.global_id", g.id);
                ws_out_.graph.set_node_property(gid, "telos.symbol_id", g.id);
                ws_out_.graph.set_node_property(gid, "telos.module_name", mod.module_name);
                if (is_mutex_value_type(g.type)) {
                    ws_out_.graph.set_node_property(gid, "type", "pthread_mutex_t");
                    concrete_mutex_nodes_.insert(gid);
                } else if (g.type.kind == TypeKind::Atomic) {
                    ws_out_.graph.set_node_property(gid, "type", "std::atomic");
                } else {
                    ws_out_.graph.set_node_property(gid, "type", std::string(type_to_string(g.type)));
                }
                mc.local_globals[g.name] = gid;
                mc.local_globals_by_id[g.id] = gid;
                mc.sym_nodes[g.id] = gid;
                var_node_types_[gid] = g.type;
                ws_out_.symbol_id_to_node_id[format_symbol_key(g.id)] = gid;
                ws_out_.node_id_to_json_path[gid] = format_node_json_path(g_path);
                ws_out_.node_id_to_symbol_info[gid] =
                    WorkspaceSymbolInfo{mod.module_name, g.id, "global", g_path};
                var_ssa_version_[gid] = 0;
                var_next_version_[gid] = 1;

                // Paired DataKind::Variable storage shadow node so insight's TaintAnalysisProblem
                // (which propagates DFG strictly through NodeCategory::Data nodes) tracks taint
                // across GlobalDecl atomic_store/atomic_load and with_lock accesses without
                // disturbing SymbolKind::GlobalVar for ConcurrencyAnalyzer/SDGSlicer/ModRefClusterer.
                const insight::NodeId g_data_id =
                    add_data_node(insight::DataKind::Variable, g_label + "__data");
                ws_out_.graph.set_node_property(g_data_id, "var_name", g_label + "__data");
                ws_out_.graph.set_node_property(g_data_id, "has_init", "true");
                ws_out_.graph.set_node_property(g_data_id, "type", "std::atomic");
                ws_out_.node_id_to_json_path[g_data_id] = format_node_json_path(g_path);
                global_data_shadow_[gid] = g_data_id;
            }

            for (size_t i = 0; i < mod.externs.size(); ++i) {
                const auto& ext = mod.externs[i];
                const std::string ext_path = "$.externs[" + std::to_string(i) + "]";
                const std::string ext_sym_name =
                    workspace_mode_ ? (mod.module_name + "::extern::" + ext.c_name) : ext.c_name;
                const insight::NodeId sym =
                    add_symbol_node(insight::SymbolKind::Function, ext_sym_name);
                ws_out_.graph.set_node_property(sym, "telos.symbol_id", ext.id);
                ws_out_.graph.set_node_property(sym, "telos.module_name", mod.module_name);
                ws_out_.graph.set_node_property(sym, "telos.is_extern", "true");
                ws_out_.graph.set_node_property(sym, "telos.effects", format_effects_attr(ext.effects));
                ws_out_.graph.set_node_property(sym, "simple_name", ext_sym_name);
                ws_out_.graph.set_node_property(sym, "ret_type", std::string(type_to_string(ext.ret_type)));
                if (ext.taint_role != TaintRole::None) {
                    ws_out_.graph.set_node_property(
                        sym, "telos.taint_role", std::string(taint_role_to_string(ext.taint_role)));
                }
                if (ext.typestate_op != TypestateOp::None) {
                    ws_out_.graph.set_node_property(
                        sym, "telos.typestate_op", std::string(typestate_op_to_string(ext.typestate_op)));
                }

                mc.callee_taint_role[ext.id] = ext.taint_role;
                mc.callee_typestate_op[ext.id] = ext.typestate_op;
                mc.callee_name[ext.id] = ext_sym_name;
                mc.sym_nodes[ext.id] = sym;

                ws_out_.symbol_id_to_node_id[format_symbol_key(ext.id)] = sym;
                ws_out_.node_id_to_json_path[sym] = format_node_json_path(ext_path);
                ws_out_.node_id_to_symbol_info[sym] =
                    WorkspaceSymbolInfo{mod.module_name, ext.id, "extern", ext_path};
            }

            mc.fn_sym_nodes.resize(mod.functions.size(), 0);
            mc.fn_entry_by_index.resize(mod.functions.size(), 0);
            mc.fn_exit_by_index.resize(mod.functions.size(), 0);
            mc.fn_param_scopes.resize(mod.functions.size());
            for (size_t i = 0; i < mod.functions.size(); ++i) {
                const auto& fn = mod.functions[i];
                const std::string fn_path = "$.functions[" + std::to_string(i) + "]";
                const std::string fn_sym_name =
                    workspace_mode_ ? (mod.module_name + "::" + fn.name) : fn.name;
                const insight::NodeId sym =
                    add_symbol_node(insight::SymbolKind::Function, fn_sym_name);
                ws_out_.graph.set_node_property(sym, "telos.symbol_id", fn.id);
                ws_out_.graph.set_node_property(sym, "telos.module_name", mod.module_name);
                ws_out_.graph.set_node_property(sym, "telos.export_c", fn.export_c ? "true" : "false");
                ws_out_.graph.set_node_property(sym, "telos.effects", format_effects_attr(fn.effects));
                ws_out_.graph.set_node_property(sym, "simple_name", fn_sym_name);
                ws_out_.graph.set_node_property(sym, "ret_type", std::string(type_to_string(fn.ret_type)));
                if (fn.taint_role != TaintRole::None) {
                    ws_out_.graph.set_node_property(
                        sym, "telos.taint_role", std::string(taint_role_to_string(fn.taint_role)));
                }
                if (fn.typestate_op != TypestateOp::None) {
                    ws_out_.graph.set_node_property(
                        sym, "telos.typestate_op", std::string(typestate_op_to_string(fn.typestate_op)));
                }

                mc.callee_taint_role[fn.id] = fn.taint_role;
                mc.callee_typestate_op[fn.id] = fn.typestate_op;
                mc.callee_name[fn.id] = fn_sym_name;
                mc.fn_ref_by_callee_id[fn.id] = {m_idx, i};
                mc.sym_nodes[fn.id] = sym;

                ws_out_.symbol_id_to_node_id[format_symbol_key(fn.id)] = sym;
                ws_out_.node_id_to_json_path[sym] = format_node_json_path(fn_path);
                ws_out_.node_id_to_symbol_info[sym] =
                    WorkspaceSymbolInfo{mod.module_name, fn.id, "fn", fn_path};
                mc.fn_sym_nodes[i] = sym;

                const insight::NodeId fn_entry =
                    add_control_node(insight::ControlKind::FunctionEntry, fn_sym_name + "_entry");
                const insight::NodeId fn_exit =
                    add_control_node(insight::ControlKind::FunctionExit, fn_sym_name + "_exit");

                ws_out_.graph.add_edge(sym, fn_entry, insight::EdgeKind::CONTAINS);
                ws_out_.graph.add_edge(sym, fn_exit, insight::EdgeKind::CONTAINS);
                ws_out_.graph.add_edge(sym, fn_entry, insight::EdgeKind::CONTROLS);

                ws_out_.fn_entry_nodes[format_symbol_key(fn.id)] = fn_entry;
                mc.fn_exits[fn.id] = fn_exit;
                mc.fn_entry_by_index[i] = fn_entry;
                mc.fn_exit_by_index[i] = fn_exit;
                ws_out_.node_id_to_json_path[fn_entry] = format_node_json_path(fn_path);
                ws_out_.node_id_to_json_path[fn_exit] = format_node_json_path(fn_path);

                std::vector<insight::NodeId> param_nodes;
                param_nodes.reserve(fn.params.size());
                for (size_t p_idx = 0; p_idx < fn.params.size(); ++p_idx) {
                    const auto& p = fn.params[p_idx];
                    const insight::NodeId param_node =
                        add_data_node(insight::DataKind::Parameter, p.name);
                    ws_out_.graph.set_node_property(param_node, "var_name", p.name);
                    ws_out_.graph.set_node_property(param_node, "is_parameter", "true");
                    ws_out_.graph.set_node_property(param_node, "param_index", std::to_string(p_idx));
                    if (is_mutex_value_type(p.type) || is_ref_mutex_type(p.type)) {
                        // Register mutex params AND root ref<mutex<T>> params as concrete mutex nodes so
                        // standalone/exported root functions like `export fn foo(m: ref<mutex<i64>>)`
                        // specialize downstream callees with `foo::m` and detect interprocedural DoubleLock!
                        ws_out_.graph.set_node_property(param_node, "type", "pthread_mutex_t");
                        concrete_mutex_nodes_.insert(param_node);
                    } else if (p.type.kind == TypeKind::Atomic) {
                        ws_out_.graph.set_node_property(param_node, "type", "std::atomic");
                    } else {
                        ws_out_.graph.set_node_property(param_node, "type", std::string(type_to_string(p.type)));
                    }
                    var_node_types_[param_node] = p.type;

                    ws_out_.graph.add_edge(sym, param_node, insight::EdgeKind::CONTAINS);
                    ws_out_.graph.add_edge(fn_entry, param_node, insight::EdgeKind::DEFINES);
                    ws_out_.node_id_to_json_path[param_node] =
                        format_node_json_path(fn_path + ".params[" + std::to_string(p_idx) + "]");
                    mc.fn_param_scopes[i][p.name] = param_node;
                    param_nodes.push_back(param_node);
                    var_ssa_version_[param_node] = 0;
                    var_next_version_[param_node] = 1;
                }
                fn_param_nodes_by_sym_[sym] = std::move(param_nodes);
            }
        }
    }

    void pass1b_wire_imports() {
        for (size_t m_idx = 0; m_idx < mods_.size(); ++m_idx) {
            active_mod_idx_ = m_idx;
            auto& mc = mods_[m_idx];
            mc.scope0_globals = mc.local_globals;
            if (mc.imports == nullptr) {
                continue;
            }
            for (const auto& [alias, view] : mc.imports->modules_by_alias) {
                const auto target_it = workspace_mode_
                                           ? mod_index_by_name_.find(view.module_name)
                                           : mod_index_by_name_.end();
                if (target_it != mod_index_by_name_.end()) {
                    const size_t target_m_idx = target_it->second;
                    const auto& tmc = mods_[target_m_idx];

                    for (const auto& g : view.globals) {
                        insight::NodeId target_gid = 0;
                        if (auto git = tmc.local_globals_by_id.find(g.id);
                            git != tmc.local_globals_by_id.end()) {
                            target_gid = git->second;
                        } else if (auto nit = tmc.local_globals.find(g.name);
                                   nit != tmc.local_globals.end()) {
                            target_gid = nit->second;
                        }
                        if (target_gid != 0) {
                            if (!g.name.empty()) {
                                mc.scope0_globals[alias + "::" + g.name] = target_gid;
                            }
                            if (!g.id.empty() && g.id != g.name) {
                                mc.scope0_globals[alias + "::" + g.id] = target_gid;
                            }
                        }
                    }

                    for (const auto& ifn : view.functions) {
                        const std::string qid = alias + "::" + ifn.id;
                        if (auto fit = tmc.fn_ref_by_callee_id.find(ifn.id);
                            fit != tmc.fn_ref_by_callee_id.end()) {
                            const size_t t_fn_idx = fit->second.second;
                            mc.sym_nodes[qid] = tmc.fn_sym_nodes[t_fn_idx];
                            mc.fn_exits[qid] = tmc.fn_exit_by_index[t_fn_idx];
                            mc.fn_ref_by_callee_id[qid] = {target_m_idx, t_fn_idx};
                            mc.callee_taint_role[qid] = ifn.taint_role;
                            mc.callee_typestate_op[qid] = ifn.typestate_op;
                            mc.callee_name[qid] = view.module_name + "::" + ifn.name;
                        }
                    }
                } else {
                    // Single-module lowering with ImportedSymbolTable: emit imported stub nodes so
                    // standalone verify_with_imports resolves imported globals & taint/typestate roles.
                    for (const auto& g : view.globals) {
                        const std::string qlabel = view.module_name + "::" + g.name;
                        const insight::NodeId gid =
                            add_symbol_node(insight::SymbolKind::GlobalVar, qlabel);
                        ws_out_.graph.set_node_property(gid, "var_name", qlabel);
                        ws_out_.graph.set_node_property(gid, "has_init", "true");
                        ws_out_.graph.set_node_property(gid, "telos.is_imported", "true");
                        if (is_mutex_value_type(g.type)) {
                            ws_out_.graph.set_node_property(gid, "type", "pthread_mutex_t");
                            concrete_mutex_nodes_.insert(gid);
                        } else if (g.type.kind == TypeKind::Atomic) {
                            ws_out_.graph.set_node_property(gid, "type", "std::atomic");
                        } else {
                            ws_out_.graph.set_node_property(
                                gid, "type", std::string(type_to_string(g.type)));
                        }
                        var_node_types_[gid] = g.type;
                        if (!g.name.empty()) {
                            mc.scope0_globals[alias + "::" + g.name] = gid;
                        }
                        if (!g.id.empty() && g.id != g.name) {
                            mc.scope0_globals[alias + "::" + g.id] = gid;
                        }
                        var_ssa_version_[gid] = 0;
                        var_next_version_[gid] = 1;

                        const insight::NodeId g_data_id =
                            add_data_node(insight::DataKind::Variable, qlabel + "__data");
                        ws_out_.graph.set_node_property(g_data_id, "var_name", qlabel + "__data");
                        ws_out_.graph.set_node_property(g_data_id, "has_init", "true");
                        ws_out_.graph.set_node_property(g_data_id, "type", "std::atomic");
                        global_data_shadow_[gid] = g_data_id;
                    }
                    for (const auto& ifn : view.functions) {
                        const std::string qid = alias + "::" + ifn.id;
                        const std::string qname = view.module_name + "::" + ifn.name;
                        const insight::NodeId sym =
                            add_symbol_node(insight::SymbolKind::Function, qname);
                        ws_out_.graph.set_node_property(sym, "telos.symbol_id", qid);
                        ws_out_.graph.set_node_property(sym, "telos.is_imported", "true");
                        ws_out_.graph.set_node_property(sym, "simple_name", qname);
                        ws_out_.graph.set_node_property(
                            sym, "ret_type", std::string(type_to_string(ifn.ret_type)));
                        if (ifn.taint_role != TaintRole::None) {
                            ws_out_.graph.set_node_property(
                                sym, "telos.taint_role",
                                std::string(taint_role_to_string(ifn.taint_role)));
                        }
                        if (ifn.typestate_op != TypestateOp::None) {
                            ws_out_.graph.set_node_property(
                                sym, "telos.typestate_op",
                                std::string(typestate_op_to_string(ifn.typestate_op)));
                        }
                        mc.sym_nodes[qid] = sym;
                        mc.callee_taint_role[qid] = ifn.taint_role;
                        mc.callee_typestate_op[qid] = ifn.typestate_op;
                        mc.callee_name[qid] = qname;
                    }
                }
            }
        }
    }

    void add_bb_use(insight::NodeId bb, insight::NodeId var_id) {
        if (bb_uses_seen_[bb].insert(var_id).second) {
            ws_out_.graph.add_edge(bb, var_id, insight::EdgeKind::USES);
        }
    }

    insight::NodeId create_temp_var(insight::NodeId fn_sym, const std::string& stmt_path) {
        const std::string tname = "__tmp_" + std::to_string(temp_counter_++);
        const insight::NodeId tid = add_data_node(insight::DataKind::Variable, tname);
        ws_out_.graph.set_node_property(tid, "var_name", tname);
        ws_out_.graph.set_node_property(tid, "is_temp", "true");
        ws_out_.graph.set_node_property(tid, "has_init", "true");
        ws_out_.graph.add_edge(fn_sym, tid, insight::EdgeKind::CONTAINS);
        ws_out_.node_id_to_json_path[tid] = format_node_json_path(stmt_path);
        return tid;
    }

    void define_temp_var(insight::NodeId bb, insight::NodeId tmp_id) {
        insight::Edge def_edge(bb, tmp_id, insight::EdgeKind::DEFINES);
        def_edge.set_attribute("elem_idx", std::to_string(next_elem_idx(bb)));
        ws_out_.graph.add_edge(def_edge);
    }

    static void count_var_writes_in_stmts(const std::vector<Stmt>& stmts,
                                          std::unordered_map<std::string, size_t>& counts,
                                          uint32_t depth = 0) {
        if (depth > kMaxIrDepth) {
            return;
        }
        for (const auto& stmt : stmts) {
            std::visit(
                [&](const auto& node) {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Stmt::Let>) {
                        if (node.init.has_value()) {
                            counts[node.name]++;
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        counts[node.name]++;
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        count_var_writes_in_stmts(node.then_body, counts, depth + 1);
                        count_var_writes_in_stmts(node.else_body, counts, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::While>) {
                        count_var_writes_in_stmts(node.body, counts, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                        for (const auto& arm : node.arms) {
                            if (arm.bind_name.has_value()) {
                                counts[*arm.bind_name]++;
                            }
                            count_var_writes_in_stmts(arm.body, counts, depth + 1);
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::WithLock> ||
                                         std::is_same_v<T, Stmt::WithReadLock> ||
                                         std::is_same_v<T, Stmt::WithWriteLock>) {
                        counts[node.guard_name]++;
                        count_var_writes_in_stmts(node.body, counts, depth + 1);
                    }
                },
                stmt.node);
        }
    }

    bool is_points_to_reachable(insight::NodeId start, insight::NodeId goal) const {
        if (start == goal) {
            return true;
        }
        std::unordered_set<insight::NodeId> visited;
        std::vector<insight::NodeId> stack;
        stack.push_back(start);
        visited.insert(start);
        while (!stack.empty()) {
            const insight::NodeId cur = stack.back();
            stack.pop_back();
            const auto it = var_alias_roots_.find(cur);
            if (it == var_alias_roots_.end()) {
                continue;
            }
            for (insight::NodeId nxt : it->second) {
                if (nxt == goal) {
                    return true;
                }
                if (visited.insert(nxt).second) {
                    stack.push_back(nxt);
                }
            }
        }
        return false;
    }

    void record_alias_points_to(insight::NodeId dest_var, insight::NodeId src_var) {
        if (dest_var == 0 || src_var == 0 || dest_var == src_var) {
            return;
        }
        auto add_edge_unique = [&](insight::NodeId target) {
            if (target == 0 || target == dest_var) {
                return;
            }
            // Keep POINTS_TO strictly acyclic so ConcurrencyAnalyzer::is_candidate_shared_var
            // (which recursively walks POINTS_TO without a visited set) can never stack-overflow.
            if (is_points_to_reachable(target, dest_var)) {
                return;
            }
            if (var_alias_roots_[dest_var].insert(target).second) {
                ws_out_.graph.add_edge(dest_var, target, insight::EdgeKind::POINTS_TO);
            }
        };
        add_edge_unique(src_var);
        if (auto it = var_alias_roots_.find(src_var); it != var_alias_roots_.end()) {
            const auto roots_copy = it->second;
            for (insight::NodeId root : roots_copy) {
                add_edge_unique(root);
            }
        }
    }

    uint64_t next_elem_idx(insight::NodeId bb) {
        return bb_elem_idx_[bb]++;
    }

    bool is_global_var_node(insight::NodeId nid) const {
        const insight::Node* n = ws_out_.graph.get_node(nid);
        return n != nullptr &&
               n->category == insight::NodeCategory::Symbol &&
               n->subkind == static_cast<uint32_t>(insight::SymbolKind::GlobalVar);
    }

    static AffineIntExpr extract_affine_for_scopes(const Expr& expr, const ScopeStack& scopes) {
        return extract_affine_int_expr(
            expr, [&](const std::string& name) { return lookup_var(scopes, name); });
    }

    static std::optional<int64_t> extract_const_for_scopes(const Expr& expr,
                                                           const ScopeStack& scopes) {
        const AffineIntExpr aff = extract_affine_for_scopes(expr, scopes);
        if (aff.kind == AffineIntExpr::Kind::Const) {
            return aff.constant;
        }
        return std::nullopt;
    }

    insight::NodeId emit_store_expr(insight::NodeId bb,
                                    insight::NodeId target_var,
                                    const std::string& stmt_path,
                                    const std::string& field_name = {},
                                    const AffineIntExpr* lcp = nullptr,
                                    insight::NodeId value_node = 0) {
        if (bb == 0 || target_var == 0) {
            return 0;
        }
        const insight::NodeId sid = add_data_node(
            insight::DataKind::StoreExpr,
            "store_" + std::to_string(mem_op_counter_++));
        ws_out_.graph.set_node_property(sid, "elem_idx", std::to_string(next_elem_idx(bb)));
        ws_out_.graph.set_node_property(sid, "lcp_target_var", std::to_string(target_var));
        if (lcp != nullptr) {
            if (lcp->kind == AffineIntExpr::Kind::Const) {
                const std::string cstr = std::to_string(lcp->constant);
                ws_out_.graph.set_node_property(sid, "lcp_const", cstr);
                ws_out_.graph.set_node_property(sid, "constant_value", cstr);
                // SMTPathVerifier asserts `fn::var == lcp_const` without SSA renaming whenever
                // `lcp_kind == "const"`, which creates false UNSAT contradictions when a variable
                // is reassigned to different constants along a path (e.g. `let acc = 0; acc = 1;`).
                // LCPProblem handles both `lcp_kind == "const"` and `constant_value` identically,
                // so emit `lcp_kind = "const"` only for single-assignment variable names.
                bool single_write = true;
                if (const insight::Node* tv = ws_out_.graph.get_node(target_var)) {
                    const auto w_it = cur_fn_var_write_counts_.find(tv->name);
                    if (w_it != cur_fn_var_write_counts_.end() && w_it->second > 1) {
                        single_write = false;
                    }
                }
                if (single_write) {
                    ws_out_.graph.set_node_property(sid, "lcp_kind", "const");
                }
            } else if (lcp->kind == AffineIntExpr::Kind::Affine && lcp->src_var != 0) {
                ws_out_.graph.set_node_property(sid, "lcp_kind", "affine");
                ws_out_.graph.set_node_property(sid, "lcp_coeff", std::to_string(lcp->coeff));
                ws_out_.graph.set_node_property(sid, "lcp_const", std::to_string(lcp->constant));
                ws_out_.graph.set_node_property(
                    sid, "lcp_source_var", std::to_string(lcp->src_var));
            } else {
                ws_out_.graph.set_node_property(sid, "lcp_kind", "unknown");
            }
        } else {
            ws_out_.graph.set_node_property(sid, "lcp_kind", "unknown");
        }
        if (!field_name.empty()) {
            ws_out_.graph.set_node_property(sid, "target_field", field_name);
            ws_out_.graph.set_node_property(sid, "field_name", field_name);
        }
        if (value_node != 0) {
            ws_out_.graph.set_node_property(sid, "value_node", std::to_string(value_node));
            ws_out_.graph.set_node_property(sid, "src_ptr", std::to_string(value_node));
        }
        ws_out_.graph.add_edge(bb, sid, insight::EdgeKind::CONTAINS);
        ws_out_.node_id_to_json_path[sid] = format_node_json_path(stmt_path);

        insight::Edge se(sid, target_var, insight::EdgeKind::MEM_STORE);
        if (!field_name.empty()) {
            se.set_field(field_name);
            se.set_attribute("field_name", field_name);
        }
        ws_out_.graph.add_edge(se);
        return sid;
    }

    insight::NodeId emit_load_expr(insight::NodeId bb,
                                   insight::NodeId base_var,
                                   const std::string& stmt_path,
                                   const std::string& field_name = {}) {
        if (bb == 0 || base_var == 0) {
            return 0;
        }
        const insight::NodeId lid = add_data_node(
            insight::DataKind::LoadExpr,
            "load_" + std::to_string(mem_op_counter_++));
        ws_out_.graph.set_node_property(lid, "elem_idx", std::to_string(next_elem_idx(bb)));
        if (!field_name.empty()) {
            ws_out_.graph.set_node_property(lid, "source_field", field_name);
            ws_out_.graph.set_node_property(lid, "field_name", field_name);
        }
        ws_out_.graph.add_edge(bb, lid, insight::EdgeKind::CONTAINS);
        ws_out_.node_id_to_json_path[lid] = format_node_json_path(stmt_path);

        insight::Edge le(lid, base_var, insight::EdgeKind::MEM_LOAD);
        if (!field_name.empty()) {
            le.set_field(field_name);
            le.set_attribute("field_name", field_name);
        }
        ws_out_.graph.add_edge(le);
        return lid;
    }

    insight::NodeId emit_alloc_site(insight::NodeId bb,
                                    const std::string& alloc_kind,
                                    std::string label,
                                    const std::string& stmt_path) {
        const insight::NodeId aid =
            add_data_node(insight::DataKind::AllocationSite, std::move(label));
        ws_out_.graph.set_node_property(aid, "alloc_kind", alloc_kind);
        // Telos Box/Vec/Buf/Struct allocations are affine single-owner values (shared
        // cross-thread state must use Mutex/RwLock/Atomic); marking is_thread_local
        // prevents ConcurrencyAnalyzer's Eraser heuristic from flagging single-threaded
        // heap mutations as DataRaceHazard while keeping CSAlias/MemorySSA/SVFG/Provenance
        // fully active on AllocationSite nodes.
        ws_out_.graph.set_node_property(aid, "is_thread_local", "true");
        ws_out_.graph.add_edge(bb, aid, insight::EdgeKind::CONTAINS);
        ws_out_.node_id_to_json_path[aid] = format_node_json_path(stmt_path);
        return aid;
    }

    struct LoweredExpr {
        insight::NodeId tail_bb = 0;
        insight::NodeId value_node = 0;
        std::vector<insight::NodeId> deps;
        bool is_call = false;
        bool is_sanitizer_call = false;
        bool direct_lhs_assigned = false;
        bool is_internal_call = false;
        insight::NodeId alloc_node = 0;
    };

    LoweredExpr lower_expr_anf(const Expr& expr,
                               insight::NodeId pred_bb,
                               insight::NodeId fn_sym,
                               const std::string& stmt_path,
                               const ScopeStack& scopes,
                               uint32_t depth,
                               std::optional<insight::NodeId> direct_lhs_var = std::nullopt) {
        if (depth > kMaxIrDepth) {
            return LoweredExpr{pred_bb, 0, {}, false, false, false};
        }
        return std::visit(
            [&](const auto& node) -> LoweredExpr {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool> ||
                              std::is_same_v<T, Expr::LitI32> ||
                              std::is_same_v<T, Expr::LitI64> ||
                              std::is_same_v<T, Expr::LitU32> ||
                              std::is_same_v<T, Expr::LitU64> ||
                              std::is_same_v<T, Expr::LitF32> ||
                              std::is_same_v<T, Expr::LitF64> ||
                              std::is_same_v<T, Expr::LitStrZ>) {
                    return LoweredExpr{pred_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    if (const auto var_id = lookup_var(scopes, node.name); var_id.has_value()) {
                        add_bb_use(pred_bb, *var_id);
                        if (is_global_var_node(*var_id)) {
                            const auto vit = var_node_types_.find(*var_id);
                            const bool is_sync_prim =
                                vit != var_node_types_.end() &&
                                (is_mutex_value_type(vit->second) ||
                                 vit->second.kind == TypeKind::Atomic ||
                                 vit->second.kind == TypeKind::RwLock ||
                                 vit->second.kind == TypeKind::CondVar);
                            if (!is_sync_prim) {
                                emit_load_expr(pred_bb, *var_id, stmt_path);
                            }
                        }
                        return LoweredExpr{pred_bb, *var_id, {*var_id}, false, false, false};
                    }
                    return LoweredExpr{pred_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                     std::is_same_v<T, Expr::BorrowMut> ||
                                     std::is_same_v<T, Expr::BufAsSlice> ||
                                     std::is_same_v<T, Expr::BufAsMutSlice>) {
                    if (const auto var_id = lookup_var(scopes, node.var_name); var_id.has_value()) {
                        add_bb_use(pred_bb, *var_id);
                        return LoweredExpr{pred_bb, *var_id, {*var_id}, false, false, false};
                    }
                    return LoweredExpr{pred_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::Join>) {
                    if (const auto var_id = lookup_var(scopes, node.handle_var); var_id.has_value()) {
                        add_bb_use(pred_bb, *var_id);
                        return LoweredExpr{pred_bb, *var_id, {*var_id}, false, false, false};
                    }
                    return LoweredExpr{pred_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::Unary> ||
                                     std::is_same_v<T, Expr::Cast> ||
                                     std::is_same_v<T, Expr::BitCast>) {
                    if (!node.operand) {
                        return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    }
                    LoweredExpr sub =
                        lower_expr_anf(*node.operand, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (!node.base) {
                        return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    }
                    LoweredExpr sub =
                        lower_expr_anf(*node.base, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    if (sub.value_node != 0) {
                        emit_load_expr(sub.tail_bb, sub.value_node, stmt_path, node.field_name);
                        if (auto git = guard_to_global_node_.find(sub.value_node);
                            git != guard_to_global_node_.end()) {
                            emit_load_expr(sub.tail_bb, git->second, stmt_path, node.field_name);
                        }
                        if (auto vit = var_node_types_.find(sub.value_node);
                            vit != var_node_types_.end()) {
                            const TelosType* u = &vit->second;
                            uint32_t hops = 0;
                            while ((u->kind == TypeKind::Own || u->kind == TypeKind::Box ||
                                    u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef) &&
                                   u->elem != nullptr && hops < kMaxTypeDepth) {
                                u = u->elem.get();
                                ++hops;
                            }
                            if (u->kind == TypeKind::Struct) {
                                const auto& cur_structs = cur_mod().structs;
                                if (auto sit = cur_structs.find(u->name); sit != cur_structs.end()) {
                                    for (const auto& f : sit->second->fields) {
                                        if (f.name == node.field_name) {
                                            const TelosType* fu = &f.type;
                                            uint32_t f_hops = 0;
                                            while ((fu->kind == TypeKind::Own ||
                                                    fu->kind == TypeKind::Box) &&
                                                   fu->elem != nullptr && f_hops < kMaxTypeDepth) {
                                                fu = fu->elem.get();
                                                ++f_hops;
                                            }
                                            if (is_mutex_value_type(f.type) ||
                                                (fu->kind == TypeKind::Struct &&
                                                 struct_contains_mutex(cur_structs, fu->name))) {
                                                const insight::NodeId field_nid =
                                                    get_or_create_struct_field_node(
                                                        sub.value_node, node.field_name, f.type,
                                                        stmt_path);
                                                return LoweredExpr{sub.tail_bb, field_nid,
                                                                   std::move(sub.deps), false, false,
                                                                   false};
                                            }
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (!node.slice) {
                        return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    }
                    LoweredExpr sub =
                        lower_expr_anf(*node.slice, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (!node.operand) {
                        return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    }
                    LoweredExpr sub =
                        lower_expr_anf(*node.operand, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    if (sub.value_node != 0) {
                        emit_load_expr(sub.tail_bb, sub.value_node, stmt_path);
                        if (auto git = guard_to_global_node_.find(sub.value_node);
                            git != guard_to_global_node_.end()) {
                            emit_load_expr(sub.tail_bb, git->second, stmt_path);
                        }
                    }
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    if (!node.payload) {
                        return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    }
                    LoweredExpr sub =
                        lower_expr_anf(*node.payload, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false, false, sub.alloc_node};
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr>) {
                    if (!node.value) {
                        return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    }
                    LoweredExpr sub =
                        lower_expr_anf(*node.value, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false, false, sub.alloc_node};
                } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                    LoweredExpr sub{pred_bb, 0, {}, false, false, false};
                    if (node.value) {
                        sub = lower_expr_anf(*node.value, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    }
                    const insight::NodeId alloc_node = emit_alloc_site(
                        sub.tail_bb,
                        "box",
                        "alloc_box_" + std::to_string(alloc_counter_++),
                        stmt_path);
                    if (direct_lhs_var.has_value() && *direct_lhs_var != 0) {
                        record_alias_points_to(*direct_lhs_var, alloc_node);
                        return LoweredExpr{
                            sub.tail_bb, alloc_node, std::move(sub.deps), false, false, false, false, alloc_node};
                    }
                    const insight::NodeId tmp_id = create_temp_var(fn_sym, stmt_path);
                    define_temp_var(sub.tail_bb, tmp_id);
                    for (insight::NodeId d : sub.deps) {
                        if (d != 0 && d != tmp_id) {
                            ws_out_.graph.add_edge(d, tmp_id, insight::EdgeKind::DFG);
                        }
                    }
                    record_alias_points_to(tmp_id, alloc_node);
                    return LoweredExpr{
                        sub.tail_bb, tmp_id, {tmp_id}, false, false, false, false, alloc_node};
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    LoweredExpr sub{pred_bb, 0, {}, false, false, false};
                    if (node.len) {
                        sub = lower_expr_anf(*node.len, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    }
                    const insight::NodeId alloc_node = emit_alloc_site(
                        sub.tail_bb,
                        "buf",
                        "alloc_buf_" + std::to_string(alloc_counter_++),
                        stmt_path);
                    if (direct_lhs_var.has_value() && *direct_lhs_var != 0) {
                        record_alias_points_to(*direct_lhs_var, alloc_node);
                        return LoweredExpr{
                            sub.tail_bb, alloc_node, std::move(sub.deps), false, false, false, false, alloc_node};
                    }
                    const insight::NodeId tmp_id = create_temp_var(fn_sym, stmt_path);
                    define_temp_var(sub.tail_bb, tmp_id);
                    for (insight::NodeId d : sub.deps) {
                        if (d != 0 && d != tmp_id) {
                            ws_out_.graph.add_edge(d, tmp_id, insight::EdgeKind::DFG);
                        }
                    }
                    record_alias_points_to(tmp_id, alloc_node);
                    return LoweredExpr{
                        sub.tail_bb, tmp_id, {tmp_id}, false, false, false, false, alloc_node};
                } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                    return LoweredExpr{pred_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                    if (!node.cap) {
                        return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    }
                    LoweredExpr sub =
                        lower_expr_anf(*node.cap, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                    if (!node.len) {
                        return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    }
                    LoweredExpr sub =
                        lower_expr_anf(*node.len, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                     std::is_same_v<T, Expr::ArenaCap>) {
                    if (!node.arena) {
                        return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    }
                    LoweredExpr sub =
                        lower_expr_anf(*node.arena, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (!node.buf) {
                        return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    }
                    LoweredExpr sub =
                        lower_expr_anf(*node.buf, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                     std::is_same_v<T, Expr::AtomicNew> ||
                                     std::is_same_v<T, Expr::RwLockNew>) {
                    if (!node.init) {
                        return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    }
                    LoweredExpr sub =
                        lower_expr_anf(*node.init, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                    if (!node.value) return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    LoweredExpr sub =
                        lower_expr_anf(*node.value, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::ArcClone> ||
                                     std::is_same_v<T, Expr::ArcDeref> ||
                                     std::is_same_v<T, Expr::ArcStrongCount>) {
                    if (!node.arc) return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    LoweredExpr sub =
                        lower_expr_anf(*node.arc, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                    if (!node.operand) return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    LoweredExpr sub =
                        lower_expr_anf(*node.operand, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                    insight::NodeId cur_bb = pred_bb;
                    std::vector<insight::NodeId> deps;
                    if (node.callee) {
                        LoweredExpr c = lower_expr_anf(*node.callee, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = c.tail_bb;
                        if (c.value_node != 0) deps.push_back(c.value_node);
                    }
                    for (const auto& a : node.args) {
                        LoweredExpr ar = lower_expr_anf(a, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = ar.tail_bb;
                        if (ar.value_node != 0) deps.push_back(ar.value_node);
                    }
                    return LoweredExpr{cur_bb, 0, std::move(deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                    insight::NodeId cur_bb = pred_bb;
                    if (node.condvar) cur_bb = lower_expr_anf(*node.condvar, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    if (node.mutex) cur_bb = lower_expr_anf(*node.mutex, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    if (node.timeout_ns) cur_bb = lower_expr_anf(*node.timeout_ns, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                    if (auto it = cur_mod().sym_nodes.find(node.callee_id);
                        it != cur_mod().sym_nodes.end()) {
                        ws_out_.graph.add_edge(pred_bb, it->second, insight::EdgeKind::USES);
                    }
                    return LoweredExpr{pred_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                    const insight::NodeId alloc_node = emit_alloc_site(
                        pred_bb,
                        "vec",
                        "alloc_vec_" + std::to_string(alloc_counter_++),
                        stmt_path);
                    if (direct_lhs_var.has_value() && *direct_lhs_var != 0) {
                        record_alias_points_to(*direct_lhs_var, alloc_node);
                        return LoweredExpr{
                            pred_bb, 0, {}, false, false, false, false, alloc_node};
                    }
                    const insight::NodeId tmp_id = create_temp_var(fn_sym, stmt_path);
                    define_temp_var(pred_bb, tmp_id);
                    record_alias_points_to(tmp_id, alloc_node);
                    return LoweredExpr{
                        pred_bb, tmp_id, {tmp_id}, false, false, false, false, alloc_node};
                } else if constexpr (std::is_same_v<T, Expr::FnPtrNull> ||
                                     std::is_same_v<T, Expr::CondVarNew> ||
                                     std::is_same_v<T, Expr::ClockMonotonicNs> ||
                                     std::is_same_v<T, Expr::ClockRealtimeNs> ||
                                     std::is_same_v<T, Expr::HandleNull> ||
                                     std::is_same_v<T, Expr::OsErrnoGet> ||
                                     std::is_same_v<T, Expr::CpuCount>) {
                    return LoweredExpr{pred_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::VecLen> || std::is_same_v<T, Expr::VecCap> ||
                                     std::is_same_v<T, Expr::VecPop> || std::is_same_v<T, Expr::VecAsSlice> ||
                                     std::is_same_v<T, Expr::VecAsMutSlice>) {
                    if (!node.vec) return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    LoweredExpr sub = lower_expr_anf(*node.vec, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                    insight::NodeId cur_bb = pred_bb;
                    insight::NodeId vec_node = 0;
                    insight::NodeId val_node = 0;
                    if (node.vec) {
                        LoweredExpr v = lower_expr_anf(*node.vec, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = v.tail_bb;
                        vec_node = v.value_node;
                    }
                    if (node.value) {
                        LoweredExpr val = lower_expr_anf(*node.value, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = val.tail_bb;
                        val_node = val.value_node;
                    }
                    if (vec_node != 0) {
                        emit_store_expr(cur_bb, vec_node, stmt_path, "", nullptr, val_node);
                    }
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::VecGet> || std::is_same_v<T, Expr::VecBorrow> ||
                                     std::is_same_v<T, Expr::VecBorrowMut> || std::is_same_v<T, Expr::VecRemove>) {
                    insight::NodeId cur_bb = pred_bb;
                    insight::NodeId vec_node = 0;
                    if (node.vec) {
                        LoweredExpr v = lower_expr_anf(*node.vec, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = v.tail_bb;
                        vec_node = v.value_node;
                    }
                    if (node.index) cur_bb = lower_expr_anf(*node.index, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    if constexpr (std::is_same_v<T, Expr::VecGet>) {
                        if (vec_node != 0) {
                            emit_load_expr(cur_bb, vec_node, stmt_path);
                        }
                    }
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                    insight::NodeId cur_bb = pred_bb;
                    if (node.value) cur_bb = lower_expr_anf(*node.value, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    if (node.drop_fn) cur_bb = lower_expr_anf(*node.drop_fn, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                    if (!node.arc) return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    LoweredExpr sub = lower_expr_anf(*node.arc, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> || std::is_same_v<T, Expr::ArcBorrowRaw> ||
                                     std::is_same_v<T, Expr::ArcCloneRaw>) {
                    if (!node.raw) return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    LoweredExpr sub = lower_expr_anf(*node.raw, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                    insight::NodeId cur_bb = pred_bb;
                    insight::NodeId tgt_node = 0;
                    insight::NodeId delta_node = 0;
                    if (node.target) {
                        LoweredExpr t = lower_expr_anf(*node.target, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = t.tail_bb;
                        tgt_node = t.value_node;
                    }
                    if (node.delta) {
                        LoweredExpr d = lower_expr_anf(*node.delta, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = d.tail_bb;
                        delta_node = d.value_node;
                    }
                    if (tgt_node != 0) {
                        emit_load_expr(cur_bb, tgt_node, stmt_path);
                        emit_store_expr(cur_bb, tgt_node, stmt_path, "", nullptr, delta_node);
                    }
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                    insight::NodeId cur_bb = pred_bb;
                    insight::NodeId tgt_node = 0;
                    insight::NodeId val_node = 0;
                    if (node.target) {
                        LoweredExpr t = lower_expr_anf(*node.target, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = t.tail_bb;
                        tgt_node = t.value_node;
                    }
                    if (node.value) {
                        LoweredExpr v = lower_expr_anf(*node.value, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = v.tail_bb;
                        val_node = v.value_node;
                    }
                    if (tgt_node != 0) {
                        emit_load_expr(cur_bb, tgt_node, stmt_path);
                        emit_store_expr(cur_bb, tgt_node, stmt_path, "", nullptr, val_node);
                    }
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                    if (!node.operand) return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    LoweredExpr sub = lower_expr_anf(*node.operand, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> || std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                    insight::NodeId cur_bb = pred_bb;
                    if (node.ptr) cur_bb = lower_expr_anf(*node.ptr, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    if (node.len) cur_bb = lower_expr_anf(*node.len, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                    if (!node.slice) return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    LoweredExpr sub = lower_expr_anf(*node.slice, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                    insight::NodeId cur_bb = pred_bb;
                    if (node.align) cur_bb = lower_expr_anf(*node.align, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    if (node.size) cur_bb = lower_expr_anf(*node.size, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                    if (!node.operand) return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    LoweredExpr sub = lower_expr_anf(*node.operand, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::SliceCmp> || std::is_same_v<T, Expr::SliceEq>) {
                    insight::NodeId cur_bb = pred_bb;
                    if (node.a) cur_bb = lower_expr_anf(*node.a, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    if (node.b) cur_bb = lower_expr_anf(*node.b, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                    insight::NodeId cur_bb = pred_bb;
                    if (node.slice) cur_bb = lower_expr_anf(*node.slice, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    if (node.needle) cur_bb = lower_expr_anf(*node.needle, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                    insight::NodeId cur_bb = pred_bb;
                    if (node.vec) cur_bb = lower_expr_anf(*node.vec, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    if (node.additional) cur_bb = lower_expr_anf(*node.additional, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                    insight::NodeId cur_bb = pred_bb;
                    if (node.vec) cur_bb = lower_expr_anf(*node.vec, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    if (node.src) cur_bb = lower_expr_anf(*node.src, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe> || std::is_same_v<T, Expr::SliceLoadU16>) {
                    insight::NodeId cur_bb = pred_bb;
                    insight::NodeId slice_node = 0;
                    if (node.slice) {
                        LoweredExpr sl = lower_expr_anf(*node.slice, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = sl.tail_bb;
                        slice_node = sl.value_node;
                    }
                    if (node.offset) cur_bb = lower_expr_anf(*node.offset, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    if (slice_node != 0) {
                        emit_load_expr(cur_bb, slice_node, stmt_path);
                    }
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::VarAddrMut>) {
                    if (const auto var_id = lookup_var(scopes, node.var_name); var_id.has_value()) {
                        add_bb_use(pred_bb, *var_id);
                        if (direct_lhs_var.has_value() && *direct_lhs_var != 0) {
                            record_alias_points_to(*direct_lhs_var, *var_id);
                            return LoweredExpr{
                                pred_bb, *var_id, {*var_id}, false, false, false, false, *var_id};
                        }
                        const insight::NodeId tmp_id = create_temp_var(fn_sym, stmt_path);
                        define_temp_var(pred_bb, tmp_id);
                        record_alias_points_to(tmp_id, *var_id);
                        return LoweredExpr{
                            pred_bb, tmp_id, {tmp_id}, false, false, false, false, *var_id};
                    }
                    return LoweredExpr{pred_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                    return LoweredExpr{pred_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                    insight::NodeId cur_bb = pred_bb;
                    insight::NodeId ptr_node = 0;
                    insight::NodeId alloc_node = 0;
                    if (node.ptr) {
                        LoweredExpr p = lower_expr_anf(*node.ptr, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = p.tail_bb;
                        ptr_node = p.value_node;
                        alloc_node = p.alloc_node;
                    }
                    if (node.byte_offset) cur_bb = lower_expr_anf(*node.byte_offset, cur_bb, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    if (direct_lhs_var.has_value() && *direct_lhs_var != 0 && ptr_node != 0) {
                        record_alias_points_to(*direct_lhs_var, ptr_node);
                    }
                    return LoweredExpr{cur_bb, ptr_node, ptr_node != 0 ? std::vector<insight::NodeId>{ptr_node} : std::vector<insight::NodeId>{}, false, false, false, false, alloc_node};
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr> || std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                    insight::NodeId cur_bb = pred_bb;
                    insight::NodeId ptr_node = 0;
                    if (node.ptr) {
                        LoweredExpr p = lower_expr_anf(*node.ptr, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = p.tail_bb;
                        ptr_node = p.value_node;
                    }
                    if (ptr_node != 0) {
                        emit_load_expr(cur_bb, ptr_node, stmt_path);
                    }
                    return LoweredExpr{cur_bb, 0, {}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    if (!node.target) {
                        return LoweredExpr{pred_bb, 0, {}, false, false, false};
                    }
                    LoweredExpr sub =
                        lower_expr_anf(*node.target, pred_bb, fn_sym, stmt_path, scopes, depth + 1);
                    if (sub.value_node != 0) {
                        emit_load_expr(sub.tail_bb, sub.value_node, stmt_path);
                        if (auto sit = global_data_shadow_.find(sub.value_node);
                            sit != global_data_shadow_.end()) {
                            return LoweredExpr{
                                sub.tail_bb, sit->second, {sit->second}, false, false, false};
                        }
                    }
                    return LoweredExpr{sub.tail_bb, sub.value_node, std::move(sub.deps), false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    insight::NodeId cur_bb = pred_bb;
                    std::vector<insight::NodeId> deps;
                    insight::NodeId target_node = 0;
                    insight::NodeId shadow_target = 0;
                    insight::NodeId delta_node = 0;
                    if (node.target) {
                        LoweredExpr t =
                            lower_expr_anf(*node.target, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = t.tail_bb;
                        if (t.value_node != 0) {
                            target_node = t.value_node;
                            if (auto sit = global_data_shadow_.find(t.value_node);
                                sit != global_data_shadow_.end()) {
                                shadow_target = sit->second;
                                deps.push_back(shadow_target);
                            } else {
                                deps.push_back(t.value_node);
                            }
                        }
                    }
                    if (node.delta) {
                        LoweredExpr d =
                            lower_expr_anf(*node.delta, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = d.tail_bb;
                        if (d.value_node != 0) {
                            delta_node = d.value_node;
                            deps.push_back(d.value_node);
                            if (shadow_target != 0 && !d.is_sanitizer_call) {
                                ws_out_.graph.add_edge(
                                    d.value_node, shadow_target, insight::EdgeKind::DFG);
                            }
                        }
                    }
                    if (target_node != 0) {
                        emit_load_expr(cur_bb, target_node, stmt_path);
                        emit_store_expr(cur_bb, target_node, stmt_path, "", nullptr, delta_node);
                    }
                    std::sort(deps.begin(), deps.end());
                    deps.erase(std::unique(deps.begin(), deps.end()), deps.end());
                    if (deps.empty()) return LoweredExpr{cur_bb, 0, {}, false, false, false};
                    if (deps.size() == 1) return LoweredExpr{cur_bb, deps[0], deps, false, false, false};
                    const insight::NodeId tmp_id = create_temp_var(fn_sym, stmt_path);
                    define_temp_var(cur_bb, tmp_id);
                    for (insight::NodeId dep : deps) {
                        ws_out_.graph.add_edge(dep, tmp_id, insight::EdgeKind::DFG);
                    }
                    return LoweredExpr{cur_bb, tmp_id, {tmp_id}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    insight::NodeId cur_bb = pred_bb;
                    std::vector<insight::NodeId> deps;
                    insight::NodeId target_node = 0;
                    insight::NodeId shadow_target = 0;
                    insight::NodeId desired_node = 0;
                    if (node.target) {
                        LoweredExpr t =
                            lower_expr_anf(*node.target, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = t.tail_bb;
                        if (t.value_node != 0) {
                            target_node = t.value_node;
                            if (auto sit = global_data_shadow_.find(t.value_node);
                                sit != global_data_shadow_.end()) {
                                shadow_target = sit->second;
                                deps.push_back(shadow_target);
                            } else {
                                deps.push_back(t.value_node);
                            }
                        }
                    }
                    if (node.expected) {
                        LoweredExpr e =
                            lower_expr_anf(*node.expected, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = e.tail_bb;
                        if (e.value_node != 0) deps.push_back(e.value_node);
                    }
                    if (node.desired) {
                        LoweredExpr d =
                            lower_expr_anf(*node.desired, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = d.tail_bb;
                        if (d.value_node != 0) {
                            desired_node = d.value_node;
                            deps.push_back(d.value_node);
                            if (!d.is_sanitizer_call) {
                                if (target_node != 0 && d.value_node != target_node) {
                                    ws_out_.graph.add_edge(
                                        d.value_node, target_node, insight::EdgeKind::DFG);
                                }
                                if (shadow_target != 0 && d.value_node != shadow_target) {
                                    ws_out_.graph.add_edge(
                                        d.value_node, shadow_target, insight::EdgeKind::DFG);
                                }
                            }
                        } else if (!d.is_sanitizer_call) {
                            for (insight::NodeId u : d.deps) {
                                if (u != 0) {
                                    if (target_node != 0 && u != target_node) {
                                        ws_out_.graph.add_edge(
                                            u, target_node, insight::EdgeKind::DFG);
                                    }
                                    if (shadow_target != 0 && u != shadow_target) {
                                        ws_out_.graph.add_edge(
                                            u, shadow_target, insight::EdgeKind::DFG);
                                    }
                                }
                            }
                        }
                    }
                    if (target_node != 0) {
                        emit_load_expr(cur_bb, target_node, stmt_path);
                        emit_store_expr(cur_bb, target_node, stmt_path, "", nullptr, desired_node);
                    }
                    std::sort(deps.begin(), deps.end());
                    deps.erase(std::unique(deps.begin(), deps.end()), deps.end());
                    if (deps.empty()) return LoweredExpr{cur_bb, 0, {}, false, false, false};
                    if (deps.size() == 1) return LoweredExpr{cur_bb, deps[0], deps, false, false, false};
                    const insight::NodeId tmp_id = create_temp_var(fn_sym, stmt_path);
                    define_temp_var(cur_bb, tmp_id);
                    for (insight::NodeId dep : deps) {
                        ws_out_.graph.add_edge(dep, tmp_id, insight::EdgeKind::DFG);
                    }
                    return LoweredExpr{cur_bb, tmp_id, {tmp_id}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    insight::NodeId cur_bb = pred_bb;
                    std::vector<insight::NodeId> deps;
                    if (node.lhs) {
                        LoweredExpr lhs =
                            lower_expr_anf(*node.lhs, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = lhs.tail_bb;
                        if (lhs.value_node != 0) {
                            deps.push_back(lhs.value_node);
                        } else {
                            deps.insert(deps.end(), lhs.deps.begin(), lhs.deps.end());
                        }
                    }
                    if (node.rhs) {
                        LoweredExpr rhs =
                            lower_expr_anf(*node.rhs, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = rhs.tail_bb;
                        if (rhs.value_node != 0) {
                            deps.push_back(rhs.value_node);
                        } else {
                            deps.insert(deps.end(), rhs.deps.begin(), rhs.deps.end());
                        }
                    }
                    std::sort(deps.begin(), deps.end());
                    deps.erase(std::unique(deps.begin(), deps.end()), deps.end());
                    if (deps.empty()) {
                        return LoweredExpr{cur_bb, 0, {}, false, false, false};
                    }
                    if (deps.size() == 1) {
                        return LoweredExpr{cur_bb, deps[0], deps, false, false, false};
                    }
                    const insight::NodeId tmp_id = create_temp_var(fn_sym, stmt_path);
                    define_temp_var(cur_bb, tmp_id);
                    for (insight::NodeId d : deps) {
                        ws_out_.graph.add_edge(d, tmp_id, insight::EdgeKind::DFG);
                    }
                    return LoweredExpr{cur_bb, tmp_id, {tmp_id}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    insight::NodeId cur_bb = pred_bb;
                    std::vector<insight::NodeId> deps;
                    insight::NodeId slice_node = 0;
                    if (node.slice) {
                        LoweredExpr sl =
                            lower_expr_anf(*node.slice, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = sl.tail_bb;
                        if (sl.value_node != 0) {
                            slice_node = sl.value_node;
                            deps.push_back(sl.value_node);
                        }
                    }
                    if (node.index) {
                        LoweredExpr ix =
                            lower_expr_anf(*node.index, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = ix.tail_bb;
                        if (ix.value_node != 0) {
                            deps.push_back(ix.value_node);
                        }
                    }
                    if (slice_node != 0) {
                        emit_load_expr(cur_bb, slice_node, stmt_path);
                    }
                    std::sort(deps.begin(), deps.end());
                    deps.erase(std::unique(deps.begin(), deps.end()), deps.end());
                    if (deps.empty()) {
                        return LoweredExpr{cur_bb, 0, {}, false, false, false};
                    }
                    if (deps.size() == 1) {
                        return LoweredExpr{cur_bb, deps[0], deps, false, false, false};
                    }
                    const insight::NodeId tmp_id = create_temp_var(fn_sym, stmt_path);
                    define_temp_var(cur_bb, tmp_id);
                    for (insight::NodeId d : deps) {
                        ws_out_.graph.add_edge(d, tmp_id, insight::EdgeKind::DFG);
                    }
                    return LoweredExpr{cur_bb, tmp_id, {tmp_id}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                    insight::NodeId cur_bb = pred_bb;
                    std::vector<insight::NodeId> deps;
                    insight::NodeId slice_node = 0;
                    if (node.slice) {
                        LoweredExpr sl =
                            lower_expr_anf(*node.slice, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = sl.tail_bb;
                        if (sl.value_node != 0) {
                            slice_node = sl.value_node;
                            deps.push_back(sl.value_node);
                        }
                    }
                    if (node.offset) {
                        LoweredExpr ox =
                            lower_expr_anf(*node.offset, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = ox.tail_bb;
                        if (ox.value_node != 0) {
                            deps.push_back(ox.value_node);
                        }
                    }
                    if (slice_node != 0) {
                        emit_load_expr(cur_bb, slice_node, stmt_path);
                    }
                    std::sort(deps.begin(), deps.end());
                    deps.erase(std::unique(deps.begin(), deps.end()), deps.end());
                    if (deps.empty()) {
                        return LoweredExpr{cur_bb, 0, {}, false, false, false};
                    }
                    if (deps.size() == 1) {
                        return LoweredExpr{cur_bb, deps[0], deps, false, false, false};
                    }
                    const insight::NodeId tmp_id = create_temp_var(fn_sym, stmt_path);
                    define_temp_var(cur_bb, tmp_id);
                    for (insight::NodeId d : deps) {
                        ws_out_.graph.add_edge(d, tmp_id, insight::EdgeKind::DFG);
                    }
                    return LoweredExpr{cur_bb, tmp_id, {tmp_id}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    insight::NodeId cur_bb = pred_bb;
                    std::vector<insight::NodeId> deps;
                    if (node.slice) {
                        LoweredExpr sl =
                            lower_expr_anf(*node.slice, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = sl.tail_bb;
                        if (sl.value_node != 0) {
                            deps.push_back(sl.value_node);
                        } else {
                            deps.insert(deps.end(), sl.deps.begin(), sl.deps.end());
                        }
                    }
                    if (node.start) {
                        LoweredExpr st =
                            lower_expr_anf(*node.start, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = st.tail_bb;
                        if (st.value_node != 0) {
                            deps.push_back(st.value_node);
                        } else {
                            deps.insert(deps.end(), st.deps.begin(), st.deps.end());
                        }
                    }
                    if (node.len) {
                        LoweredExpr ln =
                            lower_expr_anf(*node.len, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = ln.tail_bb;
                        if (ln.value_node != 0) {
                            deps.push_back(ln.value_node);
                        } else {
                            deps.insert(deps.end(), ln.deps.begin(), ln.deps.end());
                        }
                    }
                    std::sort(deps.begin(), deps.end());
                    deps.erase(std::unique(deps.begin(), deps.end()), deps.end());
                    if (deps.empty()) {
                        return LoweredExpr{cur_bb, 0, {}, false, false, false};
                    }
                    if (deps.size() == 1) {
                        return LoweredExpr{cur_bb, deps[0], deps, false, false, false};
                    }
                    const insight::NodeId tmp_id = create_temp_var(fn_sym, stmt_path);
                    define_temp_var(cur_bb, tmp_id);
                    for (insight::NodeId d : deps) {
                        ws_out_.graph.add_edge(d, tmp_id, insight::EdgeKind::DFG);
                    }
                    return LoweredExpr{cur_bb, tmp_id, {tmp_id}, false, false, false};
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    insight::NodeId cur_bb = pred_bb;
                    std::vector<insight::NodeId> deps;
                    for (const auto& fv : node.field_values) {
                        LoweredExpr f =
                            lower_expr_anf(fv, cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = f.tail_bb;
                        if (f.value_node != 0) {
                            deps.push_back(f.value_node);
                        } else {
                            deps.insert(deps.end(), f.deps.begin(), f.deps.end());
                        }
                    }
                    const insight::NodeId alloc_node = emit_alloc_site(
                        cur_bb,
                        "struct",
                        "alloc_struct_" + node.type_name + "_" + std::to_string(alloc_counter_++),
                        stmt_path);
                    ws_out_.graph.set_node_property(alloc_node, "struct_type", node.type_name);
                    std::sort(deps.begin(), deps.end());
                    deps.erase(std::unique(deps.begin(), deps.end()), deps.end());
                    if (direct_lhs_var.has_value() && *direct_lhs_var != 0) {
                        record_alias_points_to(*direct_lhs_var, alloc_node);
                        return LoweredExpr{
                            cur_bb, alloc_node, std::move(deps), false, false, false, false, alloc_node};
                    }
                    const insight::NodeId tmp_id = create_temp_var(fn_sym, stmt_path);
                    define_temp_var(cur_bb, tmp_id);
                    for (insight::NodeId d : deps) {
                        if (d != 0 && d != tmp_id) {
                            ws_out_.graph.add_edge(d, tmp_id, insight::EdgeKind::DFG);
                        }
                    }
                    record_alias_points_to(tmp_id, alloc_node);
                    return LoweredExpr{cur_bb, tmp_id, {tmp_id}, false, false, false, false, alloc_node};
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    // 1. Evaluate all arguments sequentially on arg_eval_bb BEFORE call_bb
                    //    (keeps IFDS uninit USES separate from sanitizer call_bb kill semantics!)
                    insight::NodeId cur_bb = pred_bb;
                    if (!node.args.empty()) {
                        const insight::NodeId arg_eval_bb = add_bb(
                            fn_sym,
                            "call_args_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(cur_bb, arg_eval_bb, insight::EdgeKind::FLOWS_TO);
                        cur_bb = arg_eval_bb;
                    }

                    std::vector<insight::NodeId> arg_nodes(node.args.size(), 0);
                    std::vector<bool> arg_is_borrow_mut(node.args.size(), false);
                    std::vector<insight::NodeId> mut_borrowed_var_ids;

                    for (size_t k = 0; k < node.args.size(); ++k) {
                        const bool is_subslice_arg =
                            std::holds_alternative<Expr::SubSlice>(node.args[k].node);
                        bool is_mut_arg =
                            std::holds_alternative<Expr::BorrowMut>(node.args[k].node) ||
                            std::holds_alternative<Expr::BufAsMutSlice>(node.args[k].node);
                        LoweredExpr arg_res = lower_expr_anf(
                            node.args[k], cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = arg_res.tail_bb;
                        arg_nodes[k] = arg_res.value_node;
                        if (!is_mut_arg && arg_res.value_node != 0 &&
                            std::holds_alternative<Expr::Var>(node.args[k].node)) {
                            if (auto vit = var_node_types_.find(arg_res.value_node);
                                vit != var_node_types_.end() &&
                                (vit->second.kind == TypeKind::MutRef ||
                                 vit->second.kind == TypeKind::MutSlice)) {
                                is_mut_arg = true;
                            }
                        }
                        // Keep arg_is_borrow_mut[k] = false for SubSlice arguments so a sanitizer
                        // operating on a partial range does not mark the whole buffer clean, while
                        // still bumping the root variable's SSA version on mutable subslices!
                        arg_is_borrow_mut[k] = is_mut_arg;
                        if (is_mut_arg && arg_res.value_node != 0) {
                            mut_borrowed_var_ids.push_back(arg_res.value_node);
                        } else if (is_subslice_arg) {
                            const Expr* cur = &node.args[k];
                            uint32_t hops = 0;
                            while (cur != nullptr && hops < kMaxIrDepth) {
                                if (const auto* ss = std::get_if<Expr::SubSlice>(&cur->node)) {
                                    cur = ss->slice.get();
                                    ++hops;
                                } else {
                                    break;
                                }
                            }
                            if (cur != nullptr) {
                                if (const auto* bms = std::get_if<Expr::BufAsMutSlice>(&cur->node)) {
                                    if (const auto vid = lookup_var(scopes, bms->var_name);
                                        vid.has_value()) {
                                        mut_borrowed_var_ids.push_back(*vid);
                                    }
                                } else if (const auto* v = std::get_if<Expr::Var>(&cur->node)) {
                                    if (const auto vid = lookup_var(scopes, v->name);
                                        vid.has_value()) {
                                        if (auto vit = var_node_types_.find(*vid);
                                            vit != var_node_types_.end() &&
                                            vit->second.kind == TypeKind::MutSlice) {
                                            mut_borrowed_var_ids.push_back(*vid);
                                        }
                                    }
                                }
                            }
                        }
                    }

                    // 2. Create a dedicated sequential call_bb for THIS call
                    const insight::NodeId call_bb = add_bb(
                        fn_sym,
                        "call_" + std::to_string(block_counter_++),
                        stmt_path);
                    ws_out_.graph.add_edge(cur_bb, call_bb, insight::EdgeKind::FLOWS_TO);

                    const auto& mc = cur_mod();
                    const TaintRole taint_role =
                        mc.callee_taint_role.contains(node.callee_id)
                            ? mc.callee_taint_role.at(node.callee_id)
                            : TaintRole::None;
                    const TypestateOp typestate_op =
                        mc.callee_typestate_op.contains(node.callee_id)
                            ? mc.callee_typestate_op.at(node.callee_id)
                            : TypestateOp::None;
                    const std::string cname =
                        mc.callee_name.contains(node.callee_id)
                            ? mc.callee_name.at(node.callee_id)
                            : node.callee_id;
                    const bool is_sanitizer = (taint_role == TaintRole::Sanitizer);
                    const bool is_source = (taint_role == TaintRole::Source);
                    const bool is_internal_fn = mc.fn_exits.contains(node.callee_id);

                    const insight::NodeId cs_node = add_data_node(
                        insight::DataKind::CallSite,
                        "callsite_" + std::to_string(callsite_counter_++));
                    ws_out_.graph.set_node_property(cs_node, "callee_id", node.callee_id);
                    ws_out_.graph.add_edge(call_bb, cs_node, insight::EdgeKind::CONTAINS);
                    ws_out_.node_id_to_json_path[cs_node] = format_node_json_path(stmt_path);

                    const bool using_direct_lhs = direct_lhs_var.has_value() && *direct_lhs_var != 0;
                    const insight::NodeId lhs_var_id =
                        using_direct_lhs ? *direct_lhs_var : create_temp_var(fn_sym, stmt_path);

                    ws_out_.graph.set_node_property(call_bb, "is_call_site", "true");
                    ws_out_.graph.set_node_property(call_bb, "lhs_var", std::to_string(lhs_var_id));
                    ws_out_.graph.set_node_property(cs_node, "lhs_var", std::to_string(lhs_var_id));
                    if (!cname.empty()) {
                        ws_out_.graph.set_node_property(call_bb, "callee_name", cname);
                        ws_out_.graph.set_node_property(cs_node, "callee_name", cname);
                    }
                    std::vector<std::optional<int64_t>> call_arg_consts(node.args.size(), std::nullopt);
                    for (size_t k = 0; k < node.args.size(); ++k) {
                        if (const auto cval = extract_const_for_scopes(node.args[k], scopes);
                            cval.has_value()) {
                            call_arg_consts[k] = *cval;
                            const std::string pkey = "param_const_" + std::to_string(k);
                            ws_out_.graph.set_node_property(cs_node, pkey, std::to_string(*cval));
                        }
                    }
                    if (is_source) {
                        ws_out_.graph.set_node_property(call_bb, "is_source", "true");
                    } else if (taint_role == TaintRole::Sink) {
                        ws_out_.graph.set_node_property(call_bb, "is_sink", "true");
                    } else if (is_sanitizer) {
                        ws_out_.graph.set_node_property(call_bb, "is_sanitizer", "true");
                    }
                    if (typestate_op == TypestateOp::Open) {
                        ws_out_.graph.set_node_property(call_bb, "is_open", "true");
                    } else if (typestate_op == TypestateOp::Use) {
                        ws_out_.graph.set_node_property(call_bb, "is_use", "true");
                    } else if (typestate_op == TypestateOp::Close) {
                        ws_out_.graph.set_node_property(call_bb, "is_close", "true");
                    }

                    std::optional<SpecResult> spec_target;
                    if (auto fn_it = mc.fn_ref_by_callee_id.find(node.callee_id);
                        fn_it != mc.fn_ref_by_callee_id.end()) {
                        spec_target = get_or_create_specialization(
                            fn_it->second.first, fn_it->second.second, arg_nodes);
                    }

                    insight::NodeId resolved_target_sym = 0;
                    insight::NodeId resolved_target_exit = 0;
                    if (auto it = cur_mod().sym_nodes.find(node.callee_id);
                        it != cur_mod().sym_nodes.end()) {
                        const insight::NodeId base_callee_sym = it->second;
                        const insight::NodeId target_sym =
                            spec_target.has_value() ? spec_target->sym : base_callee_sym;
                        resolved_target_sym = target_sym;
                        ws_out_.graph.add_edge(call_bb, target_sym, insight::EdgeKind::CALLS);
                        if (spec_target.has_value()) {
                            // Keep base function symbol referenced for GraphStatsAnalyzer!
                            ws_out_.graph.add_edge(call_bb, base_callee_sym, insight::EdgeKind::USES);
                        }
                        if (!is_sanitizer) {
                            ws_out_.graph.add_edge(call_bb, target_sym, insight::EdgeKind::INVOKE_CALL);
                            const insight::NodeId target_exit =
                                spec_target.has_value()
                                    ? spec_target->exit
                                    : (cur_mod().fn_exits.contains(node.callee_id)
                                           ? cur_mod().fn_exits.at(node.callee_id)
                                           : insight::NodeId{0});
                            resolved_target_exit = target_exit;
                            if (target_exit != 0) {
                                insight::Edge ret_edge(target_exit, call_bb, insight::EdgeKind::RET_FLOW);
                                ret_edge.set_context(insight::ContextKind::CallSite, call_bb);
                                ws_out_.graph.add_edge(ret_edge);
                                pending_call_returns_.push_back(
                                    PendingCallReturn{cs_node, target_sym, target_exit, lhs_var_id});
                            }
                        }
                    }

                    if (resolved_target_sym != 0 && !node.args.empty()) {
                        pending_call_param_consts_.push_back(PendingCallParamConsts{
                            fn_sym, resolved_target_sym, call_bb, std::move(call_arg_consts)});
                    }

                    const std::vector<insight::NodeId>* formal_params = nullptr;
                    if (resolved_target_sym != 0) {
                        if (auto pit = fn_param_nodes_by_sym_.find(resolved_target_sym);
                            pit != fn_param_nodes_by_sym_.end()) {
                            formal_params = &pit->second;
                        }
                    }

                    for (size_t k = 0; k < arg_nodes.size(); ++k) {
                        const insight::NodeId arg_id = arg_nodes[k];
                        if (arg_id == 0) {
                            continue;
                        }
                        // On a Sanitizer call_bb, omit PARAM_BINDING for non-BorrowMut arguments so
                        // insight's TaintAnalysisProblem does NOT sanitize the caller's original
                        // variable in-place (e.g. `let clean = sanitize(raw); exec(raw);` MUST still
                        // catch tainted `raw`!), while preserving in-place sanitization for BorrowMut.
                        if (!is_sanitizer || arg_is_borrow_mut[k]) {
                            insight::Edge bb_pb(call_bb, arg_id, insight::EdgeKind::PARAM_BINDING);
                            bb_pb.set_attribute("arg_index", std::to_string(k));
                            ws_out_.graph.add_edge(bb_pb);
                        }

                        insight::Edge cs_pb(cs_node, arg_id, insight::EdgeKind::PARAM_BINDING);
                        cs_pb.set_attribute("arg_index", std::to_string(k));
                        ws_out_.graph.add_edge(cs_pb);

                        if (!is_sanitizer && formal_params != nullptr && k < formal_params->size() &&
                            (*formal_params)[k] != 0) {
                            insight::Edge arg_to_param(
                                arg_id, (*formal_params)[k], insight::EdgeKind::PARAM_BINDING);
                            arg_to_param.set_context(insight::ContextKind::CallSite, cs_node);
                            arg_to_param.set_attribute("arg_index", std::to_string(k));
                            arg_to_param.set_attribute("call_site", std::to_string(cs_node));
                            arg_to_param.set_attribute("callee", std::to_string(resolved_target_sym));
                            ws_out_.graph.add_edge(arg_to_param);
                        }

                        if (k == 0 && (typestate_op == TypestateOp::Use ||
                                       typestate_op == TypestateOp::Close)) {
                            ws_out_.graph.set_node_property(call_bb, "arg_var", std::to_string(arg_id));
                        }
                        if (!is_sanitizer && !is_source && !is_internal_fn &&
                            typestate_op == TypestateOp::None) {
                            // Opaque unannotated extern without a CFG body: conservative DFG propagation
                            ws_out_.graph.add_edge(arg_id, lhs_var_id, insight::EdgeKind::DFG);
                        }
                    }

                    // 3. Post-call continuation block so return-site flow (CallToReturn / ReturnFlow)
                    //    always lands on a dedicated successor before the next call or return!
                    const insight::NodeId post_call_bb = add_bb(
                        fn_sym,
                        "call_ret_" + std::to_string(block_counter_++),
                        stmt_path);
                    ws_out_.graph.add_edge(call_bb, post_call_bb, insight::EdgeKind::FLOWS_TO);
                    if (!using_direct_lhs) {
                        define_temp_var(post_call_bb, lhs_var_id);
                    }

                    // Bump SSA versions on mutably borrowed arguments so subsequent branch
                    // conditions do not falsely assume pre-call values still hold.
                    for (insight::NodeId mvid : mut_borrowed_var_ids) {
                        bump_ssa_version(mvid);
                    }

                    return LoweredExpr{
                        post_call_bb,
                        lhs_var_id,
                        {lhs_var_id},
                        /*is_call=*/true,
                        is_sanitizer,
                        using_direct_lhs,
                        /*is_internal_call=*/(resolved_target_exit != 0),
                    };
                } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                    insight::NodeId cur_bb = pred_bb;
                    if (!node.args.empty()) {
                        const insight::NodeId arg_eval_bb = add_bb(
                            fn_sym,
                            "spawn_args_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(cur_bb, arg_eval_bb, insight::EdgeKind::FLOWS_TO);
                        cur_bb = arg_eval_bb;
                    }

                    std::vector<insight::NodeId> arg_nodes(node.args.size(), 0);
                    for (size_t k = 0; k < node.args.size(); ++k) {
                        LoweredExpr arg_res = lower_expr_anf(
                            node.args[k], cur_bb, fn_sym, stmt_path, scopes, depth + 1);
                        cur_bb = arg_res.tail_bb;
                        arg_nodes[k] = arg_res.value_node;
                    }

                    const insight::NodeId spawn_bb = add_bb(
                        fn_sym,
                        "spawn_" + std::to_string(block_counter_++),
                        stmt_path);
                    ws_out_.graph.add_edge(cur_bb, spawn_bb, insight::EdgeKind::FLOWS_TO);

                    const auto& mc = cur_mod();
                    const std::string cname =
                        mc.callee_name.contains(node.callee_id)
                            ? mc.callee_name.at(node.callee_id)
                            : node.callee_id;

                    const insight::NodeId cs_node = add_data_node(
                        insight::DataKind::CallSite,
                        "callsite_" + std::to_string(callsite_counter_++));
                    ws_out_.graph.set_node_property(cs_node, "callee_id", node.callee_id);
                    ws_out_.graph.add_edge(spawn_bb, cs_node, insight::EdgeKind::CONTAINS);
                    ws_out_.node_id_to_json_path[cs_node] = format_node_json_path(stmt_path);

                    const bool using_direct_lhs = direct_lhs_var.has_value() && *direct_lhs_var != 0;
                    const insight::NodeId lhs_var_id =
                        using_direct_lhs ? *direct_lhs_var : create_temp_var(fn_sym, stmt_path);

                    ws_out_.graph.set_node_property(spawn_bb, "is_call_site", "true");
                    ws_out_.graph.set_node_property(spawn_bb, "lhs_var", std::to_string(lhs_var_id));
                    ws_out_.graph.set_node_property(cs_node, "lhs_var", std::to_string(lhs_var_id));
                    if (!cname.empty()) {
                        ws_out_.graph.set_node_property(spawn_bb, "callee_name", cname);
                    }

                    // Asynchronous Spawn edge discipline: specialize lock-carrying callees per
                    // concrete mutex tuple and emit EdgeKind::USES (NOT synchronous CALLS /
                    // INVOKE_CALL) so GraphStatsAnalyzer marks spawned targets reachable while
                    // ConcurrencyAnalyzer analyzes the spawned thread entry with an empty lockset!
                    std::optional<SpecResult> spec_target;
                    if (auto fn_it = mc.fn_ref_by_callee_id.find(node.callee_id);
                        fn_it != mc.fn_ref_by_callee_id.end()) {
                        spec_target = get_or_create_specialization(
                            fn_it->second.first, fn_it->second.second, arg_nodes);
                    }

                    if (auto it = cur_mod().sym_nodes.find(node.callee_id);
                        it != cur_mod().sym_nodes.end()) {
                        const insight::NodeId base_callee_sym = it->second;
                        ws_out_.graph.add_edge(spawn_bb, base_callee_sym, insight::EdgeKind::USES);
                        if (spec_target.has_value()) {
                            ws_out_.graph.add_edge(spawn_bb, spec_target->sym, insight::EdgeKind::USES);
                        }
                    }

                    for (size_t k = 0; k < arg_nodes.size(); ++k) {
                        const insight::NodeId arg_id = arg_nodes[k];
                        if (arg_id == 0) {
                            continue;
                        }
                        insight::Edge bb_pb(spawn_bb, arg_id, insight::EdgeKind::PARAM_BINDING);
                        bb_pb.set_attribute("arg_index", std::to_string(k));
                        ws_out_.graph.add_edge(bb_pb);

                        insight::Edge cs_pb(cs_node, arg_id, insight::EdgeKind::PARAM_BINDING);
                        cs_pb.set_attribute("arg_index", std::to_string(k));
                        ws_out_.graph.add_edge(cs_pb);
                    }

                    const insight::NodeId post_spawn_bb = add_bb(
                        fn_sym,
                        "spawn_ret_" + std::to_string(block_counter_++),
                        stmt_path);
                    ws_out_.graph.add_edge(spawn_bb, post_spawn_bb, insight::EdgeKind::FLOWS_TO);
                    if (!using_direct_lhs) {
                        define_temp_var(post_spawn_bb, lhs_var_id);
                    }

                    return LoweredExpr{
                        post_spawn_bb,
                        lhs_var_id,
                        {lhs_var_id},
                        /*is_call=*/true,
                        /*is_sanitizer=*/false,
                        using_direct_lhs,
                    };
                } else {
                    (void)node;
                    return LoweredExpr{pred_bb, 0, {}, false, false, false};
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
                        // Create var_id BEFORE lowering init (without binding it in scope yet!) so a
                        // direct Call init can target var_id directly as lhs_var without shadowing outer vars.
                        const insight::NodeId var_id =
                            add_data_node(insight::DataKind::Variable, node.name);
                        ws_out_.graph.set_node_property(var_id, "var_name", node.name);
                        if (is_mutex_value_type(node.type)) {
                            ws_out_.graph.set_node_property(var_id, "type", "pthread_mutex_t");
                            concrete_mutex_nodes_.insert(var_id);
                        } else if (node.type.kind == TypeKind::Atomic) {
                            ws_out_.graph.set_node_property(var_id, "type", "std::atomic");
                        } else {
                            ws_out_.graph.set_node_property(var_id, "type", std::string(type_to_string(node.type)));
                        }
                        var_node_types_[var_id] = node.type;
                        ws_out_.graph.set_node_property(var_id, "has_init", node.init.has_value() ? "true" : "false");
                        ws_out_.graph.add_edge(fn_sym, var_id, insight::EdgeKind::CONTAINS);
                        ws_out_.node_id_to_json_path[var_id] = format_node_json_path(stmt_path);

                        insight::NodeId pred_for_decl = *curr_tail;
                        LoweredExpr init_res;
                        AffineIntExpr init_lcp;

                        if (node.init.has_value()) {
                            init_lcp = extract_affine_for_scopes(*node.init, scopes);
                            const insight::NodeId read_bb = add_bb(
                                fn_sym,
                                "let_init_" + std::to_string(block_counter_++),
                                stmt_path);
                            ws_out_.graph.add_edge(*curr_tail, read_bb, insight::EdgeKind::FLOWS_TO);
                            init_res = lower_expr_anf(
                                *node.init, read_bb, fn_sym, stmt_path, scopes, depth + 1, var_id);
                            pred_for_decl = init_res.tail_bb;
                        }

                        scopes.back()[node.name] = var_id;
                        var_ssa_version_[var_id] = 0;
                        var_next_version_[var_id] = 1;

                        const insight::NodeId decl_bb = add_bb(
                            fn_sym,
                            "let_decl_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(pred_for_decl, decl_bb, insight::EdgeKind::FLOWS_TO);
                        ws_out_.graph.add_edge(decl_bb, var_id, insight::EdgeKind::DECLARES);
                        if (node.init.has_value()) {
                            ws_out_.graph.add_edge(decl_bb, var_id, insight::EdgeKind::DEFINES);
                            if (init_res.alloc_node != 0) {
                                record_alias_points_to(var_id, init_res.alloc_node);
                            }
                            if (!init_res.direct_lhs_assigned && !init_res.is_sanitizer_call) {
                                for (insight::NodeId u : init_res.deps) {
                                    if (u != 0 && u != var_id) {
                                        ws_out_.graph.add_edge(u, var_id, insight::EdgeKind::DFG);
                                    }
                                }
                                if (init_res.value_node != 0 && init_res.value_node != var_id) {
                                    record_alias_points_to(var_id, init_res.value_node);
                                }
                            }
                            if (init_res.direct_lhs_assigned && init_res.is_internal_call) {
                                // Preserve interprocedurally computed LCP return value on var_id
                                // via identity affine transfer while still emitting StoreExpr for MemorySSA.
                                const AffineIntExpr id_aff{
                                    AffineIntExpr::Kind::Affine, 1, 0, var_id};
                                emit_store_expr(decl_bb, var_id, stmt_path, "", &id_aff, var_id);
                            } else {
                                emit_store_expr(
                                    decl_bb, var_id, stmt_path, "", &init_lcp, init_res.value_node);
                            }
                        }
                        curr_tail = decl_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        const auto target_var_id = lookup_var(scopes, node.name);
                        const AffineIntExpr rhs_lcp = extract_affine_for_scopes(node.value, scopes);

                        const insight::NodeId read_bb = add_bb(
                            fn_sym,
                            "assign_rhs_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(*curr_tail, read_bb, insight::EdgeKind::FLOWS_TO);

                        const LoweredExpr rhs_res = lower_expr_anf(
                            node.value, read_bb, fn_sym, stmt_path, scopes, depth + 1, target_var_id);

                        const insight::NodeId assign_bb = add_bb(
                            fn_sym,
                            "assign_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(rhs_res.tail_bb, assign_bb, insight::EdgeKind::FLOWS_TO);
                        if (target_var_id.has_value()) {
                            ws_out_.graph.add_edge(assign_bb, *target_var_id, insight::EdgeKind::DEFINES);
                            if (rhs_res.alloc_node != 0) {
                                record_alias_points_to(*target_var_id, rhs_res.alloc_node);
                            }
                            if (!rhs_res.direct_lhs_assigned && !rhs_res.is_sanitizer_call) {
                                for (insight::NodeId u : rhs_res.deps) {
                                    if (u != 0 && u != *target_var_id) {
                                        ws_out_.graph.add_edge(u, *target_var_id, insight::EdgeKind::DFG);
                                    }
                                }
                                if (rhs_res.value_node != 0 && rhs_res.value_node != *target_var_id) {
                                    record_alias_points_to(*target_var_id, rhs_res.value_node);
                                }
                            }
                            if (rhs_res.direct_lhs_assigned && rhs_res.is_internal_call) {
                                const AffineIntExpr id_aff{
                                    AffineIntExpr::Kind::Affine, 1, 0, *target_var_id};
                                emit_store_expr(
                                    assign_bb, *target_var_id, stmt_path, "", &id_aff, *target_var_id);
                            } else {
                                emit_store_expr(
                                    assign_bb, *target_var_id, stmt_path, "", &rhs_lcp, rhs_res.value_node);
                            }
                            bump_ssa_version(*target_var_id);
                        }
                        curr_tail = assign_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                         std::is_same_v<T, Stmt::DerefAssign>) {
                        const auto target_var_id = lookup_var(scopes, node.var_name);

                        const insight::NodeId read_bb = add_bb(
                            fn_sym,
                            "mut_rhs_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(*curr_tail, read_bb, insight::EdgeKind::FLOWS_TO);

                        const LoweredExpr rhs_res = lower_expr_anf(
                            node.value, read_bb, fn_sym, stmt_path, scopes, depth + 1);

                        const insight::NodeId mut_bb = add_bb(
                            fn_sym,
                            "mut_set_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(rhs_res.tail_bb, mut_bb, insight::EdgeKind::FLOWS_TO);
                        if (target_var_id.has_value()) {
                            add_bb_use(mut_bb, *target_var_id);
                            std::string fname;
                            if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                                fname = node.field_name;
                            }
                            emit_store_expr(
                                mut_bb, *target_var_id, stmt_path, fname, nullptr, rhs_res.value_node);
                            if (const auto gn_it = guard_to_global_node_.find(*target_var_id);
                                gn_it != guard_to_global_node_.end()) {
                                emit_store_expr(
                                    mut_bb, gn_it->second, stmt_path, fname, nullptr, rhs_res.value_node);
                            }
                            if (!rhs_res.is_sanitizer_call) {
                                const auto g_it = guard_to_global_shadow_.find(*target_var_id);
                                for (insight::NodeId u : rhs_res.deps) {
                                    if (u != 0 && u != *target_var_id) {
                                        ws_out_.graph.add_edge(u, *target_var_id, insight::EdgeKind::DFG);
                                        if (g_it != guard_to_global_shadow_.end() &&
                                            u != g_it->second) {
                                            ws_out_.graph.add_edge(
                                                u, g_it->second, insight::EdgeKind::DFG);
                                        }
                                    }
                                }
                            }
                            bump_ssa_version(*target_var_id);
                        }
                        curr_tail = mut_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                        const insight::NodeId scrut_bb = add_bb(
                            fn_sym,
                            "match_scrut_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(*curr_tail, scrut_bb, insight::EdgeKind::FLOWS_TO);

                        const LoweredExpr scrut_res = lower_expr_anf(
                            node.scrutinee, scrut_bb, fn_sym, stmt_path, scopes, depth + 1);

                        if (node.arms.empty()) {
                            curr_tail = scrut_res.tail_bb;
                            return;
                        }

                        const auto pre_versions = var_ssa_version_;
                        const uint64_t match_id = block_counter_++;
                        insight::NodeId chain_prev = scrut_res.tail_bb;
                        bool chain_from_branch_false = false;
                        std::string prev_branch_cond;

                        std::vector<insight::NodeId> arm_tails;
                        std::vector<std::unordered_map<insight::NodeId, uint32_t>> arm_versions;

                        for (size_t a = 0; a < node.arms.size(); ++a) {
                            const MatchArm& arm = node.arms[a];
                            const std::string arm_path = stmt_path + ".arms[" + std::to_string(a) + "]";
                            const insight::NodeId arm_entry = add_bb(
                                fn_sym,
                                "match_arm_" + std::to_string(block_counter_++),
                                arm_path + ".body");

                            if (a + 1 < node.arms.size()) {
                                const std::string arm_cond =
                                    "__match_" + std::to_string(match_id) + " == " + std::to_string(a);
                                const insight::NodeId br_node = add_control_node(
                                    insight::ControlKind::Branch,
                                    "match_branch_" + std::to_string(block_counter_++));
                                ws_out_.graph.set_node_property(br_node, "condition_expr", arm_cond);
                                ws_out_.graph.add_edge(fn_sym, br_node, insight::EdgeKind::CONTAINS);
                                ws_out_.node_id_to_json_path[br_node] = format_node_json_path(arm_path);

                                if (chain_from_branch_false) {
                                    insight::Edge fe(chain_prev, br_node, insight::EdgeKind::BRANCH_FALSE);
                                    fe.set_attribute("condition_expr", prev_branch_cond);
                                    ws_out_.graph.add_edge(fe);
                                    ws_out_.graph.add_edge(chain_prev, br_node, insight::EdgeKind::CONTROLS);
                                } else {
                                    ws_out_.graph.add_edge(chain_prev, br_node, insight::EdgeKind::FLOWS_TO);
                                }

                                insight::Edge te(br_node, arm_entry, insight::EdgeKind::BRANCH_TRUE);
                                te.set_attribute("condition_expr", arm_cond);
                                ws_out_.graph.add_edge(te);
                                ws_out_.graph.add_edge(br_node, arm_entry, insight::EdgeKind::CONTROLS);

                                chain_prev = br_node;
                                chain_from_branch_false = true;
                                prev_branch_cond = arm_cond;
                            } else {
                                if (chain_from_branch_false) {
                                    insight::Edge fe(chain_prev, arm_entry, insight::EdgeKind::BRANCH_FALSE);
                                    fe.set_attribute("condition_expr", prev_branch_cond);
                                    ws_out_.graph.add_edge(fe);
                                    ws_out_.graph.add_edge(chain_prev, arm_entry, insight::EdgeKind::CONTROLS);
                                } else {
                                    ws_out_.graph.add_edge(chain_prev, arm_entry, insight::EdgeKind::FLOWS_TO);
                                }
                            }

                            var_ssa_version_ = pre_versions;
                            scopes.emplace_back();
                            if (arm.bind_name.has_value()) {
                                const insight::NodeId bind_id =
                                    add_data_node(insight::DataKind::Variable, *arm.bind_name);
                                ws_out_.graph.set_node_property(bind_id, "var_name", *arm.bind_name);
                                ws_out_.graph.set_node_property(bind_id, "has_init", "true");
                                // Infer payload type for Result/Enum match bindings so Box<Mutex<T>>
                                // or Struct-with-mutex payloads are tracked cleanly!
                                std::optional<TelosType> scrut_ty;
                                if (scrut_res.value_node != 0) {
                                    if (auto vit = var_node_types_.find(scrut_res.value_node);
                                        vit != var_node_types_.end()) {
                                        scrut_ty = vit->second;
                                    }
                                }
                                if (scrut_ty.has_value()) {
                                    const TelosType* su = &(*scrut_ty);
                                    while ((su->kind == TypeKind::Own || su->kind == TypeKind::Ref ||
                                            su->kind == TypeKind::MutRef) &&
                                           su->elem != nullptr) {
                                        su = su->elem.get();
                                    }
                                    std::optional<TelosType> payload_ty;
                                    if (su->kind == TypeKind::Result) {
                                        if (arm.variant_name == "Ok" && su->elem) {
                                            payload_ty = *su->elem;
                                        } else if (arm.variant_name == "Err" && su->err_type) {
                                            payload_ty = *su->err_type;
                                        }
                                    } else if (su->kind == TypeKind::Enum) {
                                        if (auto eit = cur_mod().enums.find(su->name);
                                            eit != cur_mod().enums.end()) {
                                            for (const auto& v : eit->second->variants) {
                                                if (v.name == arm.variant_name) {
                                                    payload_ty = v.payload;
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                    if (payload_ty.has_value()) {
                                        var_node_types_[bind_id] = *payload_ty;
                                        if (is_mutex_value_type(*payload_ty)) {
                                            ws_out_.graph.set_node_property(
                                                bind_id, "type", "pthread_mutex_t");
                                            concrete_mutex_nodes_.insert(bind_id);
                                        } else {
                                            ws_out_.graph.set_node_property(
                                                bind_id, "type",
                                                std::string(type_to_string(*payload_ty)));
                                        }
                                    }
                                }
                                ws_out_.graph.add_edge(fn_sym, bind_id, insight::EdgeKind::CONTAINS);
                                ws_out_.graph.add_edge(arm_entry, bind_id, insight::EdgeKind::DECLARES);
                                ws_out_.graph.add_edge(arm_entry, bind_id, insight::EdgeKind::DEFINES);
                                for (insight::NodeId u : scrut_res.deps) {
                                    if (u != 0) {
                                        ws_out_.graph.add_edge(u, bind_id, insight::EdgeKind::DFG);
                                    }
                                }
                                if (scrut_res.value_node != 0) {
                                    record_alias_points_to(bind_id, scrut_res.value_node);
                                }
                                ws_out_.node_id_to_json_path[bind_id] = format_node_json_path(arm_path);
                                scopes.back()[*arm.bind_name] = bind_id;
                                var_ssa_version_[bind_id] = 0;
                                var_next_version_[bind_id] = 1;
                            }

                            const auto arm_tail = lower_stmt_list(
                                arm.body,
                                arm_path + ".body",
                                arm_entry,
                                fn,
                                fn_sym,
                                fn_entry,
                                fn_exit,
                                scopes,
                                depth + 1);
                            scopes.pop_back();

                            if (arm_tail.has_value()) {
                                arm_tails.push_back(*arm_tail);
                                arm_versions.push_back(var_ssa_version_);
                            }
                        }

                        if (arm_tails.empty()) {
                            var_ssa_version_ = pre_versions;
                            curr_tail = std::nullopt;
                        } else {
                            var_ssa_version_ = pre_versions;
                            if (arm_tails.size() == 1) {
                                for (const auto& [vid, pre_v] : pre_versions) {
                                    if (auto it = arm_versions[0].find(vid); it != arm_versions[0].end()) {
                                        var_ssa_version_[vid] = it->second;
                                    }
                                }
                            } else {
                                for (const auto& [vid, pre_v] : pre_versions) {
                                    bool modified = false;
                                    for (const auto& av : arm_versions) {
                                        auto it = av.find(vid);
                                        if (it != av.end() && it->second != pre_v) {
                                            modified = true;
                                            break;
                                        }
                                    }
                                    if (modified) {
                                        bump_ssa_version(vid);
                                    }
                                }
                            }

                            const insight::NodeId merge_bb = add_bb(
                                fn_sym,
                                "match_merge_" + std::to_string(block_counter_++),
                                stmt_path);
                            for (insight::NodeId tail : arm_tails) {
                                ws_out_.graph.add_edge(tail, merge_bb, insight::EdgeKind::FLOWS_TO);
                            }
                            curr_tail = merge_bb;
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        const auto smt_var_resolver = [&](std::string_view vname) -> std::string {
                            if (const auto vid = lookup_var(scopes, std::string(vname)); vid.has_value()) {
                                const auto ver_it = var_ssa_version_.find(*vid);
                                const uint32_t ver = (ver_it != var_ssa_version_.end()) ? ver_it->second : 0U;
                                return sanitize_smt_ident(vname) + "__n" + std::to_string(*vid) +
                                       "_v" + std::to_string(ver);
                            }
                            return sanitize_smt_ident(vname);
                        };

                        const auto smt_type_resolver =
                            [&](std::string_view vname) -> std::optional<TelosType> {
                            if (const auto vid = lookup_var(scopes, std::string(vname)); vid.has_value()) {
                                if (auto vit = var_node_types_.find(*vid); vit != var_node_types_.end()) {
                                    return vit->second;
                                }
                            }
                            return std::nullopt;
                        };

                        const std::string cond_str = format_smt_condition_scoped(
                            node.cond, smt_var_resolver, smt_opaque_counter_, smt_type_resolver,
                            &cur_mod().structs);

                        const insight::NodeId cond_bb = add_bb(
                            fn_sym,
                            "if_cond_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(*curr_tail, cond_bb, insight::EdgeKind::FLOWS_TO);

                        const LoweredExpr cond_res = lower_expr_anf(
                            node.cond, cond_bb, fn_sym, stmt_path, scopes, depth + 1);

                        const insight::NodeId branch_node = add_control_node(
                            insight::ControlKind::Branch,
                            "if_branch_" + std::to_string(block_counter_++));
                        ws_out_.graph.set_node_property(branch_node, "condition_expr", cond_str);
                        ws_out_.graph.add_edge(fn_sym, branch_node, insight::EdgeKind::CONTAINS);
                        ws_out_.node_id_to_json_path[branch_node] = format_node_json_path(stmt_path);
                        ws_out_.graph.add_edge(cond_res.tail_bb, branch_node, insight::EdgeKind::FLOWS_TO);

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
                        ws_out_.graph.add_edge(true_edge);

                        insight::Edge false_edge(branch_node, else_entry, insight::EdgeKind::BRANCH_FALSE);
                        false_edge.set_attribute("condition_expr", cond_str);
                        ws_out_.graph.add_edge(false_edge);

                        ws_out_.graph.add_edge(branch_node, then_entry, insight::EdgeKind::CONTROLS);
                        ws_out_.graph.add_edge(branch_node, else_entry, insight::EdgeKind::CONTROLS);

                        if (record_branches_) {
                            ws_out_.branches.push_back(WorkspaceBranchRecord{
                                cur_mod().mod->module_name,
                                BranchRecord{
                                    fn.id,
                                    fn_entry,
                                    branch_node,
                                    then_entry,
                                    else_entry,
                                    cond_str,
                                    format_node_json_path(stmt_path),
                                },
                            });
                        }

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
                                ws_out_.graph.add_edge(*then_tail, merge_bb, insight::EdgeKind::FLOWS_TO);
                            }
                            if (else_tail.has_value()) {
                                ws_out_.graph.add_edge(*else_tail, merge_bb, insight::EdgeKind::FLOWS_TO);
                            }
                            curr_tail = merge_bb;
                        } else {
                            var_ssa_version_ = pre_versions;
                            curr_tail = std::nullopt;
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::While>) {
                        std::unordered_set<insight::NodeId> modified_set;
                        collect_assigned_outer_vars(node.cond, node.body, scopes, modified_set, depth + 1);
                        std::vector<insight::NodeId> modified_vars(modified_set.begin(), modified_set.end());
                        std::sort(modified_vars.begin(), modified_vars.end());

                        // Loop header is a join point: bump SSA versions for loop-modified outer vars.
                        for (insight::NodeId vid : modified_vars) {
                            bump_ssa_version(vid);
                        }

                        const auto smt_var_resolver = [&](std::string_view vname) -> std::string {
                            if (const auto vid = lookup_var(scopes, std::string(vname)); vid.has_value()) {
                                const auto ver_it = var_ssa_version_.find(*vid);
                                const uint32_t ver = (ver_it != var_ssa_version_.end()) ? ver_it->second : 0U;
                                return sanitize_smt_ident(vname) + "__n" + std::to_string(*vid) +
                                       "_v" + std::to_string(ver);
                            }
                            return sanitize_smt_ident(vname);
                        };

                        const auto smt_type_resolver =
                            [&](std::string_view vname) -> std::optional<TelosType> {
                            if (const auto vid = lookup_var(scopes, std::string(vname)); vid.has_value()) {
                                if (auto vit = var_node_types_.find(*vid); vit != var_node_types_.end()) {
                                    return vit->second;
                                }
                            }
                            return std::nullopt;
                        };

                        const std::string cond_str = format_smt_condition_scoped(
                            node.cond, smt_var_resolver, smt_opaque_counter_, smt_type_resolver,
                            &cur_mod().structs);

                        const insight::NodeId cond_bb = add_bb(
                            fn_sym,
                            "while_cond_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(*curr_tail, cond_bb, insight::EdgeKind::FLOWS_TO);

                        const LoweredExpr cond_res = lower_expr_anf(
                            node.cond, cond_bb, fn_sym, stmt_path, scopes, depth + 1);

                        const insight::NodeId header_node = add_control_node(
                            insight::ControlKind::LoopHeader,
                            "while_header_" + std::to_string(block_counter_++));
                        ws_out_.graph.set_node_property(header_node, "condition_expr", cond_str);
                        ws_out_.graph.add_edge(fn_sym, header_node, insight::EdgeKind::CONTAINS);
                        ws_out_.node_id_to_json_path[header_node] = format_node_json_path(stmt_path);
                        ws_out_.graph.add_edge(cond_res.tail_bb, header_node, insight::EdgeKind::FLOWS_TO);

                        const insight::NodeId body_entry = add_bb(
                            fn_sym,
                            "while_body_" + std::to_string(block_counter_++),
                            stmt_path + ".body");
                        const insight::NodeId exit_node = add_control_node(
                            insight::ControlKind::LoopExit,
                            "while_exit_" + std::to_string(block_counter_++));
                        ws_out_.graph.add_edge(fn_sym, exit_node, insight::EdgeKind::CONTAINS);
                        ws_out_.node_id_to_json_path[exit_node] = format_node_json_path(stmt_path);

                        insight::Edge true_edge(header_node, body_entry, insight::EdgeKind::BRANCH_TRUE);
                        true_edge.set_attribute("condition_expr", cond_str);
                        ws_out_.graph.add_edge(true_edge);

                        insight::Edge false_edge(header_node, exit_node, insight::EdgeKind::BRANCH_FALSE);
                        false_edge.set_attribute("condition_expr", cond_str);
                        ws_out_.graph.add_edge(false_edge);

                        ws_out_.graph.add_edge(header_node, body_entry, insight::EdgeKind::CONTROLS);
                        ws_out_.graph.add_edge(header_node, exit_node, insight::EdgeKind::CONTROLS);

                        if (record_branches_) {
                            ws_out_.branches.push_back(WorkspaceBranchRecord{
                                cur_mod().mod->module_name,
                                BranchRecord{
                                    fn.id,
                                    fn_entry,
                                    header_node,
                                    body_entry,
                                    exit_node,
                                    cond_str,
                                    format_node_json_path(stmt_path),
                                },
                            });
                        }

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
                            ws_out_.graph.add_edge(*body_tail, cond_bb, insight::EdgeKind::FLOWS_TO);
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
                        ws_out_.graph.add_edge(*curr_tail, ret_bb, insight::EdgeKind::FLOWS_TO);

                        const insight::NodeId ret_exit = add_control_node(
                            insight::ControlKind::ScopeExit,
                            "ret_exit_" + std::to_string(block_counter_++));
                        ws_out_.graph.add_edge(fn_sym, ret_exit, insight::EdgeKind::CONTAINS);
                        ws_out_.node_id_to_json_path[ret_exit] = format_node_json_path(stmt_path);

                        insight::NodeId ret_tail = ret_bb;
                        if (node.value.has_value()) {
                            const AffineIntExpr ret_lcp =
                                extract_affine_for_scopes(*node.value, scopes);
                            const LoweredExpr val_res = lower_expr_anf(
                                *node.value, ret_bb, fn_sym, stmt_path, scopes, depth + 1);
                            ret_tail = val_res.tail_bb;
                            for (insight::NodeId u : val_res.deps) {
                                if (u != 0) {
                                    ws_out_.graph.add_edge(u, fn_exit, insight::EdgeKind::DFG);
                                }
                            }
                            if (ret_lcp.kind == AffineIntExpr::Kind::Const) {
                                auto rc_it = fn_exit_return_const_.find(fn_exit);
                                if (rc_it == fn_exit_return_const_.end()) {
                                    fn_exit_return_const_.emplace(fn_exit, ret_lcp.constant);
                                } else if (rc_it->second.has_value() &&
                                           *rc_it->second != ret_lcp.constant) {
                                    rc_it->second = std::nullopt;
                                }
                            } else {
                                fn_exit_return_const_[fn_exit] = std::nullopt;
                            }

                            insight::NodeId ret_var_id = val_res.value_node;
                            const bool is_nontrivial_affine =
                                ret_lcp.kind == AffineIntExpr::Kind::Affine &&
                                !(ret_lcp.coeff == 1 && ret_lcp.constant == 0 &&
                                  std::holds_alternative<Expr::Var>(node.value->node));
                            const bool is_collapsed_non_affine =
                                ret_lcp.kind == AffineIntExpr::Kind::Unknown &&
                                ret_var_id != 0 &&
                                (std::holds_alternative<Expr::Binary>(node.value->node) ||
                                 std::holds_alternative<Expr::Unary>(node.value->node));
                            if (is_nontrivial_affine || is_collapsed_non_affine) {
                                const insight::NodeId ret_tmp =
                                    create_temp_var(fn_sym, stmt_path);
                                define_temp_var(ret_tail, ret_tmp);
                                for (insight::NodeId u : val_res.deps) {
                                    if (u != 0 && u != ret_tmp) {
                                        ws_out_.graph.add_edge(u, ret_tmp, insight::EdgeKind::DFG);
                                    }
                                }
                                ws_out_.graph.add_edge(ret_tmp, fn_exit, insight::EdgeKind::DFG);
                                emit_store_expr(
                                    ret_tail, ret_tmp, stmt_path, "", &ret_lcp, val_res.value_node);
                                ret_var_id = ret_tmp;
                            }

                            if (ret_var_id != 0) {
                                ws_out_.graph.set_node_property(
                                    ret_exit, "return_var", std::to_string(ret_var_id));
                                ws_out_.graph.add_edge(
                                    ret_exit, ret_var_id, insight::EdgeKind::RET_FLOW);
                                ws_out_.graph.add_edge(
                                    fn_exit, ret_var_id, insight::EdgeKind::RET_FLOW);
                                fn_exit_return_vars_[fn_exit].push_back(ret_var_id);
                            }
                            fn_exit_ret_exits_[fn_exit].push_back(ret_exit);
                            fn_exit_return_count_[fn_exit]++;
                        }
                        // Unlock all enclosing active locks in LIFO order BEFORE jumping to ScopeExit!
                        for (auto it = active_locks_.rbegin(); it != active_locks_.rend(); ++it) {
                            const insight::NodeId lk_node = *it;
                            const insight::NodeId unlock_bb = add_bb(
                                fn_sym,
                                "lock_rel_ret_" + std::to_string(block_counter_++),
                                stmt_path);
                            ws_out_.graph.add_edge(ret_tail, unlock_bb, insight::EdgeKind::FLOWS_TO);
                            ws_out_.graph.set_node_property(unlock_bb, "callee_name", "pthread_mutex_unlock");
                            ws_out_.graph.set_node_property(unlock_bb, "is_call_site", "true");
                            if (lk_node != 0) {
                                add_bb_use(unlock_bb, lk_node);
                                insight::Edge pb(unlock_bb, lk_node, insight::EdgeKind::PARAM_BINDING);
                                pb.set_attribute("arg_index", "0");
                                ws_out_.graph.add_edge(pb);
                            }
                            ret_tail = unlock_bb;
                        }
                        ws_out_.graph.add_edge(ret_tail, ret_exit, insight::EdgeKind::FLOWS_TO);
                        ws_out_.graph.add_edge(ret_exit, fn_exit, insight::EdgeKind::FLOWS_TO);
                        curr_tail = std::nullopt;
                    } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                        const insight::NodeId expr_bb = add_bb(
                            fn_sym,
                            "expr_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(*curr_tail, expr_bb, insight::EdgeKind::FLOWS_TO);

                        const LoweredExpr expr_res = lower_expr_anf(
                            node.expr, expr_bb, fn_sym, stmt_path, scopes, depth + 1);
                        curr_tail = expr_res.tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                        const auto target_var_id = lookup_var(scopes, node.var_name);
                        const insight::NodeId eval_bb = add_bb(
                            fn_sym,
                            "slice_set_eval_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(*curr_tail, eval_bb, insight::EdgeKind::FLOWS_TO);
                        const LoweredExpr idx_res = lower_expr_anf(
                            node.index, eval_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr val_res = lower_expr_anf(
                            node.value, idx_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const insight::NodeId set_bb = add_bb(
                            fn_sym,
                            "slice_set_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(val_res.tail_bb, set_bb, insight::EdgeKind::FLOWS_TO);
                        if (target_var_id.has_value()) {
                            add_bb_use(set_bb, *target_var_id);
                            emit_store_expr(
                                set_bb, *target_var_id, stmt_path, "", nullptr, val_res.value_node);
                            if (const auto gn_it = guard_to_global_node_.find(*target_var_id);
                                gn_it != guard_to_global_node_.end()) {
                                emit_store_expr(
                                    set_bb, gn_it->second, stmt_path, "", nullptr, val_res.value_node);
                            }
                            if (!val_res.is_sanitizer_call) {
                                const auto g_it = guard_to_global_shadow_.find(*target_var_id);
                                for (insight::NodeId u : val_res.deps) {
                                    if (u != 0 && u != *target_var_id) {
                                        ws_out_.graph.add_edge(u, *target_var_id, insight::EdgeKind::DFG);
                                        if (g_it != guard_to_global_shadow_.end() &&
                                            u != g_it->second) {
                                            ws_out_.graph.add_edge(
                                                u, g_it->second, insight::EdgeKind::DFG);
                                        }
                                    }
                                }
                            }
                            bump_ssa_version(*target_var_id);
                        }
                        curr_tail = set_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                        const auto target_var_id = lookup_var(scopes, node.var_name);
                        const insight::NodeId eval_bb = add_bb(
                            fn_sym,
                            "slice_store_le_eval_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(*curr_tail, eval_bb, insight::EdgeKind::FLOWS_TO);
                        const LoweredExpr ofs_res = lower_expr_anf(
                            node.offset, eval_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr val_res = lower_expr_anf(
                            node.value, ofs_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const insight::NodeId set_bb = add_bb(
                            fn_sym,
                            "slice_store_le_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(val_res.tail_bb, set_bb, insight::EdgeKind::FLOWS_TO);
                        if (target_var_id.has_value()) {
                            add_bb_use(set_bb, *target_var_id);
                            emit_store_expr(
                                set_bb, *target_var_id, stmt_path, "", nullptr, val_res.value_node);
                            if (const auto gn_it = guard_to_global_node_.find(*target_var_id);
                                gn_it != guard_to_global_node_.end()) {
                                emit_store_expr(
                                    set_bb, gn_it->second, stmt_path, "", nullptr, val_res.value_node);
                            }
                            if (!val_res.is_sanitizer_call) {
                                const auto g_it = guard_to_global_shadow_.find(*target_var_id);
                                for (insight::NodeId u : val_res.deps) {
                                    if (u != 0 && u != *target_var_id) {
                                        ws_out_.graph.add_edge(u, *target_var_id, insight::EdgeKind::DFG);
                                        if (g_it != guard_to_global_shadow_.end() &&
                                            u != g_it->second) {
                                            ws_out_.graph.add_edge(
                                                u, g_it->second, insight::EdgeKind::DFG);
                                        }
                                    }
                                }
                            }
                            bump_ssa_version(*target_var_id);
                        }
                        curr_tail = set_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                        const insight::NodeId eval_bb = add_bb(
                            fn_sym,
                            "slice_copy_eval_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(*curr_tail, eval_bb, insight::EdgeKind::FLOWS_TO);
                        const LoweredExpr dst_res = lower_expr_anf(
                            node.dst, eval_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr dst_ofs_res = lower_expr_anf(
                            node.dst_ofs, dst_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr src_res = lower_expr_anf(
                            node.src, dst_ofs_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr src_ofs_res = lower_expr_anf(
                            node.src_ofs, src_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr len_res = lower_expr_anf(
                            node.len, src_ofs_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const insight::NodeId copy_bb = add_bb(
                            fn_sym,
                            "slice_copy_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(len_res.tail_bb, copy_bb, insight::EdgeKind::FLOWS_TO);
                        // Resolve underlying dst variable for DFG taint propagation (src -> dst)
                        std::optional<insight::NodeId> target_var_id;
                        const Expr* cur_dst = &node.dst;
                        uint32_t hops = 0;
                        while (cur_dst != nullptr && hops < kMaxIrDepth) {
                            if (const auto* ss = std::get_if<Expr::SubSlice>(&cur_dst->node)) {
                                cur_dst = ss->slice.get();
                                ++hops;
                                continue;
                            }
                            if (const auto* v = std::get_if<Expr::Var>(&cur_dst->node)) {
                                target_var_id = lookup_var(scopes, v->name);
                            } else if (const auto* bms =
                                           std::get_if<Expr::BufAsMutSlice>(&cur_dst->node)) {
                                target_var_id = lookup_var(scopes, bms->var_name);
                            }
                            break;
                        }
                        const insight::NodeId dst_nid =
                            target_var_id.value_or(dst_res.value_node);
                        if (dst_nid != 0) {
                            add_bb_use(copy_bb, dst_nid);
                            emit_store_expr(
                                copy_bb, dst_nid, stmt_path, "", nullptr, src_res.value_node);
                            if (target_var_id.has_value()) {
                                if (const auto gn_it = guard_to_global_node_.find(*target_var_id);
                                    gn_it != guard_to_global_node_.end()) {
                                    emit_store_expr(
                                        copy_bb, gn_it->second, stmt_path, "", nullptr, src_res.value_node);
                                }
                            }
                            if (!src_res.is_sanitizer_call) {
                                const auto g_it =
                                    target_var_id.has_value()
                                        ? guard_to_global_shadow_.find(*target_var_id)
                                        : guard_to_global_shadow_.end();
                                for (insight::NodeId u : src_res.deps) {
                                    if (u != 0 && u != dst_nid) {
                                        ws_out_.graph.add_edge(u, dst_nid, insight::EdgeKind::DFG);
                                        if (g_it != guard_to_global_shadow_.end() &&
                                            u != g_it->second) {
                                            ws_out_.graph.add_edge(
                                                u, g_it->second, insight::EdgeKind::DFG);
                                        }
                                    }
                                }
                            }
                            if (target_var_id.has_value()) {
                                bump_ssa_version(*target_var_id);
                            }
                        }
                        curr_tail = copy_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                        const insight::NodeId eval_bb = add_bb(
                            fn_sym,
                            "atomic_store_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(*curr_tail, eval_bb, insight::EdgeKind::FLOWS_TO);
                        const LoweredExpr tgt_res = lower_expr_anf(
                            node.target, eval_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr val_res = lower_expr_anf(
                            node.value, tgt_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        if (tgt_res.value_node != 0) {
                            emit_store_expr(
                                val_res.tail_bb, tgt_res.value_node, stmt_path, "", nullptr,
                                val_res.value_node);
                        }
                        if (tgt_res.value_node != 0 && !val_res.is_sanitizer_call) {
                            const auto sit = global_data_shadow_.find(tgt_res.value_node);
                            for (insight::NodeId u : val_res.deps) {
                                if (u != 0 && u != tgt_res.value_node) {
                                    ws_out_.graph.add_edge(u, tgt_res.value_node, insight::EdgeKind::DFG);
                                    if (sit != global_data_shadow_.end() && u != sit->second) {
                                        ws_out_.graph.add_edge(u, sit->second, insight::EdgeKind::DFG);
                                    }
                                }
                            }
                        }
                        curr_tail = val_res.tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                        const insight::NodeId eval_bb = add_bb(
                            fn_sym,
                            "lock_eval_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(*curr_tail, eval_bb, insight::EdgeKind::FLOWS_TO);
                        const LoweredExpr mtx_res = lower_expr_anf(
                            node.mutex_expr, eval_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const insight::NodeId mutex_node = mtx_res.value_node;

                        const insight::NodeId lock_bb = add_bb(
                            fn_sym,
                            "lock_acq_" + std::to_string(block_counter_++),
                            stmt_path);
                        ws_out_.graph.add_edge(mtx_res.tail_bb, lock_bb, insight::EdgeKind::FLOWS_TO);
                        ws_out_.graph.set_node_property(lock_bb, "callee_name", "pthread_mutex_lock");
                        ws_out_.graph.set_node_property(lock_bb, "is_call_site", "true");
                        if (mutex_node != 0) {
                            add_bb_use(lock_bb, mutex_node);
                            insight::Edge pb(lock_bb, mutex_node, insight::EdgeKind::PARAM_BINDING);
                            pb.set_attribute("arg_index", "0");
                            ws_out_.graph.add_edge(pb);
                        }

                        const insight::NodeId guard_id =
                            add_data_node(insight::DataKind::Variable, node.guard_name);
                        ws_out_.graph.set_node_property(guard_id, "var_name", node.guard_name);
                        ws_out_.graph.set_node_property(guard_id, "type", "guard_ref");
                        ws_out_.graph.set_node_property(guard_id, "has_init", "true");
                        if (mutex_node != 0) {
                            if (auto vit = var_node_types_.find(mutex_node);
                                vit != var_node_types_.end()) {
                                const TelosType* mu = &vit->second;
                                while ((mu->kind == TypeKind::Ref || mu->kind == TypeKind::Own ||
                                        mu->kind == TypeKind::Box) &&
                                       mu->elem != nullptr) {
                                    mu = mu->elem.get();
                                }
                                if (mu->kind == TypeKind::Mutex && mu->elem != nullptr) {
                                    var_node_types_[guard_id] = TelosType::make_mut_ref(*mu->elem);
                                }
                            }
                        }
                        ws_out_.graph.add_edge(fn_sym, guard_id, insight::EdgeKind::CONTAINS);
                        ws_out_.graph.add_edge(lock_bb, guard_id, insight::EdgeKind::DECLARES);
                        ws_out_.graph.add_edge(lock_bb, guard_id, insight::EdgeKind::DEFINES);
                        if (mutex_node != 0) {
                            ws_out_.graph.add_edge(mutex_node, guard_id, insight::EdgeKind::DFG);
                            const insight::NodeId mtx_root = resolve_canonical_lock_root(mutex_node);
                            if (is_global_var_node(mtx_root)) {
                                guard_to_global_node_[guard_id] = mtx_root;
                            }
                            if (const auto sit = global_data_shadow_.find(mtx_root);
                                sit != global_data_shadow_.end()) {
                                ws_out_.graph.add_edge(sit->second, guard_id, insight::EdgeKind::DFG);
                                guard_to_global_shadow_[guard_id] = sit->second;
                            }
                        }
                        ws_out_.node_id_to_json_path[guard_id] = format_node_json_path(stmt_path);
                        var_ssa_version_[guard_id] = 0;
                        var_next_version_[guard_id] = 1;

                        active_locks_.push_back(mutex_node);
                        scopes.emplace_back();
                        scopes.back()[node.guard_name] = guard_id;
                        const auto body_tail = lower_stmt_list(
                            node.body,
                            stmt_path + ".body",
                            lock_bb,
                            fn,
                            fn_sym,
                            fn_entry,
                            fn_exit,
                            scopes,
                            depth + 1);
                        scopes.pop_back();
                        active_locks_.pop_back();

                        if (body_tail.has_value()) {
                            const insight::NodeId unlock_bb = add_bb(
                                fn_sym,
                                "lock_rel_" + std::to_string(block_counter_++),
                                stmt_path);
                            ws_out_.graph.add_edge(*body_tail, unlock_bb, insight::EdgeKind::FLOWS_TO);
                            ws_out_.graph.set_node_property(unlock_bb, "callee_name", "pthread_mutex_unlock");
                            ws_out_.graph.set_node_property(unlock_bb, "is_call_site", "true");
                            if (mutex_node != 0) {
                                add_bb_use(unlock_bb, mutex_node);
                                insight::Edge pb(unlock_bb, mutex_node, insight::EdgeKind::PARAM_BINDING);
                                pb.set_attribute("arg_index", "0");
                                ws_out_.graph.add_edge(pb);
                            }
                            curr_tail = unlock_bb;
                        } else {
                            curr_tail = std::nullopt;
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                        const LoweredExpr cv_res = lower_expr_anf(node.condvar, *curr_tail, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr m_res = lower_expr_anf(node.mutex, cv_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        curr_tail = m_res.tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                        const LoweredExpr cv_res = lower_expr_anf(node.condvar, *curr_tail, fn_sym, stmt_path, scopes, depth + 1);
                        curr_tail = cv_res.tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                        const LoweredExpr vec_res = lower_expr_anf(node.vec, *curr_tail, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr idx_res = lower_expr_anf(node.index, vec_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr val_res = lower_expr_anf(node.value, idx_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        if (vec_res.value_node != 0) {
                            emit_store_expr(
                                val_res.tail_bb, vec_res.value_node, stmt_path, "", nullptr, val_res.value_node);
                        }
                        curr_tail = val_res.tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                        curr_tail = lower_expr_anf(node.vec, *curr_tail, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                        curr_tail = lower_expr_anf(node.value, *curr_tail, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::ThreadYield>) {
                        // no subexpressions
                    } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                        curr_tail = lower_expr_anf(node.ptr, *curr_tail, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                        const LoweredExpr dst_res = lower_expr_anf(node.dst, *curr_tail, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr val_res = lower_expr_anf(node.value, dst_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        if (dst_res.value_node != 0) {
                            emit_store_expr(
                                val_res.tail_bb, dst_res.value_node, stmt_path, "", nullptr, val_res.value_node);
                        }
                        curr_tail = val_res.tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                        insight::NodeId cur = lower_expr_anf(node.vec, *curr_tail, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                        curr_tail = lower_expr_anf(node.new_len, cur, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe> || std::is_same_v<T, Stmt::SliceStoreU16>) {
                        const auto target_var_id = lookup_var(scopes, node.var_name);
                        const LoweredExpr ofs_res = lower_expr_anf(node.offset, *curr_tail, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr val_res = lower_expr_anf(node.value, ofs_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        if (target_var_id.has_value()) {
                            emit_store_expr(
                                val_res.tail_bb, *target_var_id, stmt_path, "", nullptr, val_res.value_node);
                        }
                        curr_tail = val_res.tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                        curr_tail = lower_expr_anf(node.ns, *curr_tail, fn_sym, stmt_path, scopes, depth + 1).tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                         std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                        const LoweredExpr ptr_res = lower_expr_anf(node.ptr, *curr_tail, fn_sym, stmt_path, scopes, depth + 1);
                        const LoweredExpr val_res = lower_expr_anf(node.value, ptr_res.tail_bb, fn_sym, stmt_path, scopes, depth + 1);
                        if (ptr_res.value_node != 0) {
                            emit_store_expr(
                                val_res.tail_bb, ptr_res.value_node, stmt_path, "", nullptr, val_res.value_node);
                        }
                        curr_tail = val_res.tail_bb;
                    } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                         std::is_same_v<T, Stmt::WithWriteLock>) {
                        constexpr bool is_write = std::is_same_v<T, Stmt::WithWriteLock>;
                        const insight::NodeId eval_bb = add_bb(
                            fn_sym, "rwlock_eval_" + std::to_string(block_counter_++), stmt_path);
                        ws_out_.graph.add_edge(*curr_tail, eval_bb, insight::EdgeKind::FLOWS_TO);
                        const LoweredExpr rw_res = lower_expr_anf(
                            node.rwlock_expr, eval_bb, fn_sym, stmt_path, scopes, depth + 1);
                        const insight::NodeId rw_node = rw_res.value_node;

                        const insight::NodeId lock_bb = add_bb(
                            fn_sym, "rwlock_acq_" + std::to_string(block_counter_++), stmt_path);
                        ws_out_.graph.add_edge(rw_res.tail_bb, lock_bb, insight::EdgeKind::FLOWS_TO);
                        ws_out_.graph.set_node_property(lock_bb, "callee_name", "pthread_mutex_lock");
                        ws_out_.graph.set_node_property(lock_bb, "is_call_site", "true");
                        if (rw_node != 0) {
                            add_bb_use(lock_bb, rw_node);
                            insight::Edge pb(lock_bb, rw_node, insight::EdgeKind::PARAM_BINDING);
                            pb.set_attribute("arg_index", "0");
                            ws_out_.graph.add_edge(pb);
                        }

                        const insight::NodeId guard_id =
                            add_data_node(insight::DataKind::Variable, node.guard_name);
                        ws_out_.graph.set_node_property(guard_id, "var_name", node.guard_name);
                        ws_out_.graph.set_node_property(guard_id, "type", is_write ? "guard_ref" : "guard_ro_ref");
                        ws_out_.graph.set_node_property(guard_id, "has_init", "true");
                        if (rw_node != 0) {
                            if (auto vit = var_node_types_.find(rw_node); vit != var_node_types_.end()) {
                                const TelosType* ru = &vit->second;
                                while ((ru->kind == TypeKind::Ref || ru->kind == TypeKind::Own ||
                                        ru->kind == TypeKind::Box || ru->kind == TypeKind::Arc) &&
                                       ru->elem != nullptr) {
                                    ru = ru->elem.get();
                                }
                                if (ru->kind == TypeKind::RwLock && ru->elem != nullptr) {
                                    var_node_types_[guard_id] =
                                        is_write ? TelosType::make_mut_ref(*ru->elem)
                                                 : TelosType::make_ref(*ru->elem);
                                }
                            }
                        }
                        ws_out_.graph.add_edge(fn_sym, guard_id, insight::EdgeKind::CONTAINS);
                        ws_out_.graph.add_edge(lock_bb, guard_id, insight::EdgeKind::DECLARES);
                        ws_out_.graph.add_edge(lock_bb, guard_id, insight::EdgeKind::DEFINES);
                        if (rw_node != 0) {
                            ws_out_.graph.add_edge(rw_node, guard_id, insight::EdgeKind::DFG);
                            const insight::NodeId rw_root = resolve_canonical_lock_root(rw_node);
                            if (is_global_var_node(rw_root)) {
                                guard_to_global_node_[guard_id] = rw_root;
                            }
                            if (const auto sit = global_data_shadow_.find(rw_root);
                                sit != global_data_shadow_.end()) {
                                ws_out_.graph.add_edge(sit->second, guard_id, insight::EdgeKind::DFG);
                                guard_to_global_shadow_[guard_id] = sit->second;
                            }
                        }
                        ws_out_.node_id_to_json_path[guard_id] = format_node_json_path(stmt_path);
                        var_ssa_version_[guard_id] = 0;
                        var_next_version_[guard_id] = 1;

                        active_locks_.push_back(rw_node);
                        scopes.emplace_back();
                        scopes.back()[node.guard_name] = guard_id;
                        const auto body_tail = lower_stmt_list(
                            node.body, stmt_path + ".body", lock_bb, fn, fn_sym, fn_entry, fn_exit,
                            scopes, depth + 1);
                        scopes.pop_back();
                        active_locks_.pop_back();

                        if (body_tail.has_value()) {
                            const insight::NodeId unlock_bb = add_bb(
                                fn_sym, "rwlock_rel_" + std::to_string(block_counter_++), stmt_path);
                            ws_out_.graph.add_edge(*body_tail, unlock_bb, insight::EdgeKind::FLOWS_TO);
                            ws_out_.graph.set_node_property(unlock_bb, "callee_name", "pthread_mutex_unlock");
                            ws_out_.graph.set_node_property(unlock_bb, "is_call_site", "true");
                            if (rw_node != 0) {
                                add_bb_use(unlock_bb, rw_node);
                                insight::Edge pb(unlock_bb, rw_node, insight::EdgeKind::PARAM_BINDING);
                                pb.set_attribute("arg_index", "0");
                                ws_out_.graph.add_edge(pb);
                            }
                            curr_tail = unlock_bb;
                        } else {
                            curr_tail = std::nullopt;
                        }
                    } else {
                        (void)node;
                    }
                },
                stmt.node);
        }
        return curr_tail;
    }

    std::optional<SpecResult> get_or_create_specialization(
        size_t target_mod_idx,
        size_t fn_idx,
        const std::vector<insight::NodeId>& arg_nodes) {
        const auto& target_mc = mods_[target_mod_idx];
        const auto& target_mod = *target_mc.mod;
        const auto& fn = target_mod.functions[fn_idx];
        std::vector<insight::NodeId> bindings(fn.params.size(), 0);
        bool has_any_binding = false;

        for (size_t p_idx = 0; p_idx < fn.params.size() && p_idx < arg_nodes.size(); ++p_idx) {
            const auto& p = fn.params[p_idx];
            if (!is_lock_carrying_ref_param(target_mc.structs, p.type) || arg_nodes[p_idx] == 0) {
                continue;
            }
            const insight::NodeId root = resolve_canonical_lock_root(arg_nodes[p_idx]);
            if (is_ref_mutex_type(p.type)) {
                if (concrete_mutex_nodes_.contains(root)) {
                    bindings[p_idx] = root;
                    has_any_binding = true;
                }
            } else {
                // ref<StructWithMutex>
                bindings[p_idx] = root;
                has_any_binding = true;
            }
        }

        if (!has_any_binding) {
            return std::nullopt;
        }

        const std::tuple<size_t, size_t, std::vector<insight::NodeId>> key{
            target_mod_idx, fn_idx, bindings};
        if (auto it = specializations_.find(key); it != specializations_.end()) {
            return it->second;
        }
        const std::pair<size_t, size_t> fn_pair{target_mod_idx, fn_idx};
        if (active_specs_.contains(key) ||
            spec_count_per_fn_[fn_pair] >= kMaxSpecializationsPerFn) {
            return std::nullopt;
        }

        // Switch active module context to target_mod_idx so specialized nodes are allocated in
        // target_mod_idx's partition and resolve target_mod_idx's globals/imports/types!
        const size_t saved_mod_idx = active_mod_idx_;
        active_mod_idx_ = target_mod_idx;

        const size_t clone_id = ++spec_count_per_fn_[fn_pair];
        const std::string fn_path = "$.functions[" + std::to_string(fn_idx) + "]";
        const std::string base_fn_name =
            workspace_mode_ ? (target_mod.module_name + "::" + fn.name) : fn.name;
        const std::string spec_name = base_fn_name + "__spec_" + std::to_string(clone_id);

        const insight::NodeId sym =
            add_symbol_node(insight::SymbolKind::Function, spec_name);
        ws_out_.graph.set_node_property(sym, "telos.origin_symbol_id", fn.id);
        ws_out_.graph.set_node_property(sym, "telos.module_name", target_mod.module_name);
        ws_out_.graph.set_node_property(sym, "simple_name", spec_name);
        ws_out_.graph.set_node_property(sym, "ret_type", std::string(type_to_string(fn.ret_type)));
        ws_out_.node_id_to_json_path[sym] = format_node_json_path(fn_path);
        ws_out_.node_id_to_symbol_info[sym] =
            WorkspaceSymbolInfo{target_mod.module_name, fn.id, "fn", fn_path};

        const insight::NodeId fn_entry =
            add_control_node(insight::ControlKind::FunctionEntry, spec_name + "_entry");
        const insight::NodeId fn_exit =
            add_control_node(insight::ControlKind::FunctionExit, spec_name + "_exit");
        ws_out_.graph.add_edge(sym, fn_entry, insight::EdgeKind::CONTAINS);
        ws_out_.graph.add_edge(sym, fn_exit, insight::EdgeKind::CONTAINS);
        ws_out_.graph.add_edge(sym, fn_entry, insight::EdgeKind::CONTROLS);
        ws_out_.node_id_to_json_path[fn_entry] = format_node_json_path(fn_path);
        ws_out_.node_id_to_json_path[fn_exit] = format_node_json_path(fn_path);

        ScopeMap spec_param_scope;
        std::vector<insight::NodeId> spec_param_nodes;
        spec_param_nodes.reserve(fn.params.size());
        for (size_t p_idx = 0; p_idx < fn.params.size(); ++p_idx) {
            const auto& p = fn.params[p_idx];
            const insight::NodeId param_node =
                add_data_node(insight::DataKind::Parameter, p.name);
            ws_out_.graph.set_node_property(param_node, "var_name", p.name);
            ws_out_.graph.set_node_property(param_node, "is_parameter", "true");
            ws_out_.graph.set_node_property(param_node, "param_index", std::to_string(p_idx));
            if (bindings[p_idx] != 0) {
                // Non-mutex type so ConcurrencyAnalyzer::scan_primitives() does NOT add param_node
                // to known_locks_, allowing resolve_target_lock to hop 1-to-1 along POINTS_TO!
                ws_out_.graph.set_node_property(param_node, "type", "ref_handle");
                canonical_lock_target_[param_node] = bindings[p_idx];
                if (is_ref_mutex_type(p.type)) {
                    record_alias_points_to(param_node, bindings[p_idx]);
                }
            } else if (is_mutex_value_type(p.type) || is_ref_mutex_type(p.type)) {
                ws_out_.graph.set_node_property(param_node, "type", "pthread_mutex_t");
                concrete_mutex_nodes_.insert(param_node);
            } else if (p.type.kind == TypeKind::Atomic) {
                ws_out_.graph.set_node_property(param_node, "type", "std::atomic");
            } else {
                ws_out_.graph.set_node_property(param_node, "type", std::string(type_to_string(p.type)));
            }
            var_node_types_[param_node] = p.type;
            ws_out_.graph.add_edge(sym, param_node, insight::EdgeKind::CONTAINS);
            ws_out_.graph.add_edge(fn_entry, param_node, insight::EdgeKind::DEFINES);
            ws_out_.node_id_to_json_path[param_node] =
                format_node_json_path(fn_path + ".params[" + std::to_string(p_idx) + "]");
            spec_param_scope[p.name] = param_node;
            spec_param_nodes.push_back(param_node);
            var_ssa_version_[param_node] = 0;
            var_next_version_[param_node] = 1;
        }
        fn_param_nodes_by_sym_[sym] = std::move(spec_param_nodes);

        const SpecResult res{sym, fn_entry, fn_exit};
        specializations_.emplace(key, res);
        active_specs_.insert(key);

        // Save caller lowering state before recursively lowering specialized callee body
        auto saved_locks = std::move(active_locks_);
        active_locks_.clear();
        auto saved_ssa = var_ssa_version_;
        auto saved_write_counts = std::move(cur_fn_var_write_counts_);
        cur_fn_var_write_counts_.clear();
        for (const auto& p : fn.params) {
            cur_fn_var_write_counts_[p.name]++;
        }
        count_var_writes_in_stmts(fn.body, cur_fn_var_write_counts_);
        const bool saved_record_branches = record_branches_;
        record_branches_ = false;

        ScopeStack spec_scopes;
        spec_scopes.push_back(mods_[target_mod_idx].scope0_globals);
        spec_scopes.push_back(std::move(spec_param_scope));

        const auto tail = lower_stmt_list(
            fn.body,
            fn_path + ".body",
            fn_entry,
            fn,
            sym,
            fn_entry,
            fn_exit,
            spec_scopes,
            1);
        if (tail.has_value()) {
            ws_out_.graph.add_edge(*tail, fn_exit, insight::EdgeKind::FLOWS_TO);
        }

        record_branches_ = saved_record_branches;
        cur_fn_var_write_counts_ = std::move(saved_write_counts);
        var_ssa_version_ = std::move(saved_ssa);
        active_locks_ = std::move(saved_locks);
        active_specs_.erase(key);
        active_mod_idx_ = saved_mod_idx;
        return res;
    }

    void pass2_lower_bodies() {
        for (size_t m_idx = 0; m_idx < mods_.size(); ++m_idx) {
            active_mod_idx_ = m_idx;
            const auto& mc = mods_[m_idx];
            const TelosModule& mod = *mc.mod;
            for (size_t i = 0; i < mod.functions.size(); ++i) {
                const auto& fn = mod.functions[i];
                const std::string fn_path = "$.functions[" + std::to_string(i) + "]";
                const insight::NodeId fn_sym = mc.fn_sym_nodes[i];
                const insight::NodeId fn_entry = mc.fn_entry_by_index[i];
                const insight::NodeId fn_exit = mc.fn_exit_by_index[i];

                active_locks_.clear();
                cur_fn_var_write_counts_.clear();
                for (const auto& p : fn.params) {
                    cur_fn_var_write_counts_[p.name]++;
                }
                count_var_writes_in_stmts(fn.body, cur_fn_var_write_counts_);
                record_branches_ = true;
                ScopeStack scopes;
                scopes.push_back(mc.scope0_globals);
                scopes.push_back(mc.fn_param_scopes[i]);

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
                    ws_out_.graph.add_edge(*tail, fn_exit, insight::EdgeKind::FLOWS_TO);
                }
            }
        }
    }

    void pass3_wire_call_returns() {
        for (const auto& [fn_exit, opt_const] : fn_exit_return_const_) {
            if (opt_const.has_value()) {
                const std::string cstr = std::to_string(*opt_const);
                ws_out_.graph.set_node_property(fn_exit, "return_const", cstr);
                if (const auto rit = fn_exit_ret_exits_.find(fn_exit);
                    rit != fn_exit_ret_exits_.end()) {
                    for (insight::NodeId ret_exit : rit->second) {
                        ws_out_.graph.set_node_property(ret_exit, "return_const", cstr);
                    }
                }
            }
        }
        // Only set `return_var` on `fn_exit` when all return statements in the function
        // agree on a single unambiguous return variable (avoids overwriting `return_var`
        // with one branch's variable in multi-return functions).
        for (const auto& [fn_exit, ret_vars] : fn_exit_return_vars_) {
            if (ret_vars.empty()) {
                continue;
            }
            const auto cnt_it = fn_exit_return_count_.find(fn_exit);
            if (cnt_it != fn_exit_return_count_.end() && cnt_it->second != ret_vars.size()) {
                continue;
            }
            const insight::NodeId first = ret_vars.front();
            bool all_same = (first != 0);
            for (insight::NodeId rv : ret_vars) {
                if (rv != first) {
                    all_same = false;
                    break;
                }
            }
            if (all_same) {
                ws_out_.graph.set_node_property(fn_exit, "return_var", std::to_string(first));
            }
        }
        // Only propagate `param_const_<k>` onto `call_bb` when every call from the same
        // caller to the same callee agrees on the same constant value for parameter `k`
        // (avoids SMTPathVerifier asserting `callee::p == c1 && callee::p == c2` UNSAT
        // across multiple calls to the same callee along a single intraprocedural path).
        struct ParamConstAgg {
            bool seen = false;
            bool consistent = true;
            int64_t val = 0;
        };
        std::map<std::tuple<insight::NodeId, insight::NodeId, size_t>, ParamConstAgg> arg_aggs;
        for (const auto& pc : pending_call_param_consts_) {
            for (size_t k = 0; k < pc.arg_consts.size(); ++k) {
                auto& agg = arg_aggs[{pc.caller_fn_sym, pc.target_sym, k}];
                if (!pc.arg_consts[k].has_value()) {
                    agg.seen = true;
                    agg.consistent = false;
                } else if (!agg.seen) {
                    agg.seen = true;
                    agg.val = *pc.arg_consts[k];
                } else if (agg.consistent && agg.val != *pc.arg_consts[k]) {
                    agg.consistent = false;
                }
            }
        }
        for (const auto& pc : pending_call_param_consts_) {
            for (size_t k = 0; k < pc.arg_consts.size(); ++k) {
                if (!pc.arg_consts[k].has_value()) {
                    continue;
                }
                const auto it = arg_aggs.find({pc.caller_fn_sym, pc.target_sym, k});
                if (it != arg_aggs.end() && it->second.consistent) {
                    ws_out_.graph.set_node_property(
                        pc.call_bb, "param_const_" + std::to_string(k),
                        std::to_string(*pc.arg_consts[k]));
                }
            }
        }
        for (const auto& pcr : pending_call_returns_) {
            const auto it = fn_exit_return_vars_.find(pcr.target_exit);
            if (it == fn_exit_return_vars_.end() || pcr.lhs_var_id == 0) {
                continue;
            }
            std::unordered_set<insight::NodeId> seen_ret_vars;
            for (insight::NodeId ret_var : it->second) {
                if (ret_var == 0 || !seen_ret_vars.insert(ret_var).second) {
                    continue;
                }
                insight::Edge rf(ret_var, pcr.lhs_var_id, insight::EdgeKind::RET_FLOW);
                rf.set_context(insight::ContextKind::CallSite, pcr.cs_node);
                rf.set_attribute("call_site", std::to_string(pcr.cs_node));
                rf.set_attribute("callee", std::to_string(pcr.target_sym));
                ws_out_.graph.add_edge(rf);
            }
        }
    }

    struct PendingCallReturn {
        insight::NodeId cs_node = 0;
        insight::NodeId target_sym = 0;
        insight::NodeId target_exit = 0;
        insight::NodeId lhs_var_id = 0;
    };

    struct PendingCallParamConsts {
        insight::NodeId caller_fn_sym = 0;
        insight::NodeId target_sym = 0;
        insight::NodeId call_bb = 0;
        std::vector<std::optional<int64_t>> arg_consts;
    };

    bool workspace_mode_ = false;
    size_t active_mod_idx_ = 0;
    std::vector<ModCtx> mods_;
    std::unordered_map<std::string, size_t> mod_index_by_name_;
    LoweredWorkspaceGraph ws_out_;

    std::unordered_map<insight::NodeId, insight::NodeId> global_data_shadow_;
    std::unordered_map<insight::NodeId, insight::NodeId> guard_to_global_shadow_;
    std::unordered_map<insight::NodeId, insight::NodeId> guard_to_global_node_;
    std::unordered_map<insight::NodeId, std::vector<insight::NodeId>> fn_param_nodes_by_sym_;
    std::unordered_map<insight::NodeId, std::vector<insight::NodeId>> fn_exit_return_vars_;
    std::unordered_map<insight::NodeId, std::vector<insight::NodeId>> fn_exit_ret_exits_;
    std::unordered_map<insight::NodeId, std::optional<int64_t>> fn_exit_return_const_;
    std::unordered_map<insight::NodeId, size_t> fn_exit_return_count_;
    std::vector<PendingCallReturn> pending_call_returns_;
    std::vector<PendingCallParamConsts> pending_call_param_consts_;
    std::unordered_map<insight::NodeId, uint64_t> bb_elem_idx_;
    std::unordered_map<std::string, size_t> cur_fn_var_write_counts_;
    std::unordered_map<insight::NodeId, TelosType> var_node_types_;
    std::unordered_set<insight::NodeId> concrete_mutex_nodes_;
    std::unordered_map<insight::NodeId, insight::NodeId> canonical_lock_target_;
    std::map<std::pair<insight::NodeId, std::string>, insight::NodeId> struct_field_nodes_;
    std::map<std::tuple<size_t, size_t, std::vector<insight::NodeId>>, SpecResult> specializations_;
    std::map<std::pair<size_t, size_t>, size_t> spec_count_per_fn_;
    std::set<std::tuple<size_t, size_t, std::vector<insight::NodeId>>> active_specs_;
    std::vector<insight::NodeId> active_locks_;
    bool record_branches_ = true;
    std::unordered_map<insight::NodeId, uint32_t> var_ssa_version_;
    std::unordered_map<insight::NodeId, uint32_t> var_next_version_;
    std::unordered_map<insight::NodeId, std::unordered_set<insight::NodeId>> bb_uses_seen_;
    std::unordered_map<insight::NodeId, std::unordered_set<insight::NodeId>> var_alias_roots_;
    size_t smt_opaque_counter_ = 0;
    uint64_t block_counter_ = 0;
    uint64_t callsite_counter_ = 0;
    uint64_t temp_counter_ = 0;
    uint64_t mem_op_counter_ = 0;
    uint64_t alloc_counter_ = 0;
};

}  // namespace

std::string format_smt_condition(const Expr& expr) {
    size_t opaque_counter = 0;
    return format_smt_expr_impl(expr, opaque_counter, 0, {});
}

LoweredGraph lower_to_insight_graph(const TelosModule& mod,
                                    uint32_t module_index,
                                    const ImportedSymbolTable* imports) {
    GraphLowerer lowerer(mod, module_index, imports);
    return lowerer.run_single();
}

LoweredWorkspaceGraph lower_workspace_to_insight_graph(
    const std::vector<TelosModule>& ordered_modules,
    const std::unordered_map<std::string, ImportedSymbolTable>& import_tables) {
    GraphLowerer lowerer(ordered_modules, import_tables);
    return lowerer.run_workspace();
}

}  // namespace telos
