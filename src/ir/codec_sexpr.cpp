#include "telos/codec.hpp"

#include <array>
#include <bit>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace telos {

namespace {

using dendron::ErrorCode;
using dendron::synth::RepairDiagnostic;
using dendron::synth::SynthStage;

inline constexpr std::array<std::string_view, 29> kTypeVocab = {{
    "void", "bool", "i32", "i64", "u8", "str_z", "u32", "u64", "f32", "f64",
    "struct", "enum", "result", "slice", "own", "ref", "mut_ref", "handle", "linear_handle",
    "mut_slice", "box", "buf", "stack_buf", "arena", "mutex", "atomic", "thread_handle",
    "type_param", "type_app",
}};

inline constexpr std::array<std::string_view, 3> kTaintRoleVocab = {{
    "source", "sink", "sanitizer",
}};

inline constexpr std::array<std::string_view, 3> kTypestateOpVocab = {{
    "open", "use", "close",
}};

inline constexpr std::array<std::string_view, 5> kMemoryOrderVocab = {{
    "relaxed", "acquire", "release", "acq_rel", "seq_cst",
}};

inline constexpr std::array<std::string_view, 2> kVisibilityVocab = {{
    "private", "public",
}};

inline constexpr std::array<std::string_view, 8> kEffectVocab = {{
    "alloc", "ffi", "io", "lock", "pure", "read_mem", "thread", "write_mem",
}};

inline constexpr std::array<std::string_view, 63> kExprHeadVocab = {{
    "bool", "i32", "i64", "u32", "u64", "f32", "f64", "str_z", "var",
    "neg", "not", "~",
    "add", "sub", "mul", "div", "%", "&", "|", "^", "<<", ">>",
    "eq", "neq", "lt", "lte", "gt", "gte", "and", "or",
    "call", "struct_init", "field", "enum_init", "ok", "err",
    "slice_len", "slice_index", "subslice", "slice_load_u32_le", "slice_load_u64_le",
    "borrow", "borrow_mut", "deref",
    "cast", "bitcast", "box_new", "buf_alloc", "stack_buf_zero",
    "arena_create", "arena_alloc", "arena_used", "arena_cap",
    "buf_len", "buf_as_slice", "buf_as_mut_slice",
    "mutex_new", "atomic_new", "atomic_load", "atomic_fetch_add", "atomic_cas",
    "spawn", "join",
}};

inline constexpr std::array<std::string_view, 16> kStmtHeadVocab = {{
    "let", "set", "if", "while", "ret", "expr",
    "field_set", "deref_set", "match",
    "slice_set", "slice_copy", "slice_store_u32_le", "slice_store_u64_le",
    "atomic_store", "with_lock", "arena_reset",
}};

inline constexpr std::array<std::string_view, 8> kExternClauseVocab = {{
    "c_name", "params", "ret", "effects", "taint", "typestate", "requires", "ensures",
}};

inline constexpr std::array<std::string_view, 15> kFnClauseVocab = {{
    "name", "export_c", "constant_time", "vis", "type_params", "origin", "params", "ret", "effects",
    "taint", "typestate", "requires", "ensures", "decreases", "body",
}};

inline constexpr std::array<std::string_view, 3> kWhileClauseVocab = {{
    "invariant", "decreases", "body",
}};

inline constexpr std::array<std::string_view, 4> kTestClauseVocab = {{
    "target", "synthesized", "args", "expect",
}};

inline constexpr std::array<std::string_view, 8> kTopLevelDeclVocab = {{
    "ir_version", "import", "struct", "enum", "global", "extern", "fn", "test",
}};

bool is_primitive_kind(TypeKind k) noexcept {
    switch (k) {
        case TypeKind::Void:
        case TypeKind::Bool:
        case TypeKind::I32:
        case TypeKind::I64:
        case TypeKind::U8:
        case TypeKind::StrZ:
        case TypeKind::U32:
        case TypeKind::U64:
        case TypeKind::F32:
        case TypeKind::F64:
        case TypeKind::Arena:
        case TypeKind::CondVar:
            return true;
        default:
            return false;
    }
}

std::string_view sexpr_unary_op_to_string(UnaryOp op) noexcept {
    if (op == UnaryOp::BitNot) return "~";
    return unary_op_to_string(op);
}

std::optional<UnaryOp> sexpr_string_to_unary_op(std::string_view s) noexcept {
    if (s == "~") return UnaryOp::BitNot;
    return string_to_unary_op(s);
}

std::string_view sexpr_binary_op_to_string(BinaryOp op) noexcept {
    switch (op) {
        case BinaryOp::Rem:    return "%";
        case BinaryOp::BitAnd: return "&";
        case BinaryOp::BitOr:  return "|";
        case BinaryOp::BitXor: return "^";
        case BinaryOp::Shl:    return "<<";
        case BinaryOp::Shr:    return ">>";
        default:               return binary_op_to_string(op);
    }
}

std::optional<BinaryOp> sexpr_string_to_binary_op(std::string_view s) noexcept {
    if (s == "%")  return BinaryOp::Rem;
    if (s == "&")  return BinaryOp::BitAnd;
    if (s == "|")  return BinaryOp::BitOr;
    if (s == "^")  return BinaryOp::BitXor;
    if (s == "<<") return BinaryOp::Shl;
    if (s == ">>") return BinaryOp::Shr;
    return string_to_binary_op(s);
}

std::string format_f32_sexpr(float v) {
    if (std::isinf(v)) {
        return std::signbit(v) ? "-Inf" : "Inf";
    }
    if (std::isnan(v)) {
        const uint32_t bits = std::bit_cast<uint32_t>(v);
        const uint32_t canon = std::bit_cast<uint32_t>(std::numeric_limits<float>::quiet_NaN());
        if (bits == canon) return "NaN";
        char buf[32];
        std::snprintf(buf, sizeof(buf), "nan:0x%08x", bits);
        return std::string(buf);
    }
    if (v == 0.0f) {
        return std::signbit(v) ? "-0.0" : "0.0";
    }
    char buf[64];
    const auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), v);
    if (ec != std::errc{}) {
        return "0.0";
    }
    std::string s(buf, ptr);
    if (s.find('.') == std::string::npos && s.find('e') == std::string::npos &&
        s.find('E') == std::string::npos) {
        s.append(".0");
    }
    return s;
}

std::string format_f64_sexpr(double v) {
    if (std::isinf(v)) {
        return std::signbit(v) ? "-Inf" : "Inf";
    }
    if (std::isnan(v)) {
        const uint64_t bits = std::bit_cast<uint64_t>(v);
        const uint64_t canon = std::bit_cast<uint64_t>(std::numeric_limits<double>::quiet_NaN());
        if (bits == canon) return "NaN";
        char buf[32];
        std::snprintf(buf, sizeof(buf), "nan:0x%016llx", static_cast<unsigned long long>(bits));
        return std::string(buf);
    }
    if (v == 0.0) {
        return std::signbit(v) ? "-0.0" : "0.0";
    }
    char buf[64];
    const auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), v);
    if (ec != std::errc{}) {
        return "0.0";
    }
    std::string s(buf, ptr);
    if (s.find('.') == std::string::npos && s.find('e') == std::string::npos &&
        s.find('E') == std::string::npos) {
        s.append(".0");
    }
    return s;
}

RepairDiagnostic make_diag(ErrorCode err_code,
                           std::string code,
                           std::string path,
                           std::string message,
                           std::string expected = {},
                           std::string actual = {},
                           std::span<const std::string_view> vocab = {}) {
    RepairDiagnostic d;
    d.stage = SynthStage::Decode;
    d.error_code = err_code;
    d.code = std::move(code);
    d.json_path = std::move(path);
    d.message = std::move(message);
    d.expected = std::move(expected);
    d.actual = std::move(actual);
    if (!d.actual.empty() && !vocab.empty()) {
        d.candidates = dendron::synth::rank_candidates(d.actual, vocab, 5);
    }
    return d;
}

bool check_qualified_name_format(std::string_view s,
                                 const std::string& path,
                                 std::vector<RepairDiagnostic>& diags) {
    if (s.find("::") != std::string_view::npos && !split_qualified_name(s).has_value()) {
        diags.push_back(make_diag(
            ErrorCode::DomainValidationFailed,
            "InvalidQualifiedName",
            path,
            "Malformed qualified identifier '" + std::string(s) +
                "' (expected single '<alias>::<local>' without nested '::')",
            "<alias>::<local>",
            std::string(s)));
        return false;
    }
    return true;
}

bool is_ws(char c) noexcept {
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

// ============================================================================
// String Escaping / Pretty-Printer
// ============================================================================

void append_escaped_string(std::string& out, std::string_view s) {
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

bool is_bare_sexpr_token(std::string_view s) noexcept {
    if (s.empty()) {
        return false;
    }
    for (char c : s) {
        if (is_ws(c) || c == '(' || c == ')' || c == '"' || c == ';') {
            return false;
        }
    }
    return true;
}

void append_atom_or_string(std::string& out, std::string_view s) {
    if (is_bare_sexpr_token(s)) {
        out.append(s);
    } else {
        append_escaped_string(out, s);
    }
}

void append_indent(std::string& out, size_t spaces) {
    out.append(spaces, ' ');
}

void encode_type_sexpr(const TelosType& t, std::string& out, uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) {
        out.append("(...)");
        return;
    }
    if (is_primitive_kind(t.kind)) {
        out.append(primitive_type_to_string(t.kind));
        return;
    }
    switch (t.kind) {
        case TypeKind::Struct:
            out.append("(struct ");
            append_escaped_string(out, t.name);
            out.push_back(')');
            return;
        case TypeKind::Enum:
            out.append("(enum ");
            append_escaped_string(out, t.name);
            out.push_back(')');
            return;
        case TypeKind::Handle:
            out.append(t.is_linear ? "(linear_handle " : "(handle ");
            append_escaped_string(out, t.name);
            out.push_back(')');
            return;
        case TypeKind::StackBuf:
            out.append("(stack_buf ");
            if (t.elem) {
                encode_type_sexpr(*t.elem, out, depth + 1);
            } else {
                out.append("void");
            }
            out.push_back(' ');
            out.append(std::to_string(t.array_len));
            out.push_back(')');
            return;
        case TypeKind::TypeParam:
            out.append("(type_param ");
            append_atom_or_string(out, t.name);
            out.push_back(')');
            return;
        case TypeKind::TypeApp:
            out.append("(type_app ");
            append_atom_or_string(out, t.name);
            for (const auto& ta : t.type_args) {
                out.push_back(' ');
                encode_type_sexpr(ta, out, depth + 1);
            }
            out.push_back(')');
            return;
        case TypeKind::Result:
            out.append("(result ");
            if (t.elem) {
                encode_type_sexpr(*t.elem, out, depth + 1);
            } else {
                out.append("void");
            }
            out.push_back(' ');
            if (t.err_type) {
                encode_type_sexpr(*t.err_type, out, depth + 1);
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
        case TypeKind::RwLock:
        case TypeKind::Arc:
        case TypeKind::Vec:
            out.push_back('(');
            out.append(primitive_type_to_string(t.kind));
            out.push_back(' ');
            if (t.elem) {
                encode_type_sexpr(*t.elem, out, depth + 1);
            } else {
                out.append("void");
            }
            out.push_back(')');
            return;
        case TypeKind::FnPtr:
            out.append("(fn_ptr (params");
            for (const auto& pt : t.fn_params) {
                out.push_back(' ');
                encode_type_sexpr(pt, out, depth + 1);
            }
            out.append(") (ret ");
            if (t.elem) {
                encode_type_sexpr(*t.elem, out, depth + 1);
            } else {
                out.append("void");
            }
            out.append(") (effects");
            for (const auto& ename : effects_to_names(t.fn_effects)) {
                out.push_back(' ');
                out.append(ename);
            }
            out.append("))");
            return;
        default:
            out.append("void");
            return;
    }
}

void encode_expr_sexpr_into(const Expr& expr, std::string& out, uint32_t depth = 0) {
    if (depth > kMaxIrDepth) {
        out.append("(...)");
        return;
    }
    auto recurse = [&](const Expr& child) {
        encode_expr_sexpr_into(child, out, depth + 1);
    };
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
                append_escaped_string(out, node.value);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                out.append("(var ");
                out.append(node.name);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                out.push_back('(');
                out.append(sexpr_unary_op_to_string(node.op));
                out.push_back(' ');
                if (node.operand) {
                    recurse(*node.operand);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                out.push_back('(');
                out.append(sexpr_binary_op_to_string(node.op));
                out.push_back(' ');
                if (node.lhs) {
                    recurse(*node.lhs);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(' ');
                if (node.rhs) {
                    recurse(*node.rhs);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                out.append("(call ");
                append_escaped_string(out, node.callee_id);
                if (!node.type_args.empty()) {
                    out.append(" (type_args");
                    for (const auto& ta : node.type_args) {
                        out.push_back(' ');
                        encode_type_sexpr(ta, out);
                    }
                    out.push_back(')');
                }
                for (const auto& arg : node.args) {
                    out.push_back(' ');
                    recurse(arg);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                out.append("(struct_init ");
                append_escaped_string(out, node.type_name);
                if (!node.type_args.empty()) {
                    out.append(" (type_args");
                    for (const auto& ta : node.type_args) {
                        out.push_back(' ');
                        encode_type_sexpr(ta, out);
                    }
                    out.push_back(')');
                }
                for (const auto& fv : node.field_values) {
                    out.push_back(' ');
                    recurse(fv);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                out.append("(field ");
                if (node.base) {
                    recurse(*node.base);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(' ');
                out.append(node.field_name);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                out.append("(enum_init ");
                append_escaped_string(out, node.enum_name);
                out.push_back(' ');
                append_escaped_string(out, node.variant_name);
                if (node.payload) {
                    out.push_back(' ');
                    recurse(*node.payload);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::OkExpr>) {
                out.append("(ok ");
                encode_type_sexpr(node.ok_type, out);
                out.push_back(' ');
                encode_type_sexpr(node.err_type, out);
                out.push_back(' ');
                if (node.value) {
                    recurse(*node.value);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ErrExpr>) {
                out.append("(err ");
                encode_type_sexpr(node.ok_type, out);
                out.push_back(' ');
                encode_type_sexpr(node.err_type, out);
                out.push_back(' ');
                if (node.value) {
                    recurse(*node.value);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                out.append("(slice_len ");
                if (node.slice) {
                    recurse(*node.slice);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                out.append("(slice_index ");
                if (node.slice) {
                    recurse(*node.slice);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(' ');
                if (node.index) {
                    recurse(*node.index);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                out.append("(subslice ");
                if (node.slice) {
                    recurse(*node.slice);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(' ');
                if (node.start) {
                    recurse(*node.start);
                } else {
                    out.append("(i64 0)");
                }
                out.push_back(' ');
                if (node.len) {
                    recurse(*node.len);
                } else {
                    out.append("(i64 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                out.append(node.target_type.kind == TypeKind::U64
                               ? "(slice_load_u64_le "
                               : "(slice_load_u32_le ");
                if (node.slice) {
                    recurse(*node.slice);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(' ');
                if (node.offset) {
                    recurse(*node.offset);
                } else {
                    out.append("(i64 0)");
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
                    recurse(*node.operand);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                out.append("(u32 ");
                out.append(std::to_string(node.value));
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                out.append("(u64 ");
                out.append(std::to_string(node.value));
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                out.append("(f32 ");
                out.append(format_f32_sexpr(node.value));
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                out.append("(f64 ");
                out.append(format_f64_sexpr(node.value));
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                out.append("(cast ");
                encode_type_sexpr(node.target_type, out);
                out.push_back(' ');
                if (node.operand) {
                    recurse(*node.operand);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                out.append("(bitcast ");
                encode_type_sexpr(node.target_type, out);
                out.push_back(' ');
                if (node.operand) {
                    recurse(*node.operand);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                out.append("(box_new ");
                encode_type_sexpr(node.elem_type, out);
                out.push_back(' ');
                if (node.value) {
                    recurse(*node.value);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                out.append("(buf_alloc ");
                encode_type_sexpr(node.elem_type, out);
                out.push_back(' ');
                if (node.len) {
                    recurse(*node.len);
                } else {
                    out.append("(i64 0)");
                }
                if (node.align_bytes > 0) {
                    out.append(" (align ");
                    out.append(std::to_string(node.align_bytes));
                    out.push_back(')');
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                out.append("(stack_buf_zero ");
                encode_type_sexpr(node.elem_type, out);
                out.push_back(' ');
                out.append(std::to_string(node.len));
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                out.append("(arena_create ");
                if (node.cap) {
                    recurse(*node.cap);
                } else {
                    out.append("(i64 0)");
                }
                if (node.align_bytes > 0) {
                    out.append(" (align ");
                    out.append(std::to_string(node.align_bytes));
                    out.push_back(')');
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                out.append("(arena_alloc ");
                out.append(node.var_name);
                out.push_back(' ');
                encode_type_sexpr(node.elem_type, out);
                out.push_back(' ');
                if (node.len) {
                    recurse(*node.len);
                } else {
                    out.append("(i64 0)");
                }
                if (node.align_bytes > 0) {
                    out.append(" (align ");
                    out.append(std::to_string(node.align_bytes));
                    out.push_back(')');
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed>) {
                out.append("(arena_used ");
                if (node.arena) {
                    recurse(*node.arena);
                } else {
                    out.append("(i64 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArenaCap>) {
                out.append("(arena_cap ");
                if (node.arena) {
                    recurse(*node.arena);
                } else {
                    out.append("(i64 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                out.append("(buf_len ");
                if (node.buf) {
                    recurse(*node.buf);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::BufAsSlice>) {
                out.append("(buf_as_slice ");
                out.append(node.var_name);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::BufAsMutSlice>) {
                out.append("(buf_as_mut_slice ");
                out.append(node.var_name);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::MutexNew>) {
                out.append("(mutex_new ");
                encode_type_sexpr(node.elem_type, out);
                out.push_back(' ');
                if (node.init) {
                    recurse(*node.init);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::AtomicNew>) {
                out.append("(atomic_new ");
                encode_type_sexpr(node.elem_type, out);
                out.push_back(' ');
                if (node.init) {
                    recurse(*node.init);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                out.append("(atomic_load ");
                out.append(memory_order_to_string(node.order));
                out.push_back(' ');
                if (node.target) {
                    recurse(*node.target);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                out.append("(atomic_fetch_add ");
                out.append(memory_order_to_string(node.order));
                out.push_back(' ');
                if (node.target) {
                    recurse(*node.target);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(' ');
                if (node.delta) {
                    recurse(*node.delta);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                out.append("(atomic_cas ");
                out.append(memory_order_to_string(node.success_order));
                out.push_back(' ');
                out.append(memory_order_to_string(node.failure_order));
                out.push_back(' ');
                if (node.target) {
                    recurse(*node.target);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(' ');
                if (node.expected) {
                    recurse(*node.expected);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(' ');
                if (node.desired) {
                    recurse(*node.desired);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                out.append("(spawn ");
                append_escaped_string(out, node.callee_id);
                for (const auto& arg : node.args) {
                    out.push_back(' ');
                    recurse(arg);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::Join>) {
                out.append("(join ");
                out.append(node.handle_var);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                out.append("(fn_addr ");
                append_escaped_string(out, node.callee_id);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::FnPtrNull>) {
                out.append("(fn_ptr_null ");
                encode_type_sexpr(node.fn_ptr_type, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                out.append("(fn_ptr_is_null ");
                if (node.operand) {
                    recurse(*node.operand);
                } else {
                    out.append("(i32 0)");
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                out.append("(call_indirect ");
                if (node.callee) {
                    recurse(*node.callee);
                } else {
                    out.append("(i32 0)");
                }
                for (const auto& arg : node.args) {
                    out.push_back(' ');
                    recurse(arg);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::CondVarNew>) {
                out.append("(condvar_new)");
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                out.append("(condvar_wait_timeout ");
                if (node.condvar) recurse(*node.condvar);
                else out.append("(i32 0)");
                out.push_back(' ');
                if (node.mutex) recurse(*node.mutex);
                else out.append("(i32 0)");
                out.push_back(' ');
                if (node.timeout_ns) recurse(*node.timeout_ns);
                else out.append("(i64 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                out.append("(rwlock_new ");
                encode_type_sexpr(node.elem_type, out);
                out.push_back(' ');
                if (node.init) recurse(*node.init);
                else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                out.append("(arc_new ");
                encode_type_sexpr(node.elem_type, out);
                out.push_back(' ');
                if (node.value) recurse(*node.value);
                else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArcClone>) {
                out.append("(arc_clone ");
                if (node.arc) recurse(*node.arc);
                else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                out.append("(arc_deref ");
                if (node.arc) recurse(*node.arc);
                else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArcStrongCount>) {
                out.append("(arc_strong_count ");
                if (node.arc) recurse(*node.arc);
                else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ClockMonotonicNs>) {
                out.append("(clock_monotonic_ns)");
            } else if constexpr (std::is_same_v<T, Expr::ClockRealtimeNs>) {
                out.append("(clock_realtime_ns)");
            } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                out.append("(vec_new ");
                encode_type_sexpr(node.elem_type, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VecLen>) {
                out.append("(vec_len ");
                if (node.vec) recurse(*node.vec); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VecCap>) {
                out.append("(vec_cap ");
                if (node.vec) recurse(*node.vec); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                out.append("(vec_push ");
                if (node.vec) recurse(*node.vec); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.value) recurse(*node.value); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VecPop>) {
                out.append("(vec_pop ");
                if (node.vec) recurse(*node.vec); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VecGet>) {
                out.append("(vec_get ");
                if (node.vec) recurse(*node.vec); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.index) recurse(*node.index); else out.append("(i64 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VecBorrow>) {
                out.append("(vec_borrow ");
                if (node.vec) recurse(*node.vec); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.index) recurse(*node.index); else out.append("(i64 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VecBorrowMut>) {
                out.append("(vec_borrow_mut ");
                if (node.vec) recurse(*node.vec); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.index) recurse(*node.index); else out.append("(i64 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VecRemove>) {
                out.append("(vec_remove ");
                if (node.vec) recurse(*node.vec); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.index) recurse(*node.index); else out.append("(i64 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VecAsSlice>) {
                out.append("(vec_as_slice ");
                if (node.vec) recurse(*node.vec); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VecAsMutSlice>) {
                out.append("(vec_as_mut_slice ");
                if (node.vec) recurse(*node.vec); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                out.append("(arc_new_with_drop ");
                encode_type_sexpr(node.elem_type, out);
                out.push_back(' ');
                if (node.value) recurse(*node.value); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.drop_fn) recurse(*node.drop_fn); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                out.append("(arc_into_raw ");
                if (node.arc) recurse(*node.arc); else out.append("(i32 0)");
                out.push_back(' ');
                append_escaped_string(out, node.tag);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw>) {
                out.append("(arc_from_raw ");
                encode_type_sexpr(node.elem_type, out);
                out.push_back(' ');
                if (node.raw) recurse(*node.raw); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArcBorrowRaw>) {
                out.append("(arc_borrow_raw ");
                encode_type_sexpr(node.elem_type, out);
                out.push_back(' ');
                if (node.raw) recurse(*node.raw); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::ArcCloneRaw>) {
                out.append("(arc_clone_raw ");
                encode_type_sexpr(node.elem_type, out);
                out.push_back(' ');
                if (node.raw) recurse(*node.raw); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                out.append("(atomic_fetch_sub ");
                out.append(memory_order_to_string(node.order));
                out.push_back(' ');
                if (node.target) recurse(*node.target); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.delta) recurse(*node.delta); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                out.append("(atomic_swap ");
                out.append(memory_order_to_string(node.order));
                out.push_back(' ');
                if (node.target) recurse(*node.target); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.value) recurse(*node.value); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::HandleNull>) {
                out.append("(handle_null ");
                append_escaped_string(out, node.tag);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                out.append("(handle_is_null ");
                if (node.operand) recurse(*node.operand); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice>) {
                out.append("(raw_ptr_as_slice ");
                if (node.ptr) recurse(*node.ptr); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.len) recurse(*node.len); else out.append("(i64 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                out.append("(raw_ptr_as_mut_slice ");
                if (node.ptr) recurse(*node.ptr); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.len) recurse(*node.len); else out.append("(i64 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                out.append("(slice_as_raw_ptr ");
                if (node.slice) recurse(*node.slice); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::OsErrnoGet>) {
                out.append("(os_errno_get)");
            } else if constexpr (std::is_same_v<T, Expr::CpuCount>) {
                out.append("(cpu_count)");
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                out.append("(aligned_alloc_bytes ");
                if (node.align) recurse(*node.align); else out.append("(u64 8)");
                out.push_back(' ');
                if (node.size) recurse(*node.size); else out.append("(u64 1)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                out.append("(strz_as_slice ");
                if (node.operand) recurse(*node.operand); else out.append("(str_z \"\")");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp>) {
                out.append("(slice_cmp ");
                if (node.a) recurse(*node.a); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.b) recurse(*node.b); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SliceEq>) {
                out.append("(slice_eq ");
                if (node.a) recurse(*node.a); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.b) recurse(*node.b); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                out.append("(slice_find_byte ");
                if (node.slice) recurse(*node.slice); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.needle) recurse(*node.needle); else out.append("(cast u8 (i32 0))");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                out.append("(vec_reserve ");
                if (node.vec) recurse(*node.vec); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.additional) recurse(*node.additional); else out.append("(i64 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                out.append("(vec_extend_slice ");
                if (node.vec) recurse(*node.vec); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.src) recurse(*node.src); else out.append("(i32 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe>) {
                out.append(node.target_type.kind == TypeKind::U64
                               ? "(slice_load_u64_be "
                               : "(slice_load_u32_be ");
                if (node.slice) recurse(*node.slice); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.offset) recurse(*node.offset); else out.append("(i64 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadU16>) {
                out.append(node.big_endian ? "(slice_load_u16_be " : "(slice_load_u16_le ");
                if (node.slice) recurse(*node.slice); else out.append("(i32 0)");
                out.push_back(' ');
                if (node.offset) recurse(*node.offset); else out.append("(i64 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::VarAddrMut>) {
                out.append("(var_addr_mut ");
                out.append(node.var_name);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                out.append("(raw_ptr_offset ");
                if (node.ptr) recurse(*node.ptr); else out.append("(handle_null \"raw_ptr\")");
                out.push_back(' ');
                if (node.byte_offset) recurse(*node.byte_offset); else out.append("(i64 0)");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                out.append("(raw_ptr_load_ptr ");
                if (node.ptr) recurse(*node.ptr); else out.append("(handle_null \"raw_ptr\")");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                out.append(node.value_type.kind == TypeKind::U64
                               ? "(raw_ptr_load_u64 "
                               : "(raw_ptr_load_u32 ");
                if (node.ptr) recurse(*node.ptr); else out.append("(handle_null \"raw_ptr\")");
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                out.append("(sizeof_type ");
                encode_type_sexpr(node.target_type, out);
                out.push_back(')');
            }
        },
        expr.node);
}

void encode_expr_sexpr(const Expr& expr, std::string& out) {
    encode_expr_sexpr_into(expr, out, 0);
}

void encode_stmt_sexpr(const Stmt& stmt, size_t indent, std::string& out) {
    append_indent(out, indent);
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Stmt::Let>) {
                out.append("(let ");
                out.append(node.name);
                out.push_back(' ');
                encode_type_sexpr(node.type, out);
                if (node.init.has_value()) {
                    out.push_back(' ');
                    encode_expr_sexpr(*node.init, out);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                out.append("(set ");
                out.append(node.name);
                out.push_back(' ');
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::If>) {
                out.append("(if ");
                encode_expr_sexpr(node.cond, out);
                out.push_back('\n');
                append_indent(out, indent + 2);
                out.append("(then");
                for (const auto& s : node.then_body) {
                    out.push_back('\n');
                    encode_stmt_sexpr(s, indent + 4, out);
                }
                out.push_back(')');
                if (!node.else_body.empty()) {
                    out.push_back('\n');
                    append_indent(out, indent + 2);
                    out.append("(else");
                    for (const auto& s : node.else_body) {
                        out.push_back('\n');
                        encode_stmt_sexpr(s, indent + 4, out);
                    }
                    out.push_back(')');
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::While>) {
                out.append("(while ");
                encode_expr_sexpr(node.cond, out);
                if (!node.invariants.empty()) {
                    out.push_back('\n');
                    append_indent(out, indent + 2);
                    out.append("(invariant");
                    for (const auto& inv : node.invariants) {
                        out.push_back(' ');
                        encode_expr_sexpr(inv, out);
                    }
                    out.push_back(')');
                }
                if (node.decreases.has_value()) {
                    out.push_back('\n');
                    append_indent(out, indent + 2);
                    out.append("(decreases ");
                    encode_expr_sexpr(*node.decreases, out);
                    out.push_back(')');
                }
                out.push_back('\n');
                append_indent(out, indent + 2);
                out.append("(body");
                for (const auto& s : node.body) {
                    out.push_back('\n');
                    encode_stmt_sexpr(s, indent + 4, out);
                }
                out.append("))");
            } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                out.append("(ret");
                if (node.value.has_value()) {
                    out.push_back(' ');
                    encode_expr_sexpr(*node.value, out);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                out.append("(expr ");
                encode_expr_sexpr(node.expr, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                out.append("(field_set ");
                out.append(node.var_name);
                out.push_back(' ');
                out.append(node.field_name);
                out.push_back(' ');
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                out.append("(deref_set ");
                out.append(node.var_name);
                out.push_back(' ');
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                out.append("(match ");
                encode_expr_sexpr(node.scrutinee, out);
                for (const auto& arm : node.arms) {
                    out.push_back('\n');
                    append_indent(out, indent + 2);
                    out.append("(arm ");
                    append_escaped_string(out, arm.variant_name);
                    if (arm.bind_name.has_value()) {
                        out.push_back(' ');
                        out.append(*arm.bind_name);
                    }
                    for (const auto& s : arm.body) {
                        out.push_back('\n');
                        encode_stmt_sexpr(s, indent + 4, out);
                    }
                    out.push_back(')');
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                out.append("(slice_set ");
                out.append(node.var_name);
                out.push_back(' ');
                encode_expr_sexpr(node.index, out);
                out.push_back(' ');
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                out.append("(slice_copy ");
                encode_expr_sexpr(node.dst, out);
                out.push_back(' ');
                encode_expr_sexpr(node.dst_ofs, out);
                out.push_back(' ');
                encode_expr_sexpr(node.src, out);
                out.push_back(' ');
                encode_expr_sexpr(node.src_ofs, out);
                out.push_back(' ');
                encode_expr_sexpr(node.len, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                out.append(node.value_type.kind == TypeKind::U64
                               ? "(slice_store_u64_le "
                               : "(slice_store_u32_le ");
                out.append(node.var_name);
                out.push_back(' ');
                encode_expr_sexpr(node.offset, out);
                out.push_back(' ');
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                out.append("(atomic_store ");
                out.append(memory_order_to_string(node.order));
                out.push_back(' ');
                encode_expr_sexpr(node.target, out);
                out.push_back(' ');
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                out.append("(with_lock ");
                encode_expr_sexpr(node.mutex_expr, out);
                out.push_back(' ');
                out.append(node.guard_name);
                for (const auto& s : node.body) {
                    out.push_back('\n');
                    encode_stmt_sexpr(s, indent + 2, out);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::ArenaReset>) {
                out.append("(arena_reset ");
                out.append(node.var_name);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                out.append("(condvar_wait ");
                encode_expr_sexpr(node.condvar, out);
                out.push_back(' ');
                encode_expr_sexpr(node.mutex, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                out.append(node.all ? "(condvar_notify_all " : "(condvar_notify_one ");
                encode_expr_sexpr(node.condvar, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::WithReadLock>) {
                out.append("(with_read_lock ");
                encode_expr_sexpr(node.rwlock_expr, out);
                out.push_back(' ');
                out.append(node.guard_name);
                for (const auto& s : node.body) {
                    out.push_back('\n');
                    encode_stmt_sexpr(s, indent + 2, out);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::WithWriteLock>) {
                out.append("(with_write_lock ");
                encode_expr_sexpr(node.rwlock_expr, out);
                out.push_back(' ');
                out.append(node.guard_name);
                for (const auto& s : node.body) {
                    out.push_back('\n');
                    encode_stmt_sexpr(s, indent + 2, out);
                }
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                out.append("(vec_set ");
                encode_expr_sexpr(node.vec, out);
                out.push_back(' ');
                encode_expr_sexpr(node.index, out);
                out.push_back(' ');
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                out.append("(vec_clear ");
                encode_expr_sexpr(node.vec, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                out.append("(os_errno_set ");
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::ThreadYield>) {
                out.append("(thread_yield)");
            } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                out.append("(aligned_free_bytes ");
                encode_expr_sexpr(node.ptr, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                out.append("(slice_fill ");
                encode_expr_sexpr(node.dst, out);
                out.push_back(' ');
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                out.append("(vec_truncate ");
                encode_expr_sexpr(node.vec, out);
                out.push_back(' ');
                encode_expr_sexpr(node.new_len, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe>) {
                out.append(node.value_type.kind == TypeKind::U64
                               ? "(slice_store_u64_be "
                               : "(slice_store_u32_be ");
                out.append(node.var_name);
                out.push_back(' ');
                encode_expr_sexpr(node.offset, out);
                out.push_back(' ');
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreU16>) {
                out.append(node.big_endian ? "(slice_store_u16_be " : "(slice_store_u16_le ");
                out.append(node.var_name);
                out.push_back(' ');
                encode_expr_sexpr(node.offset, out);
                out.push_back(' ');
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                out.append("(thread_sleep_ns ");
                encode_expr_sexpr(node.ns, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr>) {
                out.append("(raw_ptr_store_ptr ");
                encode_expr_sexpr(node.ptr, out);
                out.push_back(' ');
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            } else if constexpr (std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                out.append(node.value_type.kind == TypeKind::U64
                               ? "(raw_ptr_store_u64 "
                               : "(raw_ptr_store_u32 ");
                encode_expr_sexpr(node.ptr, out);
                out.push_back(' ');
                encode_expr_sexpr(node.value, out);
                out.push_back(')');
            }
        },
        stmt.node);
}

void encode_params_sexpr(const std::vector<ParamDecl>& params, std::string& out) {
    out.append("(params");
    for (const auto& p : params) {
        out.append(" (");
        out.append(p.name);
        out.push_back(' ');
        encode_type_sexpr(p.type, out);
        if (p.secret) {
            out.append(" (secret true)");
        }
        out.push_back(')');
    }
    out.push_back(')');
}

void encode_effects_sexpr(uint32_t effects, std::string& out) {
    out.append("(effects");
    for (const auto& name : effects_to_names(effects)) {
        out.push_back(' ');
        out.append(name);
    }
    out.push_back(')');
}

// ============================================================================
// Recursive-Descent S-Expression Reader
// ============================================================================

struct SExpr {
    enum class Kind : uint8_t { Atom, String, List };
    Kind kind = Kind::Atom;
    std::string text;
    std::vector<SExpr> items;
    size_t line = 1;
    size_t col = 1;
};

class SExprParser {
public:
    explicit SExprParser(std::string_view input) : input_(input) {}

    bool parse_single(SExpr& out, std::vector<RepairDiagnostic>& diags) {
        skip_ws_and_comments();
        if (eof()) {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError,
                "EmptySExpr",
                "$",
                "Empty S-expression input",
                "(module ...)"));
            return false;
        }
        if (!parse_node(out, 0, diags)) {
            return false;
        }
        skip_ws_and_comments();
        if (!eof()) {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError,
                "TrailingTokens",
                "$",
                "Unexpected trailing tokens at line " + std::to_string(line_) +
                    ", col " + std::to_string(col_)));
            return false;
        }
        return true;
    }

private:
    bool eof() const noexcept { return pos_ >= input_.size(); }

    char peek() const noexcept { return input_[pos_]; }

    char advance() noexcept {
        const char c = input_[pos_++];
        if (c == '\n') {
            ++line_;
            col_ = 1;
        } else {
            ++col_;
        }
        return c;
    }

    void skip_ws_and_comments() noexcept {
        while (!eof()) {
            const char c = peek();
            if (is_ws(c)) {
                advance();
            } else if (c == ';') {
                while (!eof() && peek() != '\n') {
                    advance();
                }
            } else {
                break;
            }
        }
    }

    bool parse_node(SExpr& out, uint32_t raw_depth, std::vector<RepairDiagnostic>& diags) {
        skip_ws_and_comments();
        if (eof()) {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError,
                "UnexpectedEof",
                "$",
                "Unexpected end of input while parsing S-expression"));
            return false;
        }
        const size_t start_line = line_;
        const size_t start_col = col_;
        const char c = peek();
        if (c == '(') {
            if (raw_depth > kMaxIrDepth * 3 + 32) {
                diags.push_back(make_diag(
                    ErrorCode::DepthLimitExceeded,
                    "DepthLimitExceeded",
                    "$",
                    "S-expression list nesting depth exceeds maximum allowed limit (" +
                        std::to_string(kMaxIrDepth) + ")",
                    "<= " + std::to_string(kMaxIrDepth),
                    std::to_string(raw_depth)));
                return false;
            }
            advance();  // '('
            out.kind = SExpr::Kind::List;
            out.line = start_line;
            out.col = start_col;
            out.items.clear();
            while (true) {
                skip_ws_and_comments();
                if (eof()) {
                    diags.push_back(make_diag(
                        ErrorCode::WireDecodeError,
                        "UnterminatedList",
                        "$",
                        "Unterminated list starting at line " + std::to_string(start_line) +
                            ", col " + std::to_string(start_col),
                        ")"));
                    return false;
                }
                if (peek() == ')') {
                    advance();
                    return true;
                }
                SExpr child;
                if (!parse_node(child, raw_depth + 1, diags)) {
                    return false;
                }
                out.items.push_back(std::move(child));
            }
        }
        if (c == ')') {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError,
                "UnexpectedCloseParen",
                "$",
                "Unexpected ')' at line " + std::to_string(start_line) +
                    ", col " + std::to_string(start_col)));
            return false;
        }
        if (c == '"') {
            return parse_string(out, diags);
        }
        return parse_atom(out);
    }

    bool parse_string(SExpr& out, std::vector<RepairDiagnostic>& diags) {
        const size_t start_line = line_;
        const size_t start_col = col_;
        advance();  // opening '"'
        out.kind = SExpr::Kind::String;
        out.line = start_line;
        out.col = start_col;
        out.text.clear();

        while (!eof()) {
            const char c = advance();
            if (c == '"') {
                return true;
            }
            if (c == '\\') {
                if (eof()) {
                    diags.push_back(make_diag(
                        ErrorCode::WireDecodeError,
                        "UnterminatedString",
                        "$",
                        "Unterminated escape in string starting at line " +
                            std::to_string(start_line)));
                    return false;
                }
                const char esc = advance();
                switch (esc) {
                    case '"':  out.text.push_back('"'); break;
                    case '\\': out.text.push_back('\\'); break;
                    case 'n':  out.text.push_back('\n'); break;
                    case 't':  out.text.push_back('\t'); break;
                    case 'r':  out.text.push_back('\r'); break;
                    case '0':  out.text.push_back('\0'); break;
                    default:
                        diags.push_back(make_diag(
                            ErrorCode::WireDecodeError,
                            "InvalidStringEscape",
                            "$",
                            std::string("Invalid string escape '\\") + esc + "' at line " +
                                std::to_string(line_),
                            R"(\" \\ \n \t \r \0)",
                            std::string("\\") + esc));
                        return false;
                }
            } else {
                out.text.push_back(c);
            }
        }
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "UnterminatedString",
            "$",
            "Unterminated string literal starting at line " + std::to_string(start_line) +
                ", col " + std::to_string(start_col),
            "\""));
        return false;
    }

    bool parse_atom(SExpr& out) {
        out.kind = SExpr::Kind::Atom;
        out.line = line_;
        out.col = col_;
        out.text.clear();
        while (!eof()) {
            const char c = peek();
            if (is_ws(c) || c == '(' || c == ')' || c == '"' || c == ';') {
                break;
            }
            out.text.push_back(advance());
        }
        return true;
    }

    std::string_view input_;
    size_t pos_ = 0;
    size_t line_ = 1;
    size_t col_ = 1;
};

// ============================================================================
// Semantic S-Expression Decoder -> TelosModule
// ============================================================================

bool expect_atom(const SExpr& node,
                 const std::string& path,
                 std::string& out,
                 std::vector<RepairDiagnostic>& diags) {
    if (node.kind != SExpr::Kind::Atom) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "ExpectedAtom",
            path,
            "Expected identifier/atom at line " + std::to_string(node.line),
            "atom"));
        return false;
    }
    out = node.text;
    return true;
}

bool expect_string(const SExpr& node,
                   const std::string& path,
                   std::string& out,
                   std::vector<RepairDiagnostic>& diags) {
    if (node.kind != SExpr::Kind::String) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "ExpectedString",
            path,
            "Expected quoted string at line " + std::to_string(node.line),
            "string"));
        return false;
    }
    out = node.text;
    return true;
}

bool expect_atom_or_string(const SExpr& node,
                           const std::string& path,
                           std::string& out,
                           std::vector<RepairDiagnostic>& diags) {
    if (node.kind != SExpr::Kind::Atom && node.kind != SExpr::Kind::String) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "ExpectedAtomOrString",
            path,
            "Expected identifier atom or quoted string at line " + std::to_string(node.line),
            "atom | string"));
        return false;
    }
    out = node.text;
    return true;
}

bool expect_u64(const SExpr& node,
                const std::string& path,
                uint64_t& out,
                std::vector<RepairDiagnostic>& diags) {
    if (node.kind != SExpr::Kind::Atom || node.text.empty()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", path,
            "Expected non-negative integer atom at line " + std::to_string(node.line), "u64"));
        return false;
    }
    uint64_t val = 0;
    const auto [ptr, ec] =
        std::from_chars(node.text.data(), node.text.data() + node.text.size(), val);
    if (ec != std::errc{} || ptr != node.text.data() + node.text.size()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", path,
            "Invalid non-negative integer '" + node.text + "' at line " + std::to_string(node.line),
            "u64", node.text));
        return false;
    }
    out = val;
    return true;
}

bool expect_bool(const SExpr& node,
                 const std::string& path,
                 bool& out,
                 std::vector<RepairDiagnostic>& diags) {
    if (node.kind == SExpr::Kind::Atom && (node.text == "true" || node.text == "false")) {
        out = (node.text == "true");
        return true;
    }
    diags.push_back(make_diag(
        ErrorCode::AttrTypeMismatch, "TypeMismatch", path,
        "Expected boolean atom 'true' or 'false' at line " + std::to_string(node.line),
        "true | false", node.text));
    return false;
}

bool decode_type_sexpr(const SExpr& node,
                       const std::string& path,
                       TelosType& out,
                       std::vector<RepairDiagnostic>& diags,
                       uint32_t type_depth = 0) {
    if (type_depth > kMaxTypeDepth) {
        diags.push_back(make_diag(
            ErrorCode::DepthLimitExceeded,
            "DepthLimitExceeded",
            path,
            "Type nesting depth exceeds kMaxTypeDepth (" + std::to_string(kMaxTypeDepth) + ")",
            "<= " + std::to_string(kMaxTypeDepth),
            std::to_string(type_depth)));
        return false;
    }
    if (node.kind == SExpr::Kind::Atom) {
        const auto parsed = string_to_type(node.text);
        if (!parsed.has_value() || !is_primitive_kind(parsed->kind)) {
            diags.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "UnknownType",
                path,
                "Unknown TelosType '" + node.text + "' at line " + std::to_string(node.line),
                "valid TelosType",
                node.text,
                kTypeVocab));
            return false;
        }
        out = *parsed;
        return true;
    }
    if (node.kind != SExpr::Kind::List || node.items.empty() ||
        node.items[0].kind != SExpr::Kind::Atom) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "InvalidTypeForm",
            path,
            "TelosType must be a primitive atom or compound type list at line " +
                std::to_string(node.line),
            "primitive type atom or (<kind> ...)"));
        return false;
    }
    const std::string& head = node.items[0].text;
    if (head == "struct" || head == "enum" || head == "handle" || head == "linear_handle") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " \"<name>\") expects exactly 1 string argument",
                "1", std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string name;
        if (!expect_string(node.items[1], path + ".name", name, diags)) {
            return false;
        }
        if ((head == "struct" || head == "enum") &&
            !check_qualified_name_format(name, path + ".name", diags)) {
            return false;
        }
        if (head == "struct") {
            out = TelosType::make_struct(std::move(name));
        } else if (head == "enum") {
            out = TelosType::make_enum(std::move(name));
        } else if (head == "linear_handle") {
            out = TelosType::make_linear_handle(std::move(name));
        } else {
            out = TelosType::make_handle(std::move(name));
        }
        return true;
    }
    if (head == "stack_buf") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(stack_buf <elem_type> <len>) expects 2 arguments",
                "2", std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType elem;
        uint64_t len = 0;
        bool ok = decode_type_sexpr(node.items[1], path + ".elem", elem, diags, type_depth + 1);
        ok = expect_u64(node.items[2], path + ".len", len, diags) && ok;
        if (!ok) return false;
        out = TelosType::make_stack_buf(std::move(elem), len);
        return true;
    }
    if (head == "type_param") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(type_param <T>) expects exactly 1 type parameter name",
                "1", std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string name;
        if (!expect_atom_or_string(node.items[1], path + ".name", name, diags)) {
            return false;
        }
        out = TelosType::make_type_param(std::move(name));
        return true;
    }
    if (head == "type_app") {
        if (node.items.size() < 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(type_app <Name> <type>+) expects a name and at least 1 type argument",
                ">= 2", std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string name;
        if (!expect_atom_or_string(node.items[1], path + ".name", name, diags)) {
            return false;
        }
        if (!check_qualified_name_format(name, path + ".name", diags)) {
            return false;
        }
        std::vector<TelosType> targs;
        targs.reserve(node.items.size() - 2);
        bool ok = true;
        for (size_t i = 2; i < node.items.size(); ++i) {
            TelosType ta;
            if (decode_type_sexpr(node.items[i],
                                  path + ".type_args[" + std::to_string(i - 2) + "]",
                                  ta,
                                  diags,
                                  type_depth + 1)) {
                targs.push_back(std::move(ta));
            } else {
                ok = false;
            }
        }
        if (!ok) return false;
        out = TelosType::make_type_app(std::move(name), std::move(targs));
        return true;
    }
    if (head == "slice" || head == "own" || head == "ref" || head == "mut_ref" ||
        head == "mut_slice" || head == "box" || head == "buf" || head == "mutex" ||
        head == "atomic" || head == "thread_handle" || head == "rwlock" || head == "arc" ||
        head == "vec") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <type>) expects exactly 1 type argument",
                "1", std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType elem;
        if (!decode_type_sexpr(node.items[1], path + ".elem", elem, diags, type_depth + 1)) {
            return false;
        }
        if (head == "slice") {
            out = TelosType::make_slice(std::move(elem));
        } else if (head == "own") {
            out = TelosType::make_own(std::move(elem));
        } else if (head == "ref") {
            out = TelosType::make_ref(std::move(elem));
        } else if (head == "mut_ref") {
            out = TelosType::make_mut_ref(std::move(elem));
        } else if (head == "mut_slice") {
            out = TelosType::make_mut_slice(std::move(elem));
        } else if (head == "box") {
            out = TelosType::make_box(std::move(elem));
        } else if (head == "buf") {
            out = TelosType::make_buf(std::move(elem));
        } else if (head == "mutex") {
            out = TelosType::make_mutex(std::move(elem));
        } else if (head == "atomic") {
            out = TelosType::make_atomic(std::move(elem));
        } else if (head == "rwlock") {
            out = TelosType::make_rwlock(std::move(elem));
        } else if (head == "arc") {
            out = TelosType::make_arc(std::move(elem));
        } else if (head == "vec") {
            out = TelosType::make_vec(std::move(elem));
        } else {
            out = TelosType::make_thread_handle(std::move(elem));
        }
        return true;
    }
    if (head == "fn_ptr") {
        std::vector<TelosType> fparams;
        TelosType fret{TypeKind::Void};
        uint32_t feffects = EffectBits::Pure;
        bool ok = true;
        for (size_t i = 1; i < node.items.size(); ++i) {
            const auto& cl = node.items[i];
            if (cl.kind != SExpr::Kind::List || cl.items.empty() ||
                cl.items[0].kind != SExpr::Kind::Atom) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidFnPtrClause", path,
                    "(fn_ptr ...) clauses must be (params ...), (ret <type>), or (effects ...)"));
                ok = false;
                continue;
            }
            const std::string& ch = cl.items[0].text;
            if (ch == "params") {
                for (size_t j = 1; j < cl.items.size(); ++j) {
                    TelosType pt;
                    if (decode_type_sexpr(cl.items[j],
                                          path + ".params[" + std::to_string(j - 1) + "]",
                                          pt, diags, type_depth + 1)) {
                        fparams.push_back(std::move(pt));
                    } else {
                        ok = false;
                    }
                }
            } else if (ch == "ret") {
                if (cl.items.size() != 2) {
                    diags.push_back(make_diag(
                        ErrorCode::ArityMismatch, "ArityMismatch", path + ".ret",
                        "(ret <type>) in fn_ptr expects 1 type", "1",
                        std::to_string(cl.items.size() - 1)));
                    ok = false;
                } else {
                    ok = decode_type_sexpr(cl.items[1], path + ".ret", fret, diags, type_depth + 1) && ok;
                }
            } else if (ch == "effects") {
                uint32_t mask = EffectBits::Pure;
                for (size_t j = 1; j < cl.items.size(); ++j) {
                    std::string ename;
                    if (!expect_atom(cl.items[j], path + ".effects", ename, diags)) {
                        ok = false;
                        continue;
                    }
                    const auto bit = name_to_effect_bit(ename);
                    if (!bit.has_value()) {
                        diags.push_back(make_diag(
                            ErrorCode::EnumConstraintViolation, "UnknownEffect", path + ".effects",
                            "Unknown effect '" + ename + "' in fn_ptr", "valid effect", ename));
                        ok = false;
                    } else {
                        mask |= *bit;
                    }
                }
                feffects = mask;
            } else {
                diags.push_back(make_diag(
                    ErrorCode::UnknownOp, "UnknownFnPtrClause", path,
                    "Unknown clause '" + ch + "' in fn_ptr type", "params | ret | effects", ch));
                ok = false;
            }
        }
        if (!ok) return false;
        out = TelosType::make_fn_ptr(std::move(fparams), std::move(fret), feffects);
        return true;
    }
    if (head == "result") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(result <ok_type> <err_type>) expects exactly 2 type arguments",
                "2", std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType ok_t;
        TelosType err_t;
        bool ok = decode_type_sexpr(node.items[1], path + ".ok", ok_t, diags, type_depth + 1);
        ok = decode_type_sexpr(node.items[2], path + ".err", err_t, diags, type_depth + 1) && ok;
        if (!ok) return false;
        out = TelosType::make_result(std::move(ok_t), std::move(err_t));
        return true;
    }
    diags.push_back(make_diag(
        ErrorCode::EnumConstraintViolation,
        "UnknownType",
        path,
        "Unknown compound TelosType '" + head + "' at line " + std::to_string(node.line),
        "struct | enum | result | slice | own | ref | mut_ref | handle | mut_slice | box | buf | mutex | atomic | thread_handle | type_param | type_app",
        head,
        kTypeVocab));
    return false;
}

bool decode_type_params_clause(const SExpr& clause,
                               const std::string& path,
                               std::vector<std::string>& out,
                               std::vector<RepairDiagnostic>& diags) {
    if (clause.kind != SExpr::Kind::List || clause.items.size() < 2 ||
        clause.items[0].kind != SExpr::Kind::Atom || clause.items[0].text != "type_params") {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError, "InvalidClause", path + ".type_params",
            "(type_params <T>...) expects at least 1 type parameter name", "(type_params <T>...)"));
        return false;
    }
    bool ok = true;
    out.reserve(clause.items.size() - 1);
    for (size_t i = 1; i < clause.items.size(); ++i) {
        std::string tp;
        if (expect_atom_or_string(clause.items[i],
                                  path + ".type_params[" + std::to_string(i - 1) + "]",
                                  tp, diags)) {
            out.push_back(std::move(tp));
        } else {
            ok = false;
        }
    }
    return ok;
}

bool decode_type_args_clause(const SExpr& clause,
                             const std::string& path,
                             std::vector<TelosType>& out,
                             std::vector<RepairDiagnostic>& diags) {
    if (clause.kind != SExpr::Kind::List || clause.items.size() < 2 ||
        clause.items[0].kind != SExpr::Kind::Atom || clause.items[0].text != "type_args") {
        diags.push_back(make_diag(
            ErrorCode::ArityMismatch, "ArityMismatch", path + ".type_args",
            "(type_args <type>+) expects at least 1 type argument", ">= 1", "0"));
        return false;
    }
    bool ok = true;
    out.reserve(clause.items.size() - 1);
    for (size_t i = 1; i < clause.items.size(); ++i) {
        TelosType ta;
        if (decode_type_sexpr(clause.items[i],
                              path + ".type_args[" + std::to_string(i - 1) + "]",
                              ta, diags, 0)) {
            out.push_back(std::move(ta));
        } else {
            ok = false;
        }
    }
    return ok;
}

bool expect_memory_order(const SExpr& node,
                         const std::string& path,
                         MemoryOrder& out,
                         std::vector<RepairDiagnostic>& diags) {
    std::string atom;
    if (!expect_atom(node, path, atom, diags)) return false;
    const auto parsed = string_to_memory_order(atom);
    if (!parsed.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::EnumConstraintViolation,
            "InvalidMemoryOrder",
            path,
            "Unknown memory order '" + atom + "' at line " + std::to_string(node.line),
            "relaxed | acquire | release | acq_rel | seq_cst",
            atom,
            kMemoryOrderVocab));
        return false;
    }
    out = *parsed;
    return true;
}

bool decode_vis_clause(const SExpr& clause,
                       const std::string& path,
                       Visibility& out,
                       std::vector<RepairDiagnostic>& diags) {
    if (clause.kind != SExpr::Kind::List || clause.items.size() != 2 ||
        clause.items[0].kind != SExpr::Kind::Atom || clause.items[0].text != "vis") {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError, "InvalidClause", path + ".visibility",
            "(vis public|private) expects exactly 1 visibility atom", "(vis public|private)"));
        return false;
    }
    std::string atom;
    if (!expect_atom(clause.items[1], path + ".visibility", atom, diags)) {
        return false;
    }
    const auto parsed = string_to_visibility(atom);
    if (!parsed.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::EnumConstraintViolation, "UnknownVisibility", path + ".visibility",
            "Unknown visibility '" + atom + "'", "private | public", atom, kVisibilityVocab));
        return false;
    }
    out = *parsed;
    return true;
}

bool decode_import_sexpr(const SExpr& node,
                         const std::string& path,
                         ImportDecl& out,
                         std::vector<RepairDiagnostic>& diags) {
    if (node.items.size() < 2) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".module_name",
            "(import \"<module>\" [(as \"<alias>\")] [(symbols \"<sym>\"...)]) requires module name string",
            "string"));
        return false;
    }
    bool ok = expect_string(node.items[1], path + ".module_name", out.module_name, diags);
    bool seen_as = false;
    bool seen_symbols = false;
    static constexpr std::array<std::string_view, 2> kImportClauseVocab = {{"as", "symbols"}};
    for (size_t i = 2; i < node.items.size(); ++i) {
        const auto& clause = node.items[i];
        if (clause.kind != SExpr::Kind::List || clause.items.empty() ||
            clause.items[0].kind != SExpr::Kind::Atom) {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError, "InvalidClause", path,
                "Import clause must be (as \"<alias>\") or (symbols \"<sym>\"...)"));
            ok = false;
            continue;
        }
        const std::string& cname = clause.items[0].text;
        if (cname == "as") {
            if (seen_as || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".alias",
                    "(as \"<alias>\") must appear at most once with 1 string argument"));
                ok = false;
            } else {
                seen_as = true;
                ok = expect_string(clause.items[1], path + ".alias", out.alias, diags) && ok;
            }
        } else if (cname == "symbols") {
            if (seen_symbols) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".symbols",
                    "Duplicate (symbols ...) clause in import"));
                ok = false;
            } else {
                seen_symbols = true;
                out.symbols.reserve(clause.items.size() - 1);
                for (size_t j = 1; j < clause.items.size(); ++j) {
                    std::string sym;
                    if (expect_string(clause.items[j],
                                      path + ".symbols[" + std::to_string(j - 1) + "]",
                                      sym, diags)) {
                        out.symbols.push_back(std::move(sym));
                    } else {
                        ok = false;
                    }
                }
            }
        } else {
            diags.push_back(make_diag(
                ErrorCode::UnknownOp, "UnknownClause", path,
                "Unknown import clause '" + cname + "'", "as | symbols", cname, kImportClauseVocab));
            ok = false;
        }
    }
    return ok;
}

bool decode_expr_sexpr(const SExpr& node,
                       const std::string& path,
                       uint32_t depth,
                       Expr& out,
                       std::vector<RepairDiagnostic>& diags);

bool decode_struct_sexpr(const SExpr& node,
                         const std::string& path,
                         StructDecl& out,
                         std::vector<RepairDiagnostic>& diags) {
    if (node.items.size() < 2) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".name",
            "(struct \"<name>\" [(vis public|private)] (field ...)...) requires struct name string", "string"));
        return false;
    }
    bool ok = expect_string(node.items[1], path + ".name", out.name, diags);
    bool seen_vis = false;
    bool seen_type_params = false;
    bool seen_align = false;
    bool seen_linear = false;
    bool seen_repr = false;
    out.fields.reserve(node.items.size() - 2);
    for (size_t i = 2; i < node.items.size(); ++i) {
        const auto& f = node.items[i];
        if (f.kind == SExpr::Kind::List && !f.items.empty() &&
            f.items[0].kind == SExpr::Kind::Atom && f.items[0].text == "vis") {
            if (seen_vis) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".visibility",
                    "Duplicate (vis ...) clause in struct"));
                ok = false;
            } else {
                seen_vis = true;
                ok = decode_vis_clause(f, path, out.visibility, diags) && ok;
            }
            continue;
        }
        if (f.kind == SExpr::Kind::List && !f.items.empty() &&
            f.items[0].kind == SExpr::Kind::Atom && f.items[0].text == "type_params") {
            if (seen_type_params) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".type_params",
                    "Duplicate (type_params ...) clause in struct"));
                ok = false;
            } else {
                seen_type_params = true;
                ok = decode_type_params_clause(f, path, out.type_params, diags) && ok;
            }
            continue;
        }
        if (f.kind == SExpr::Kind::List && !f.items.empty() &&
            f.items[0].kind == SExpr::Kind::Atom && f.items[0].text == "align") {
            if (seen_align) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".align",
                    "Duplicate (align ...) clause in struct"));
                ok = false;
            } else if (f.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::ArityMismatch, "ArityMismatch", path + ".align",
                    "(align <u32>) expects 1 integer argument", "1",
                    std::to_string(f.items.size() - 1)));
                ok = false;
            } else {
                seen_align = true;
                uint64_t av = 0;
                if (expect_u64(f.items[1], path + ".align", av, diags) && av <= UINT32_MAX) {
                    out.align_bytes = static_cast<uint32_t>(av);
                } else {
                    ok = false;
                }
            }
            continue;
        }
        if (f.kind == SExpr::Kind::List && !f.items.empty() &&
            f.items[0].kind == SExpr::Kind::Atom && f.items[0].text == "linear") {
            if (seen_linear) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".linear",
                    "Duplicate (linear ...) clause in struct"));
                ok = false;
            } else if (f.items.size() == 1) {
                seen_linear = true;
                out.is_linear = true;
            } else if (f.items.size() == 2) {
                seen_linear = true;
                ok = expect_bool(f.items[1], path + ".linear", out.is_linear, diags) && ok;
            } else {
                diags.push_back(make_diag(
                    ErrorCode::ArityMismatch, "ArityMismatch", path + ".linear",
                    "(linear [true|false]) expects 0 or 1 bool argument", "0 or 1",
                    std::to_string(f.items.size() - 1)));
                ok = false;
            }
            continue;
        }
        if (f.kind == SExpr::Kind::List && !f.items.empty() &&
            f.items[0].kind == SExpr::Kind::Atom && f.items[0].text == "repr") {
            if (seen_repr) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".repr",
                    "Duplicate (repr ...) clause in struct"));
                ok = false;
            } else if (f.items.size() == 2) {
                seen_repr = true;
                std::string repr_name;
                if (expect_atom(f.items[1], path + ".repr", repr_name, diags)) {
                    if (repr_name == "c" || repr_name == "C") {
                        out.repr_c = true;
                    } else {
                        diags.push_back(make_diag(
                            ErrorCode::EnumConstraintViolation, "InvalidRepr", path + ".repr",
                            "Unsupported struct repr '" + repr_name + "'; expected 'c'",
                            "c", repr_name));
                        ok = false;
                    }
                } else {
                    ok = false;
                }
            } else {
                diags.push_back(make_diag(
                    ErrorCode::ArityMismatch, "ArityMismatch", path + ".repr",
                    "(repr c) expects 1 argument", "1",
                    std::to_string(f.items.size() - 1)));
                ok = false;
            }
            continue;
        }
        if (f.kind == SExpr::Kind::List && !f.items.empty() &&
            f.items[0].kind == SExpr::Kind::Atom && f.items[0].text == "invariant") {
            for (size_t j = 1; j < f.items.size(); ++j) {
                Expr inv;
                const std::string ipath =
                    path + ".invariants[" + std::to_string(out.invariants.size()) + "]";
                if (decode_expr_sexpr(f.items[j], ipath, 0, inv, diags)) {
                    out.invariants.push_back(std::move(inv));
                } else {
                    ok = false;
                }
            }
            continue;
        }
        const std::string fpath = path + ".fields[" + std::to_string(out.fields.size()) + "]";
        if (f.kind != SExpr::Kind::List || (f.items.size() != 3 && f.items.size() != 4) ||
            f.items[0].kind != SExpr::Kind::Atom || f.items[0].text != "field") {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError, "InvalidField", fpath,
                "Struct field must have form (field <name> <type> [(align <N>)])",
                "(field <name> <type>)"));
            ok = false;
            continue;
        }
        FieldDecl decl;
        bool f_ok = expect_atom(f.items[1], fpath + ".name", decl.name, diags);
        f_ok = decode_type_sexpr(f.items[2], fpath + ".type", decl.type, diags) && f_ok;
        if (f.items.size() == 4) {
            const auto& al = f.items[3];
            if (al.kind != SExpr::Kind::List || al.items.size() != 2 ||
                al.items[0].kind != SExpr::Kind::Atom || al.items[0].text != "align") {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidFieldAlign", fpath + ".align",
                    "Field 4th argument must have form (align <N>)", "(align <N>)"));
                f_ok = false;
            } else {
                uint64_t av = 0;
                if (expect_u64(al.items[1], fpath + ".align", av, diags) && av <= UINT32_MAX) {
                    decl.align_bytes = static_cast<uint32_t>(av);
                } else {
                    f_ok = false;
                }
            }
        }
        if (f_ok) {
            out.fields.push_back(std::move(decl));
        } else {
            ok = false;
        }
    }
    return ok;
}

bool decode_enum_sexpr(const SExpr& node,
                       const std::string& path,
                       EnumDecl& out,
                       std::vector<RepairDiagnostic>& diags) {
    if (node.items.size() < 2) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".name",
            "(enum \"<name>\" [(vis public|private)] (variant ...)...) requires enum name string", "string"));
        return false;
    }
    bool ok = expect_string(node.items[1], path + ".name", out.name, diags);
    bool seen_vis = false;
    out.variants.reserve(node.items.size() - 2);
    for (size_t i = 2; i < node.items.size(); ++i) {
        const auto& v = node.items[i];
        if (v.kind == SExpr::Kind::List && !v.items.empty() &&
            v.items[0].kind == SExpr::Kind::Atom && v.items[0].text == "vis") {
            if (seen_vis) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".visibility",
                    "Duplicate (vis ...) clause in enum"));
                ok = false;
            } else {
                seen_vis = true;
                ok = decode_vis_clause(v, path, out.visibility, diags) && ok;
            }
            continue;
        }
        const std::string vpath = path + ".variants[" + std::to_string(out.variants.size()) + "]";
        if (v.kind != SExpr::Kind::List || (v.items.size() != 2 && v.items.size() != 3) ||
            v.items[0].kind != SExpr::Kind::Atom || v.items[0].text != "variant") {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError, "InvalidVariant", vpath,
                "Enum variant must have form (variant <name> [<type>])", "(variant <name> [<type>])"));
            ok = false;
            continue;
        }
        VariantDecl decl;
        bool v_ok = expect_atom(v.items[1], vpath + ".name", decl.name, diags);
        if (v.items.size() == 3) {
            TelosType payload_t;
            if (decode_type_sexpr(v.items[2], vpath + ".payload", payload_t, diags)) {
                decl.payload = std::move(payload_t);
            } else {
                v_ok = false;
            }
        }
        if (v_ok) {
            out.variants.push_back(std::move(decl));
        } else {
            ok = false;
        }
    }
    return ok;
}

template <typename IntT>
bool parse_signed_int_atom(const SExpr& node,
                           const std::string& path,
                           const char* type_label,
                           IntT& out,
                           std::vector<RepairDiagnostic>& diags) {
    std::string atom;
    if (!expect_atom(node, path, atom, diags)) {
        return false;
    }
    IntT val = 0;
    const char* begin = atom.data();
    const char* end = atom.data() + atom.size();
    const auto [ptr, ec] = std::from_chars(begin, end, val);
    if (ec != std::errc{} || ptr != end) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "InvalidInteger",
            path,
            std::string("Invalid ") + type_label + " literal '" + atom + "' at line " +
                std::to_string(node.line),
            type_label,
            atom));
        return false;
    }
    out = val;
    return true;
}

template <typename UIntT>
bool parse_unsigned_int_atom(const SExpr& node,
                             const std::string& path,
                             const char* type_label,
                             UIntT& out,
                             std::vector<RepairDiagnostic>& diags) {
    std::string atom;
    if (!expect_atom(node, path, atom, diags)) {
        return false;
    }
    if (atom.empty() || atom[0] == '-') {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "InvalidInteger", path,
            std::string("Invalid ") + type_label + " literal '" + atom + "' at line " +
                std::to_string(node.line),
            type_label, atom));
        return false;
    }
    UIntT val = 0;
    const auto [ptr, ec] = std::from_chars(atom.data(), atom.data() + atom.size(), val);
    if (ec != std::errc{} || ptr != atom.data() + atom.size()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "InvalidInteger", path,
            std::string("Invalid ") + type_label + " literal '" + atom + "' at line " +
                std::to_string(node.line),
            type_label, atom));
        return false;
    }
    out = val;
    return true;
}

bool parse_f32_atom(const SExpr& node,
                    const std::string& path,
                    float& out,
                    std::vector<RepairDiagnostic>& diags) {
    std::string atom;
    if (!expect_atom(node, path, atom, diags)) return false;
    if (atom == "Inf" || atom == "+Inf") {
        out = std::numeric_limits<float>::infinity();
        return true;
    }
    if (atom == "-Inf") {
        out = -std::numeric_limits<float>::infinity();
        return true;
    }
    if (atom == "NaN") {
        out = std::numeric_limits<float>::quiet_NaN();
        return true;
    }
    if (atom.starts_with("nan:0x") && atom.size() > 6) {
        uint32_t bits = 0;
        const auto [ptr, ec] = std::from_chars(atom.data() + 6, atom.data() + atom.size(), bits, 16);
        if (ec == std::errc{} && ptr == atom.data() + atom.size()) {
            const float f = std::bit_cast<float>(bits);
            if (std::isnan(f)) {
                out = f;
                return true;
            }
        }
    }
    float val = 0.0f;
    const auto [ptr, ec] = std::from_chars(atom.data(), atom.data() + atom.size(), val);
    if (ec != std::errc{} || ptr != atom.data() + atom.size() || !std::isfinite(val)) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "InvalidFloat", path,
            "Invalid f32 literal '" + atom + "' at line " + std::to_string(node.line),
            "f32", atom));
        return false;
    }
    out = val;
    return true;
}

bool parse_f64_atom(const SExpr& node,
                    const std::string& path,
                    double& out,
                    std::vector<RepairDiagnostic>& diags) {
    std::string atom;
    if (!expect_atom(node, path, atom, diags)) return false;
    if (atom == "Inf" || atom == "+Inf") {
        out = std::numeric_limits<double>::infinity();
        return true;
    }
    if (atom == "-Inf") {
        out = -std::numeric_limits<double>::infinity();
        return true;
    }
    if (atom == "NaN") {
        out = std::numeric_limits<double>::quiet_NaN();
        return true;
    }
    if (atom.starts_with("nan:0x") && atom.size() > 6) {
        uint64_t bits = 0;
        const auto [ptr, ec] = std::from_chars(atom.data() + 6, atom.data() + atom.size(), bits, 16);
        if (ec == std::errc{} && ptr == atom.data() + atom.size()) {
            const double d = std::bit_cast<double>(bits);
            if (std::isnan(d)) {
                out = d;
                return true;
            }
        }
    }
    double val = 0.0;
    const auto [ptr, ec] = std::from_chars(atom.data(), atom.data() + atom.size(), val);
    if (ec != std::errc{} || ptr != atom.data() + atom.size() || !std::isfinite(val)) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "InvalidFloat", path,
            "Invalid f64 literal '" + atom + "' at line " + std::to_string(node.line),
            "f64", atom));
        return false;
    }
    out = val;
    return true;
}

bool decode_expr_sexpr(const SExpr& node,
                       const std::string& path,
                       uint32_t depth,
                       Expr& out,
                       std::vector<RepairDiagnostic>& diags) {
    if (depth > kMaxIrDepth) {
        diags.push_back(make_diag(
            ErrorCode::DepthLimitExceeded,
            "DepthLimitExceeded",
            path,
            "Expression nesting depth exceeds kMaxIrDepth (" + std::to_string(kMaxIrDepth) + ")",
            "<= " + std::to_string(kMaxIrDepth),
            std::to_string(depth)));
        return false;
    }
    if (node.kind != SExpr::Kind::List || node.items.empty() ||
        node.items[0].kind != SExpr::Kind::Atom) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "InvalidExprForm",
            path,
            "Expression must be a non-empty list starting with an operator atom at line " +
                std::to_string(node.line),
            "(<op> ...)"));
        return false;
    }

    const std::string& head = node.items[0].text;

    if (head == "bool") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(bool ...) expects exactly 1 argument", "1", std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string b;
        if (!expect_atom(node.items[1], path + ".value", b, diags)) {
            return false;
        }
        if (b == "true") {
            out = Expr::make_bool(true);
            return true;
        }
        if (b == "false") {
            out = Expr::make_bool(false);
            return true;
        }
        static constexpr std::array<std::string_view, 2> kBoolVocab = {{"true", "false"}};
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "InvalidBool", path + ".value",
            "Expected 'true' or 'false'", "true | false", b, kBoolVocab));
        return false;
    }

    if (head == "i32") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(i32 ...) expects exactly 1 argument", "1", std::to_string(node.items.size() - 1)));
            return false;
        }
        int32_t v = 0;
        if (!parse_signed_int_atom(node.items[1], path + ".value", "i32", v, diags)) {
            return false;
        }
        out = Expr::make_i32(v);
        return true;
    }

    if (head == "i64") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(i64 ...) expects exactly 1 argument", "1", std::to_string(node.items.size() - 1)));
            return false;
        }
        int64_t v = 0;
        if (!parse_signed_int_atom(node.items[1], path + ".value", "i64", v, diags)) {
            return false;
        }
        out = Expr::make_i64(v);
        return true;
    }

    if (head == "str_z") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(str_z ...) expects exactly 1 string argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string s;
        if (!expect_string(node.items[1], path + ".value", s, diags)) {
            return false;
        }
        out = Expr::make_str_z(std::move(s));
        return true;
    }

    if (head == "var") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(var ...) expects exactly 1 variable name", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string name;
        if (!expect_atom(node.items[1], path + ".name", name, diags)) {
            return false;
        }
        if (!check_qualified_name_format(name, path + ".name", diags)) {
            return false;
        }
        out = Expr::make_var(std::move(name));
        return true;
    }

    if (const auto uop = sexpr_string_to_unary_op(head); uop.has_value()) {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "Unary op '" + head + "' expects exactly 1 operand", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr operand;
        if (!decode_expr_sexpr(node.items[1], path + ".operand", depth + 1, operand, diags)) {
            return false;
        }
        out = Expr::make_unary(*uop, std::move(operand));
        return true;
    }

    if (const auto bop = sexpr_string_to_binary_op(head); bop.has_value()) {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "Binary op '" + head + "' expects exactly 2 operands", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr lhs;
        Expr rhs;
        bool ok = decode_expr_sexpr(node.items[1], path + ".lhs", depth + 1, lhs, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".rhs", depth + 1, rhs, diags) && ok;
        if (!ok) {
            return false;
        }
        out = Expr::make_binary(*bop, std::move(lhs), std::move(rhs));
        return true;
    }

    if (head == "call") {
        if (node.items.size() < 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(call \"<callee_id>\" [(type_args <type>...)] ...) requires callee_id string", ">= 1", "0"));
            return false;
        }
        std::string callee_id;
        if (!expect_string(node.items[1], path + ".callee_id", callee_id, diags)) {
            return false;
        }
        if (!check_qualified_name_format(callee_id, path + ".callee_id", diags)) {
            return false;
        }
        std::vector<TelosType> type_args;
        size_t arg_start = 2;
        bool ok = true;
        if (node.items.size() > 2 &&
            node.items[2].kind == SExpr::Kind::List &&
            !node.items[2].items.empty() &&
            node.items[2].items[0].kind == SExpr::Kind::Atom &&
            node.items[2].items[0].text == "type_args") {
            ok = decode_type_args_clause(node.items[2], path, type_args, diags) && ok;
            arg_start = 3;
        }
        std::vector<Expr> args;
        args.reserve(node.items.size() - arg_start);
        for (size_t i = arg_start; i < node.items.size(); ++i) {
            Expr arg;
            if (decode_expr_sexpr(node.items[i],
                                  path + ".args[" + std::to_string(i - arg_start) + "]",
                                  depth + 1,
                                  arg,
                                  diags)) {
                args.push_back(std::move(arg));
            } else {
                ok = false;
            }
        }
        if (!ok) {
            return false;
        }
        out = Expr::make_call(std::move(callee_id), std::move(args), std::move(type_args));
        return true;
    }

    if (head == "struct_init") {
        if (node.items.size() < 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(struct_init \"<type_name>\" [(type_args <type>...)] <expr>...) requires type_name string", ">= 1", "0"));
            return false;
        }
        std::string type_name;
        if (!expect_string(node.items[1], path + ".type_name", type_name, diags)) {
            return false;
        }
        if (!check_qualified_name_format(type_name, path + ".type_name", diags)) {
            return false;
        }
        std::vector<TelosType> type_args;
        size_t val_start = 2;
        bool ok = true;
        if (node.items.size() > 2 &&
            node.items[2].kind == SExpr::Kind::List &&
            !node.items[2].items.empty() &&
            node.items[2].items[0].kind == SExpr::Kind::Atom &&
            node.items[2].items[0].text == "type_args") {
            ok = decode_type_args_clause(node.items[2], path, type_args, diags) && ok;
            val_start = 3;
        }
        std::vector<Expr> vals;
        vals.reserve(node.items.size() - val_start);
        for (size_t i = val_start; i < node.items.size(); ++i) {
            Expr fv;
            if (decode_expr_sexpr(node.items[i],
                                  path + ".field_values[" + std::to_string(i - val_start) + "]",
                                  depth + 1, fv, diags)) {
                vals.push_back(std::move(fv));
            } else {
                ok = false;
            }
        }
        if (!ok) return false;
        out = Expr::make_struct_init(std::move(type_name), std::move(vals), std::move(type_args));
        return true;
    }

    if (head == "field") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(field <base> <field_name>) expects exactly 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr base;
        std::string fname;
        bool ok = decode_expr_sexpr(node.items[1], path + ".base", depth + 1, base, diags);
        ok = expect_atom(node.items[2], path + ".field_name", fname, diags) && ok;
        if (!ok) return false;
        out = Expr::make_field_get(std::move(base), std::move(fname));
        return true;
    }

    if (head == "enum_init") {
        if (node.items.size() != 3 && node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(enum_init \"<enum>\" \"<variant>\" [<payload>]) expects 2 or 3 arguments", "2..3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string ename;
        std::string vname;
        bool ok = expect_string(node.items[1], path + ".enum_name", ename, diags);
        ok = check_qualified_name_format(ename, path + ".enum_name", diags) && ok;
        ok = expect_string(node.items[2], path + ".variant_name", vname, diags) && ok;
        std::optional<Expr> payload;
        if (node.items.size() == 4) {
            Expr p;
            if (decode_expr_sexpr(node.items[3], path + ".payload", depth + 1, p, diags)) {
                payload = std::move(p);
            } else {
                ok = false;
            }
        }
        if (!ok) return false;
        out = Expr::make_enum_init(std::move(ename), std::move(vname), std::move(payload));
        return true;
    }

    if (head == "ok" || head == "err") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <ok_type> <err_type> <val>) expects exactly 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType ok_t;
        TelosType err_t;
        Expr val;
        bool ok = decode_type_sexpr(node.items[1], path + ".ok_type", ok_t, diags, /*type_depth=*/1);
        ok = decode_type_sexpr(node.items[2], path + ".err_type", err_t, diags, /*type_depth=*/1) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = (head == "ok") ? Expr::make_ok(std::move(ok_t), std::move(err_t), std::move(val))
                             : Expr::make_err(std::move(ok_t), std::move(err_t), std::move(val));
        return true;
    }

    if (head == "slice_len") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(slice_len <slice>) expects exactly 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr s;
        if (!decode_expr_sexpr(node.items[1], path + ".slice", depth + 1, s, diags)) {
            return false;
        }
        out = Expr::make_slice_len(std::move(s));
        return true;
    }

    if (head == "slice_index") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(slice_index <slice> <index>) expects exactly 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr s;
        Expr idx;
        bool ok = decode_expr_sexpr(node.items[1], path + ".slice", depth + 1, s, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".index", depth + 1, idx, diags) && ok;
        if (!ok) return false;
        out = Expr::make_slice_index(std::move(s), std::move(idx));
        return true;
    }

    if (head == "slice_load_u32_le" || head == "slice_load_u64_le") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <slice> <offset>) expects exactly 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr s;
        Expr ofs;
        bool ok = decode_expr_sexpr(node.items[1], path + ".slice", depth + 1, s, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".offset", depth + 1, ofs, diags) && ok;
        if (!ok) return false;
        out = Expr::make_slice_load_le(
            TelosType{head == "slice_load_u64_le" ? TypeKind::U64 : TypeKind::U32},
            std::move(s), std::move(ofs));
        return true;
    }

    if (head == "subslice") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(subslice <slice> <start> <len>) expects exactly 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr s;
        Expr st;
        Expr ln;
        bool ok = decode_expr_sexpr(node.items[1], path + ".slice", depth + 1, s, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".start", depth + 1, st, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".len", depth + 1, ln, diags) && ok;
        if (!ok) return false;
        out = Expr::make_subslice(std::move(s), std::move(st), std::move(ln));
        return true;
    }

    if (head == "borrow" || head == "borrow_mut") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <var>) expects exactly 1 variable name", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string vname;
        if (!expect_atom(node.items[1], path + ".var_name", vname, diags)) {
            return false;
        }
        if (!check_qualified_name_format(vname, path + ".var_name", diags)) {
            return false;
        }
        out = (head == "borrow") ? Expr::make_borrow(std::move(vname))
                                 : Expr::make_borrow_mut(std::move(vname));
        return true;
    }

    if (head == "deref") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(deref <expr>) expects exactly 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr op;
        if (!decode_expr_sexpr(node.items[1], path + ".operand", depth + 1, op, diags)) {
            return false;
        }
        out = Expr::make_deref(std::move(op));
        return true;
    }

    if (head == "u32") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(u32 ...) expects exactly 1 argument", "1", std::to_string(node.items.size() - 1)));
            return false;
        }
        uint32_t v = 0;
        if (!parse_unsigned_int_atom(node.items[1], path + ".value", "u32", v, diags)) return false;
        out = Expr::make_u32(v);
        return true;
    }

    if (head == "u64") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(u64 ...) expects exactly 1 argument", "1", std::to_string(node.items.size() - 1)));
            return false;
        }
        uint64_t v = 0;
        if (!parse_unsigned_int_atom(node.items[1], path + ".value", "u64", v, diags)) return false;
        out = Expr::make_u64(v);
        return true;
    }

    if (head == "f32") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(f32 ...) expects exactly 1 argument", "1", std::to_string(node.items.size() - 1)));
            return false;
        }
        float v = 0.0f;
        if (!parse_f32_atom(node.items[1], path + ".value", v, diags)) return false;
        out = Expr::make_f32(v);
        return true;
    }

    if (head == "f64") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(f64 ...) expects exactly 1 argument", "1", std::to_string(node.items.size() - 1)));
            return false;
        }
        double v = 0.0;
        if (!parse_f64_atom(node.items[1], path + ".value", v, diags)) return false;
        out = Expr::make_f64(v);
        return true;
    }

    if (head == "cast") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(cast <type> <expr>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType target_t;
        Expr op;
        bool ok = decode_type_sexpr(node.items[1], path + ".target_type", target_t, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".operand", depth + 1, op, diags) && ok;
        if (!ok) return false;
        out = Expr::make_cast(std::move(target_t), std::move(op));
        return true;
    }

    if (head == "bitcast") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(bitcast <type> <expr>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType target_t;
        Expr op;
        bool ok = decode_type_sexpr(node.items[1], path + ".target_type", target_t, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".operand", depth + 1, op, diags) && ok;
        if (!ok) return false;
        out = Expr::make_bitcast(std::move(target_t), std::move(op));
        return true;
    }

    if (head == "box_new") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(box_new <type> <expr>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType elem_t;
        Expr val;
        bool ok = decode_type_sexpr(node.items[1], path + ".elem_type", elem_t, diags, /*type_depth=*/2);
        ok = decode_expr_sexpr(node.items[2], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Expr::make_box_new(std::move(elem_t), std::move(val));
        return true;
    }

    if (head == "buf_alloc") {
        if (node.items.size() != 3 && node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(buf_alloc <type> <len> [(align <N>)]) expects 2 or 3 arguments", "2 or 3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType elem_t;
        Expr len;
        uint32_t align_bytes = 0;
        bool ok = decode_type_sexpr(node.items[1], path + ".elem_type", elem_t, diags, /*type_depth=*/2);
        ok = decode_expr_sexpr(node.items[2], path + ".len", depth + 1, len, diags) && ok;
        if (node.items.size() == 4) {
            const auto& al = node.items[3];
            if (al.kind != SExpr::Kind::List || al.items.size() != 2 ||
                al.items[0].kind != SExpr::Kind::Atom || al.items[0].text != "align") {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidAlign", path + ".align",
                    "buf_alloc 3rd argument must have form (align <N>)", "(align <N>)"));
                ok = false;
            } else {
                uint64_t av = 0;
                if (expect_u64(al.items[1], path + ".align", av, diags) && av <= UINT32_MAX) {
                    align_bytes = static_cast<uint32_t>(av);
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) return false;
        out = Expr::make_buf_alloc(std::move(elem_t), std::move(len), align_bytes);
        return true;
    }

    if (head == "stack_buf_zero") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(stack_buf_zero <type> <len>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType elem_t;
        uint64_t len = 0;
        bool ok = decode_type_sexpr(node.items[1], path + ".elem_type", elem_t, diags, /*type_depth=*/2);
        ok = expect_u64(node.items[2], path + ".len", len, diags) && ok;
        if (!ok) return false;
        out = Expr::make_stack_buf_zero(std::move(elem_t), len);
        return true;
    }

    if (head == "arena_create") {
        if (node.items.size() != 2 && node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(arena_create <cap> [(align N)]) expects 1 or 2 arguments", "1..2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr cap;
        bool ok = decode_expr_sexpr(node.items[1], path + ".cap", depth + 1, cap, diags);
        uint32_t align_bytes = 0;
        if (node.items.size() == 3) {
            const auto& al = node.items[2];
            if (al.kind != SExpr::Kind::List || al.items.size() != 2 ||
                al.items[0].kind != SExpr::Kind::Atom || al.items[0].text != "align") {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".align",
                    "arena_create optional clause must have form (align <u32>)", "(align N)"));
                ok = false;
            } else {
                uint64_t av = 0;
                if (expect_u64(al.items[1], path + ".align", av, diags)) {
                    align_bytes = static_cast<uint32_t>(av);
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) return false;
        out = Expr::make_arena_create(std::move(cap), align_bytes);
        return true;
    }

    if (head == "arena_alloc") {
        if (node.items.size() != 4 && node.items.size() != 5) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(arena_alloc <arena_var> <type> <len> [(align N)]) expects 3 or 4 arguments",
                "3..4", std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string vname;
        TelosType elem_t;
        Expr len;
        bool ok = expect_atom(node.items[1], path + ".var_name", vname, diags);
        ok = decode_type_sexpr(node.items[2], path + ".elem_type", elem_t, diags, /*type_depth=*/2) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".len", depth + 1, len, diags) && ok;
        uint32_t align_bytes = 0;
        if (node.items.size() == 5) {
            const auto& al = node.items[4];
            if (al.kind != SExpr::Kind::List || al.items.size() != 2 ||
                al.items[0].kind != SExpr::Kind::Atom || al.items[0].text != "align") {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".align",
                    "arena_alloc optional clause must have form (align <u32>)", "(align N)"));
                ok = false;
            } else {
                uint64_t av = 0;
                if (expect_u64(al.items[1], path + ".align", av, diags)) {
                    align_bytes = static_cast<uint32_t>(av);
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) return false;
        out = Expr::make_arena_alloc(std::move(vname), std::move(elem_t), std::move(len), align_bytes);
        return true;
    }

    if (head == "arena_used" || head == "arena_cap") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <expr>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr a;
        if (!decode_expr_sexpr(node.items[1], path + ".arena", depth + 1, a, diags)) return false;
        out = (head == "arena_used") ? Expr::make_arena_used(std::move(a))
                                     : Expr::make_arena_cap(std::move(a));
        return true;
    }

    if (head == "buf_len") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(buf_len <expr>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr b;
        if (!decode_expr_sexpr(node.items[1], path + ".buf", depth + 1, b, diags)) return false;
        out = Expr::make_buf_len(std::move(b));
        return true;
    }

    if (head == "buf_as_slice" || head == "buf_as_mut_slice") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <var>) expects 1 variable name", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string vname;
        if (!expect_atom(node.items[1], path + ".var_name", vname, diags)) return false;
        out = (head == "buf_as_slice") ? Expr::make_buf_as_slice(std::move(vname))
                                       : Expr::make_buf_as_mut_slice(std::move(vname));
        return true;
    }

    if (head == "mutex_new" || head == "atomic_new") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <type> <init>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType elem_t;
        Expr init_e;
        bool ok = decode_type_sexpr(node.items[1], path + ".elem_type", elem_t, diags, /*type_depth=*/1);
        ok = decode_expr_sexpr(node.items[2], path + ".init", depth + 1, init_e, diags) && ok;
        if (!ok) return false;
        out = (head == "mutex_new") ? Expr::make_mutex_new(std::move(elem_t), std::move(init_e))
                                    : Expr::make_atomic_new(std::move(elem_t), std::move(init_e));
        return true;
    }

    if (head == "atomic_load") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(atomic_load <order> <target>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        MemoryOrder ord = MemoryOrder::SeqCst;
        Expr tgt;
        bool ok = expect_memory_order(node.items[1], path + ".order", ord, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".target", depth + 1, tgt, diags) && ok;
        if (!ok) return false;
        out = Expr::make_atomic_load(std::move(tgt), ord);
        return true;
    }

    if (head == "atomic_fetch_add") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(atomic_fetch_add <order> <target> <delta>) expects 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        MemoryOrder ord = MemoryOrder::SeqCst;
        Expr tgt;
        Expr delta;
        bool ok = expect_memory_order(node.items[1], path + ".order", ord, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".target", depth + 1, tgt, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".delta", depth + 1, delta, diags) && ok;
        if (!ok) return false;
        out = Expr::make_atomic_fetch_add(std::move(tgt), std::move(delta), ord);
        return true;
    }

    if (head == "atomic_cas") {
        if (node.items.size() != 6) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(atomic_cas <succ_ord> <fail_ord> <target> <expected> <desired>) expects 5 arguments",
                "5", std::to_string(node.items.size() - 1)));
            return false;
        }
        MemoryOrder succ = MemoryOrder::SeqCst;
        MemoryOrder fail = MemoryOrder::Acquire;
        Expr tgt;
        Expr exp_e;
        Expr des_e;
        bool ok = expect_memory_order(node.items[1], path + ".success_order", succ, diags);
        ok = expect_memory_order(node.items[2], path + ".failure_order", fail, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".target", depth + 1, tgt, diags) && ok;
        ok = decode_expr_sexpr(node.items[4], path + ".expected", depth + 1, exp_e, diags) && ok;
        ok = decode_expr_sexpr(node.items[5], path + ".desired", depth + 1, des_e, diags) && ok;
        if (!ok) return false;
        out = Expr::make_atomic_cas(std::move(tgt), std::move(exp_e), std::move(des_e), succ, fail);
        return true;
    }

    if (head == "spawn") {
        if (node.items.size() < 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(spawn \"<callee_id>\" <args>...) requires callee_id string", ">= 1", "0"));
            return false;
        }
        std::string callee_id;
        if (!expect_string(node.items[1], path + ".callee_id", callee_id, diags)) return false;
        if (!check_qualified_name_format(callee_id, path + ".callee_id", diags)) return false;
        std::vector<Expr> args;
        args.reserve(node.items.size() - 2);
        bool ok = true;
        for (size_t i = 2; i < node.items.size(); ++i) {
            Expr arg;
            if (decode_expr_sexpr(node.items[i],
                                  path + ".args[" + std::to_string(i - 2) + "]",
                                  depth + 1, arg, diags)) {
                args.push_back(std::move(arg));
            } else {
                ok = false;
            }
        }
        if (!ok) return false;
        out = Expr::make_spawn(std::move(callee_id), std::move(args));
        return true;
    }

    if (head == "join") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(join <handle_var>) expects 1 variable name", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string handle_var;
        if (!expect_atom(node.items[1], path + ".handle_var", handle_var, diags)) return false;
        out = Expr::make_join(std::move(handle_var));
        return true;
    }

    if (head == "fn_addr") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(fn_addr \"<callee_id>\") expects 1 string argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string callee_id;
        if (!expect_string(node.items[1], path + ".callee_id", callee_id, diags)) return false;
        out = Expr::make_fn_addr(std::move(callee_id));
        return true;
    }

    if (head == "fn_ptr_null") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(fn_ptr_null <fn_ptr_type>) expects 1 type argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType fp_t;
        if (!decode_type_sexpr(node.items[1], path + ".fn_ptr_type", fp_t, diags)) return false;
        out = Expr::make_fn_ptr_null(std::move(fp_t));
        return true;
    }

    if (head == "fn_ptr_is_null") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(fn_ptr_is_null <expr>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr op;
        if (!decode_expr_sexpr(node.items[1], path + ".operand", depth + 1, op, diags)) return false;
        out = Expr::make_fn_ptr_is_null(std::move(op));
        return true;
    }

    if (head == "call_indirect") {
        if (node.items.size() < 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(call_indirect <fp_expr> <args>...) requires callee expression", ">= 1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr callee;
        bool ok = decode_expr_sexpr(node.items[1], path + ".callee", depth + 1, callee, diags);
        std::vector<Expr> args;
        args.reserve(node.items.size() - 2);
        for (size_t i = 2; i < node.items.size(); ++i) {
            Expr a;
            if (decode_expr_sexpr(node.items[i], path + ".args[" + std::to_string(i - 2) + "]",
                                  depth + 1, a, diags)) {
                args.push_back(std::move(a));
            } else {
                ok = false;
            }
        }
        if (!ok) return false;
        out = Expr::make_call_indirect(std::move(callee), std::move(args));
        return true;
    }

    if (head == "condvar_new") {
        if (node.items.size() != 1) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(condvar_new) takes 0 arguments", "0",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        out = Expr::make_condvar_new();
        return true;
    }

    if (head == "condvar_wait_timeout") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(condvar_wait_timeout <cv> <mutex> <timeout_ns>) expects 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr cv, mtx, tns;
        bool ok = decode_expr_sexpr(node.items[1], path + ".condvar", depth + 1, cv, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".mutex", depth + 1, mtx, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".timeout_ns", depth + 1, tns, diags) && ok;
        if (!ok) return false;
        out = Expr::make_condvar_wait_timeout(std::move(cv), std::move(mtx), std::move(tns));
        return true;
    }

    if (head == "rwlock_new") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(rwlock_new <type> <init>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType elem_t;
        Expr init;
        bool ok = decode_type_sexpr(node.items[1], path + ".elem_type", elem_t, diags, /*type_depth=*/1);
        ok = decode_expr_sexpr(node.items[2], path + ".init", depth + 1, init, diags) && ok;
        if (!ok) return false;
        out = Expr::make_rwlock_new(std::move(elem_t), std::move(init));
        return true;
    }

    if (head == "arc_new") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(arc_new <type> <value>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType elem_t;
        Expr val;
        bool ok = decode_type_sexpr(node.items[1], path + ".elem_type", elem_t, diags, /*type_depth=*/1);
        ok = decode_expr_sexpr(node.items[2], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Expr::make_arc_new(std::move(elem_t), std::move(val));
        return true;
    }

    if (head == "arc_clone" || head == "arc_deref" || head == "arc_strong_count") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <arc_expr>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr a;
        if (!decode_expr_sexpr(node.items[1], path + ".arc", depth + 1, a, diags)) return false;
        if (head == "arc_clone") out = Expr::make_arc_clone(std::move(a));
        else if (head == "arc_deref") out = Expr::make_arc_deref(std::move(a));
        else out = Expr::make_arc_strong_count(std::move(a));
        return true;
    }

    if (head == "clock_monotonic_ns") {
        if (node.items.size() != 1) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(clock_monotonic_ns) takes 0 arguments", "0",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        out = Expr::make_clock_monotonic_ns();
        return true;
    }

    if (head == "clock_realtime_ns") {
        if (node.items.size() != 1) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(clock_realtime_ns) takes 0 arguments", "0",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        out = Expr::make_clock_realtime_ns();
        return true;
    }

    if (head == "vec_new") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(vec_new <type>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType elem_t;
        if (!decode_type_sexpr(node.items[1], path + ".elem_type", elem_t, diags, 1)) return false;
        out = Expr::make_vec_new(std::move(elem_t));
        return true;
    }

    if (head == "vec_len" || head == "vec_cap" || head == "vec_pop" ||
        head == "vec_as_slice" || head == "vec_as_mut_slice") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <vec>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr v;
        if (!decode_expr_sexpr(node.items[1], path + ".vec", depth + 1, v, diags)) return false;
        if (head == "vec_len") out = Expr::make_vec_len(std::move(v));
        else if (head == "vec_cap") out = Expr::make_vec_cap(std::move(v));
        else if (head == "vec_pop") out = Expr::make_vec_pop(std::move(v));
        else if (head == "vec_as_slice") out = Expr::make_vec_as_slice(std::move(v));
        else out = Expr::make_vec_as_mut_slice(std::move(v));
        return true;
    }

    if (head == "vec_push" || head == "vec_get" || head == "vec_borrow" ||
        head == "vec_borrow_mut" || head == "vec_remove") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <vec> <arg>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr v, a;
        bool ok = decode_expr_sexpr(node.items[1], path + ".vec", depth + 1, v, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".arg", depth + 1, a, diags) && ok;
        if (!ok) return false;
        if (head == "vec_push") out = Expr::make_vec_push(std::move(v), std::move(a));
        else if (head == "vec_get") out = Expr::make_vec_get(std::move(v), std::move(a));
        else if (head == "vec_borrow") out = Expr::make_vec_borrow(std::move(v), std::move(a));
        else if (head == "vec_borrow_mut") out = Expr::make_vec_borrow_mut(std::move(v), std::move(a));
        else out = Expr::make_vec_remove(std::move(v), std::move(a));
        return true;
    }

    if (head == "arc_new_with_drop") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(arc_new_with_drop <type> <value> <drop_fn>) expects 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType elem_t;
        Expr val, dfn;
        bool ok = decode_type_sexpr(node.items[1], path + ".elem_type", elem_t, diags, 1);
        ok = decode_expr_sexpr(node.items[2], path + ".value", depth + 1, val, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".drop_fn", depth + 1, dfn, diags) && ok;
        if (!ok) return false;
        out = Expr::make_arc_new_with_drop(std::move(elem_t), std::move(val), std::move(dfn));
        return true;
    }

    if (head == "arc_into_raw") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(arc_into_raw <arc> \"Tag\") expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr a;
        std::string tag_s;
        bool ok = decode_expr_sexpr(node.items[1], path + ".arc", depth + 1, a, diags);
        ok = expect_string(node.items[2], path + ".tag", tag_s, diags) && ok;
        if (!ok) return false;
        out = Expr::make_arc_into_raw(std::move(a), std::move(tag_s));
        return true;
    }

    if (head == "arc_from_raw" || head == "arc_borrow_raw" || head == "arc_clone_raw") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <type> <raw>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType elem_t;
        Expr raw;
        bool ok = decode_type_sexpr(node.items[1], path + ".elem_type", elem_t, diags, 1);
        ok = decode_expr_sexpr(node.items[2], path + ".raw", depth + 1, raw, diags) && ok;
        if (!ok) return false;
        if (head == "arc_from_raw") out = Expr::make_arc_from_raw(std::move(elem_t), std::move(raw));
        else if (head == "arc_borrow_raw") out = Expr::make_arc_borrow_raw(std::move(elem_t), std::move(raw));
        else out = Expr::make_arc_clone_raw(std::move(elem_t), std::move(raw));
        return true;
    }

    if (head == "atomic_fetch_sub" || head == "atomic_swap") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <order> <target> <val>) expects 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        MemoryOrder ord = MemoryOrder::SeqCst;
        Expr tgt, val;
        bool ok = expect_memory_order(node.items[1], path + ".order", ord, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".target", depth + 1, tgt, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        if (head == "atomic_fetch_sub") out = Expr::make_atomic_fetch_sub(std::move(tgt), std::move(val), ord);
        else out = Expr::make_atomic_swap(std::move(tgt), std::move(val), ord);
        return true;
    }

    if (head == "handle_null") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(handle_null \"Tag\") expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string tag_s;
        if (!expect_string(node.items[1], path + ".tag", tag_s, diags)) return false;
        out = Expr::make_handle_null(std::move(tag_s));
        return true;
    }

    if (head == "handle_is_null" || head == "slice_as_raw_ptr") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <expr>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr op;
        if (!decode_expr_sexpr(node.items[1], path + ".operand", depth + 1, op, diags)) return false;
        if (head == "handle_is_null") out = Expr::make_handle_is_null(std::move(op));
        else out = Expr::make_slice_as_raw_ptr(std::move(op));
        return true;
    }

    if (head == "raw_ptr_as_slice" || head == "raw_ptr_as_mut_slice") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <ptr> <len>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr ptr, len;
        bool ok = decode_expr_sexpr(node.items[1], path + ".ptr", depth + 1, ptr, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".len", depth + 1, len, diags) && ok;
        if (!ok) return false;
        if (head == "raw_ptr_as_slice") out = Expr::make_raw_ptr_as_slice(std::move(ptr), std::move(len));
        else out = Expr::make_raw_ptr_as_mut_slice(std::move(ptr), std::move(len));
        return true;
    }

    if (head == "os_errno_get" || head == "cpu_count") {
        if (node.items.size() != 1) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + ") takes 0 arguments", "0",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        out = (head == "os_errno_get") ? Expr::make_os_errno_get() : Expr::make_cpu_count();
        return true;
    }

    if (head == "aligned_alloc_bytes") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(aligned_alloc_bytes <align> <size>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr al, sz;
        bool ok = decode_expr_sexpr(node.items[1], path + ".align", depth + 1, al, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".size", depth + 1, sz, diags) && ok;
        if (!ok) return false;
        out = Expr::make_aligned_alloc_bytes(std::move(al), std::move(sz));
        return true;
    }

    if (head == "strz_as_slice") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(strz_as_slice <str>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr op;
        if (!decode_expr_sexpr(node.items[1], path + ".operand", depth + 1, op, diags)) return false;
        out = Expr::make_strz_as_slice(std::move(op));
        return true;
    }

    if (head == "slice_cmp" || head == "slice_eq") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <a> <b>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr a, b;
        bool ok = decode_expr_sexpr(node.items[1], path + ".a", depth + 1, a, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".b", depth + 1, b, diags) && ok;
        if (!ok) return false;
        out = (head == "slice_cmp") ? Expr::make_slice_cmp(std::move(a), std::move(b))
                                    : Expr::make_slice_eq(std::move(a), std::move(b));
        return true;
    }

    if (head == "slice_find_byte") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(slice_find_byte <slice> <needle>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr s, needle;
        bool ok = decode_expr_sexpr(node.items[1], path + ".slice", depth + 1, s, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".needle", depth + 1, needle, diags) && ok;
        if (!ok) return false;
        out = Expr::make_slice_find_byte(std::move(s), std::move(needle));
        return true;
    }

    if (head == "vec_reserve") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(vec_reserve <vec> <additional>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr v, add;
        bool ok = decode_expr_sexpr(node.items[1], path + ".vec", depth + 1, v, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".additional", depth + 1, add, diags) && ok;
        if (!ok) return false;
        out = Expr::make_vec_reserve(std::move(v), std::move(add));
        return true;
    }

    if (head == "vec_extend_slice") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(vec_extend_slice <vec> <src>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr v, src;
        bool ok = decode_expr_sexpr(node.items[1], path + ".vec", depth + 1, v, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".src", depth + 1, src, diags) && ok;
        if (!ok) return false;
        out = Expr::make_vec_extend_slice(std::move(v), std::move(src));
        return true;
    }

    if (head == "slice_load_u32_be" || head == "slice_load_u64_be") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <slice> <offset>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr s, ofs;
        bool ok = decode_expr_sexpr(node.items[1], path + ".slice", depth + 1, s, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".offset", depth + 1, ofs, diags) && ok;
        if (!ok) return false;
        out = Expr::make_slice_load_be(
            TelosType{head == "slice_load_u64_be" ? TypeKind::U64 : TypeKind::U32},
            std::move(s), std::move(ofs));
        return true;
    }

    if (head == "slice_load_u16_le" || head == "slice_load_u16_be") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <slice> <offset>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr s, ofs;
        bool ok = decode_expr_sexpr(node.items[1], path + ".slice", depth + 1, s, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".offset", depth + 1, ofs, diags) && ok;
        if (!ok) return false;
        out = Expr::make_slice_load_u16(head == "slice_load_u16_be", std::move(s), std::move(ofs));
        return true;
    }

    if (head == "var_addr_mut") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(var_addr_mut <var>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string vname;
        if (!expect_atom(node.items[1], path + ".var_name", vname, diags)) return false;
        out = Expr::make_var_addr_mut(std::move(vname));
        return true;
    }

    if (head == "raw_ptr_offset") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(raw_ptr_offset <ptr> <byte_offset>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr p, ofs;
        bool ok = decode_expr_sexpr(node.items[1], path + ".ptr", depth + 1, p, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".byte_offset", depth + 1, ofs, diags) && ok;
        if (!ok) return false;
        out = Expr::make_raw_ptr_offset(std::move(p), std::move(ofs));
        return true;
    }

    if (head == "raw_ptr_load_ptr") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(raw_ptr_load_ptr <ptr>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr p;
        if (!decode_expr_sexpr(node.items[1], path + ".ptr", depth + 1, p, diags)) return false;
        out = Expr::make_raw_ptr_load_ptr(std::move(p));
        return true;
    }

    if (head == "raw_ptr_load_u32" || head == "raw_ptr_load_u64") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <ptr>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr p;
        if (!decode_expr_sexpr(node.items[1], path + ".ptr", depth + 1, p, diags)) return false;
        out = Expr::make_raw_ptr_load_scalar(
            TelosType{head == "raw_ptr_load_u64" ? TypeKind::U64 : TypeKind::U32},
            std::move(p));
        return true;
    }

    if (head == "sizeof_type") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(sizeof_type <type>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        TelosType ty;
        if (!decode_type_sexpr(node.items[1], path + ".target_type", ty, diags)) return false;
        out = Expr::make_sizeof_type(std::move(ty));
        return true;
    }

    diags.push_back(make_diag(
        ErrorCode::UnknownOp,
        "UnknownExprOp",
        path,
        "Unknown S-expr expression head '" + head + "' at line " + std::to_string(node.line),
        "valid expression op",
        head,
        kExprHeadVocab));
    return false;
}

bool decode_stmt_sexpr(const SExpr& node,
                       const std::string& path,
                       uint32_t depth,
                       Stmt& out,
                       std::vector<RepairDiagnostic>& diags) {
    if (depth > kMaxIrDepth) {
        diags.push_back(make_diag(
            ErrorCode::DepthLimitExceeded,
            "DepthLimitExceeded",
            path,
            "Statement nesting depth exceeds kMaxIrDepth (" + std::to_string(kMaxIrDepth) + ")",
            "<= " + std::to_string(kMaxIrDepth),
            std::to_string(depth)));
        return false;
    }
    if (node.kind != SExpr::Kind::List || node.items.empty() ||
        node.items[0].kind != SExpr::Kind::Atom) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "InvalidStmtForm",
            path,
            "Statement must be a non-empty list starting with a statement keyword at line " +
                std::to_string(node.line),
            "(let|set|if|while|ret|expr|field_set|deref_set|match|slice_set|slice_copy|atomic_store|with_lock ...)"));
        return false;
    }

    const std::string& head = node.items[0].text;

    if (head == "let") {
        if (node.items.size() != 3 && node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(let <name> <type> [<expr>]) expects 2 or 3 arguments", "2..3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Stmt::Let stmt;
        bool ok = expect_atom(node.items[1], path + ".name", stmt.name, diags);
        ok = decode_type_sexpr(node.items[2], path + ".type", stmt.type, diags) && ok;
        if (node.items.size() == 4) {
            Expr init_expr;
            if (decode_expr_sexpr(node.items[3], path + ".init", depth + 1, init_expr, diags)) {
                stmt.init = std::move(init_expr);
            } else {
                ok = false;
            }
        }
        if (!ok) {
            return false;
        }
        out = Stmt(std::move(stmt));
        return true;
    }

    if (head == "set") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(set <name> <expr>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string name;
        Expr val;
        bool ok = expect_atom(node.items[1], path + ".name", name, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) {
            return false;
        }
        out = Stmt(Stmt::Assign{std::move(name), std::move(val)});
        return true;
    }

    if (head == "if") {
        if (node.items.size() != 3 && node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(if <cond> (then ...) [(else ...)]) expects 2 or 3 clauses", "2..3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Stmt::If stmt;
        bool ok = decode_expr_sexpr(node.items[1], path + ".cond", depth + 1, stmt.cond, diags);

        const auto& then_clause = node.items[2];
        if (then_clause.kind != SExpr::Kind::List || then_clause.items.empty() ||
            then_clause.items[0].kind != SExpr::Kind::Atom ||
            then_clause.items[0].text != "then") {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError, "InvalidIfThen", path + ".then_body",
                "Expected (then <stmt>...) clause in if statement", "(then ...)"));
            ok = false;
        } else {
            stmt.then_body.reserve(then_clause.items.size() - 1);
            for (size_t i = 1; i < then_clause.items.size(); ++i) {
                Stmt s;
                if (decode_stmt_sexpr(then_clause.items[i],
                                      path + ".then_body[" + std::to_string(i - 1) + "]",
                                      depth + 1,
                                      s,
                                      diags)) {
                    stmt.then_body.push_back(std::move(s));
                } else {
                    ok = false;
                }
            }
        }

        if (node.items.size() == 4) {
            const auto& else_clause = node.items[3];
            if (else_clause.kind != SExpr::Kind::List || else_clause.items.empty() ||
                else_clause.items[0].kind != SExpr::Kind::Atom ||
                else_clause.items[0].text != "else") {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidIfElse", path + ".else_body",
                    "Expected (else <stmt>...) clause in if statement", "(else ...)"));
                ok = false;
            } else {
                stmt.else_body.reserve(else_clause.items.size() - 1);
                for (size_t i = 1; i < else_clause.items.size(); ++i) {
                    Stmt s;
                    if (decode_stmt_sexpr(else_clause.items[i],
                                          path + ".else_body[" + std::to_string(i - 1) + "]",
                                          depth + 1,
                                          s,
                                          diags)) {
                        stmt.else_body.push_back(std::move(s));
                    } else {
                        ok = false;
                    }
                }
            }
        }
        if (!ok) {
            return false;
        }
        out = Stmt(std::move(stmt));
        return true;
    }

    if (head == "while") {
        if (node.items.size() < 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(while <cond> [(invariant ...)] [(decreases ...)] (body ...)) requires cond and body",
                ">= 2", std::to_string(node.items.size() - 1)));
            return false;
        }
        Stmt::While stmt;
        bool ok = decode_expr_sexpr(node.items[1], path + ".cond", depth + 1, stmt.cond, diags);
        bool seen_invariant = false;
        bool seen_decreases = false;
        bool seen_body = false;

        for (size_t i = 2; i < node.items.size(); ++i) {
            const auto& clause = node.items[i];
            if (clause.kind != SExpr::Kind::List || clause.items.empty() ||
                clause.items[0].kind != SExpr::Kind::Atom) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path,
                    "While clause must be a list starting with invariant, decreases, or body",
                    "(invariant|decreases|body ...)"));
                ok = false;
                continue;
            }
            const std::string& cname = clause.items[0].text;
            if (cname == "invariant") {
                if (seen_invariant) {
                    diags.push_back(make_diag(
                        ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".invariants",
                        "Duplicate (invariant ...) clause in while"));
                    ok = false;
                } else {
                    seen_invariant = true;
                    stmt.invariants.reserve(clause.items.size() - 1);
                    for (size_t j = 1; j < clause.items.size(); ++j) {
                        Expr inv;
                        if (decode_expr_sexpr(clause.items[j],
                                              path + ".invariants[" + std::to_string(j - 1) + "]",
                                              depth + 1,
                                              inv,
                                              diags)) {
                            stmt.invariants.push_back(std::move(inv));
                        } else {
                            ok = false;
                        }
                    }
                }
            } else if (cname == "decreases") {
                if (seen_decreases) {
                    diags.push_back(make_diag(
                        ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".decreases",
                        "Duplicate (decreases ...) clause in while"));
                    ok = false;
                } else if (clause.items.size() != 2) {
                    diags.push_back(make_diag(
                        ErrorCode::ArityMismatch, "ArityMismatch", path + ".decreases",
                        "(decreases <expr>) expects exactly 1 argument", "1",
                        std::to_string(clause.items.size() - 1)));
                    ok = false;
                } else {
                    seen_decreases = true;
                    Expr dec;
                    if (decode_expr_sexpr(clause.items[1], path + ".decreases", depth + 1, dec, diags)) {
                        stmt.decreases = std::move(dec);
                    } else {
                        ok = false;
                    }
                }
            } else if (cname == "body") {
                if (seen_body) {
                    diags.push_back(make_diag(
                        ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".body",
                        "Duplicate (body ...) clause in while"));
                    ok = false;
                } else {
                    seen_body = true;
                    stmt.body.reserve(clause.items.size() - 1);
                    for (size_t j = 1; j < clause.items.size(); ++j) {
                        Stmt s;
                        if (decode_stmt_sexpr(clause.items[j],
                                              path + ".body[" + std::to_string(j - 1) + "]",
                                              depth + 1,
                                              s,
                                              diags)) {
                            stmt.body.push_back(std::move(s));
                        } else {
                            ok = false;
                        }
                    }
                }
            } else {
                diags.push_back(make_diag(
                    ErrorCode::UnknownAttr, "UnknownClause", path + "." + cname,
                    "Unknown while clause '" + cname + "'",
                    "invariant | decreases | body",
                    cname,
                    kWhileClauseVocab));
                ok = false;
            }
        }

        if (!seen_body) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".body",
                "While statement requires (body ...)", "(body ...)"));
            ok = false;
        }
        if (!ok) {
            return false;
        }
        out = Stmt(std::move(stmt));
        return true;
    }

    if (head == "ret") {
        if (node.items.size() > 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(ret [<expr>]) expects 0 or 1 argument", "0..1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Stmt::Return stmt;
        if (node.items.size() == 2) {
            Expr val;
            if (!decode_expr_sexpr(node.items[1], path + ".value", depth + 1, val, diags)) {
                return false;
            }
            stmt.value = std::move(val);
        }
        out = Stmt(std::move(stmt));
        return true;
    }

    if (head == "expr") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(expr <expr>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr expr;
        if (!decode_expr_sexpr(node.items[1], path + ".expr", depth + 1, expr, diags)) {
            return false;
        }
        out = Stmt(Stmt::ExprStmt{std::move(expr)});
        return true;
    }

    if (head == "field_set") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(field_set <var> <field> <expr>) expects 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string vname;
        std::string fname;
        Expr val;
        bool ok = expect_atom(node.items[1], path + ".var_name", vname, diags);
        ok = expect_atom(node.items[2], path + ".field_name", fname, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_field_set(std::move(vname), std::move(fname), std::move(val));
        return true;
    }

    if (head == "deref_set") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(deref_set <var> <expr>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string vname;
        Expr val;
        bool ok = expect_atom(node.items[1], path + ".var_name", vname, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_deref_assign(std::move(vname), std::move(val));
        return true;
    }

    if (head == "match") {
        if (node.items.size() < 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(match <scrutinee> (arm ...)...) requires scrutinee", ">= 1", "0"));
            return false;
        }
        Stmt::Match stmt;
        bool ok = decode_expr_sexpr(node.items[1], path + ".scrutinee", depth + 1, stmt.scrutinee, diags);
        stmt.arms.reserve(node.items.size() - 2);
        for (size_t i = 2; i < node.items.size(); ++i) {
            const auto& arm_node = node.items[i];
            const std::string apath = path + ".arms[" + std::to_string(i - 2) + "]";
            if (arm_node.kind != SExpr::Kind::List || arm_node.items.size() < 2 ||
                arm_node.items[0].kind != SExpr::Kind::Atom || arm_node.items[0].text != "arm") {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidMatchArm", apath,
                    "Match arm must have form (arm \"<variant>\" [<bind>] <stmt>...)",
                    "(arm \"<variant>\" ...)"));
                ok = false;
                continue;
            }
            MatchArm arm;
            bool a_ok = expect_string(arm_node.items[1], apath + ".variant_name", arm.variant_name, diags);
            size_t body_start = 2;
            if (arm_node.items.size() >= 3 && arm_node.items[2].kind == SExpr::Kind::Atom) {
                arm.bind_name = arm_node.items[2].text;
                body_start = 3;
            }
            arm.body.reserve(arm_node.items.size() - body_start);
            for (size_t k = body_start; k < arm_node.items.size(); ++k) {
                Stmt s;
                if (decode_stmt_sexpr(arm_node.items[k],
                                      apath + ".body[" + std::to_string(k - body_start) + "]",
                                      depth + 1, s, diags)) {
                    arm.body.push_back(std::move(s));
                } else {
                    a_ok = false;
                }
            }
            if (a_ok) {
                stmt.arms.push_back(std::move(arm));
            } else {
                ok = false;
            }
        }
        if (!ok) return false;
        out = Stmt(std::move(stmt));
        return true;
    }

    if (head == "slice_set") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(slice_set <var> <index> <value>) expects 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string vname;
        Expr idx;
        Expr val;
        bool ok = expect_atom(node.items[1], path + ".var_name", vname, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".index", depth + 1, idx, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_slice_set(std::move(vname), std::move(idx), std::move(val));
        return true;
    }

    if (head == "slice_store_u32_le" || head == "slice_store_u64_le") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <var> <offset> <value>) expects 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string vname;
        Expr ofs;
        Expr val;
        bool ok = expect_atom(node.items[1], path + ".var_name", vname, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".offset", depth + 1, ofs, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_slice_store_le(
            TelosType{head == "slice_store_u64_le" ? TypeKind::U64 : TypeKind::U32},
            std::move(vname), std::move(ofs), std::move(val));
        return true;
    }

    if (head == "slice_copy") {
        if (node.items.size() != 6) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(slice_copy <dst> <dst_ofs> <src> <src_ofs> <len>) expects 5 arguments", "5",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr dst, dst_ofs, src, src_ofs, len;
        bool ok = decode_expr_sexpr(node.items[1], path + ".dst", depth + 1, dst, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".dst_ofs", depth + 1, dst_ofs, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".src", depth + 1, src, diags) && ok;
        ok = decode_expr_sexpr(node.items[4], path + ".src_ofs", depth + 1, src_ofs, diags) && ok;
        ok = decode_expr_sexpr(node.items[5], path + ".len", depth + 1, len, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_slice_copy(
            std::move(dst), std::move(dst_ofs), std::move(src), std::move(src_ofs), std::move(len));
        return true;
    }

    if (head == "atomic_store") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(atomic_store <order> <target> <value>) expects 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        MemoryOrder ord = MemoryOrder::SeqCst;
        Expr tgt;
        Expr val;
        bool ok = expect_memory_order(node.items[1], path + ".order", ord, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".target", depth + 1, tgt, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_atomic_store(std::move(tgt), std::move(val), ord);
        return true;
    }

    if (head == "arena_reset") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(arena_reset <arena_var>) expects 1 variable name", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string vname;
        if (!expect_atom(node.items[1], path + ".var_name", vname, diags)) return false;
        out = Stmt::make_arena_reset(std::move(vname));
        return true;
    }

    if (head == "condvar_wait") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(condvar_wait <cv> <mutex>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr cv, mtx;
        bool ok = decode_expr_sexpr(node.items[1], path + ".condvar", depth + 1, cv, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".mutex", depth + 1, mtx, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_condvar_wait(std::move(cv), std::move(mtx));
        return true;
    }

    if (head == "condvar_notify_one" || head == "condvar_notify_all") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <cv>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr cv;
        if (!decode_expr_sexpr(node.items[1], path + ".condvar", depth + 1, cv, diags)) return false;
        out = Stmt::make_condvar_notify(std::move(cv), head == "condvar_notify_all");
        return true;
    }

    if (head == "with_read_lock" || head == "with_write_lock") {
        if (node.items.size() < 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <rwlock_expr> <guard_name> <stmts>...) requires rwlock_expr and guard_name",
                ">= 2", std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr rw_expr;
        std::string guard_name;
        bool ok = decode_expr_sexpr(node.items[1], path + ".rwlock_expr", depth + 1, rw_expr, diags);
        ok = expect_atom(node.items[2], path + ".guard_name", guard_name, diags) && ok;
        std::vector<Stmt> body;
        body.reserve(node.items.size() - 3);
        for (size_t i = 3; i < node.items.size(); ++i) {
            Stmt s;
            if (decode_stmt_sexpr(node.items[i],
                                  path + ".body[" + std::to_string(i - 3) + "]",
                                  depth + 1, s, diags)) {
                body.push_back(std::move(s));
            } else {
                ok = false;
            }
        }
        if (!ok) return false;
        out = (head == "with_read_lock")
                  ? Stmt::make_with_read_lock(std::move(rw_expr), std::move(guard_name), std::move(body))
                  : Stmt::make_with_write_lock(std::move(rw_expr), std::move(guard_name), std::move(body));
        return true;
    }

    if (head == "vec_set") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(vec_set <vec> <index> <value>) expects 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr v, idx, val;
        bool ok = decode_expr_sexpr(node.items[1], path + ".vec", depth + 1, v, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".index", depth + 1, idx, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_vec_set(std::move(v), std::move(idx), std::move(val));
        return true;
    }

    if (head == "vec_clear") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(vec_clear <vec>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr v;
        if (!decode_expr_sexpr(node.items[1], path + ".vec", depth + 1, v, diags)) return false;
        out = Stmt::make_vec_clear(std::move(v));
        return true;
    }

    if (head == "os_errno_set") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(os_errno_set <val>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr val;
        if (!decode_expr_sexpr(node.items[1], path + ".value", depth + 1, val, diags)) return false;
        out = Stmt::make_os_errno_set(std::move(val));
        return true;
    }

    if (head == "thread_yield") {
        if (node.items.size() != 1) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(thread_yield) takes 0 arguments", "0",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        out = Stmt::make_thread_yield();
        return true;
    }

    if (head == "aligned_free_bytes") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(aligned_free_bytes <ptr>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr p;
        if (!decode_expr_sexpr(node.items[1], path + ".ptr", depth + 1, p, diags)) return false;
        out = Stmt::make_aligned_free_bytes(std::move(p));
        return true;
    }

    if (head == "slice_fill") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(slice_fill <dst> <value>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr dst, val;
        bool ok = decode_expr_sexpr(node.items[1], path + ".dst", depth + 1, dst, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_slice_fill(std::move(dst), std::move(val));
        return true;
    }

    if (head == "vec_truncate") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(vec_truncate <vec> <new_len>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr v, nlen;
        bool ok = decode_expr_sexpr(node.items[1], path + ".vec", depth + 1, v, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".new_len", depth + 1, nlen, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_vec_truncate(std::move(v), std::move(nlen));
        return true;
    }

    if (head == "slice_store_u32_be" || head == "slice_store_u64_be") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <var> <offset> <value>) expects 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string vname;
        Expr ofs, val;
        bool ok = expect_atom(node.items[1], path + ".var_name", vname, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".offset", depth + 1, ofs, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_slice_store_be(
            TelosType{head == "slice_store_u64_be" ? TypeKind::U64 : TypeKind::U32},
            std::move(vname), std::move(ofs), std::move(val));
        return true;
    }

    if (head == "slice_store_u16_le" || head == "slice_store_u16_be") {
        if (node.items.size() != 4) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <var> <offset> <value>) expects 3 arguments", "3",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        std::string vname;
        Expr ofs, val;
        bool ok = expect_atom(node.items[1], path + ".var_name", vname, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".offset", depth + 1, ofs, diags) && ok;
        ok = decode_expr_sexpr(node.items[3], path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_slice_store_u16(
            head == "slice_store_u16_be", std::move(vname), std::move(ofs), std::move(val));
        return true;
    }

    if (head == "thread_sleep_ns") {
        if (node.items.size() != 2) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(thread_sleep_ns <ns>) expects 1 argument", "1",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr ns;
        if (!decode_expr_sexpr(node.items[1], path + ".ns", depth + 1, ns, diags)) return false;
        out = Stmt::make_thread_sleep_ns(std::move(ns));
        return true;
    }

    if (head == "raw_ptr_store_ptr") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(raw_ptr_store_ptr <ptr> <value>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr p, v;
        bool ok = decode_expr_sexpr(node.items[1], path + ".ptr", depth + 1, p, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".value", depth + 1, v, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_raw_ptr_store_ptr(std::move(p), std::move(v));
        return true;
    }

    if (head == "raw_ptr_store_u32" || head == "raw_ptr_store_u64") {
        if (node.items.size() != 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(" + head + " <ptr> <value>) expects 2 arguments", "2",
                std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr p, v;
        bool ok = decode_expr_sexpr(node.items[1], path + ".ptr", depth + 1, p, diags);
        ok = decode_expr_sexpr(node.items[2], path + ".value", depth + 1, v, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_raw_ptr_store_scalar(
            TelosType{head == "raw_ptr_store_u64" ? TypeKind::U64 : TypeKind::U32},
            std::move(p), std::move(v));
        return true;
    }

    if (head == "with_lock") {
        if (node.items.size() < 3) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch, "ArityMismatch", path,
                "(with_lock <mutex_expr> <guard_name> <stmts>...) requires mutex_expr and guard_name",
                ">= 2", std::to_string(node.items.size() - 1)));
            return false;
        }
        Expr mtx_expr;
        std::string guard_name;
        bool ok = decode_expr_sexpr(node.items[1], path + ".mutex_expr", depth + 1, mtx_expr, diags);
        ok = expect_atom(node.items[2], path + ".guard_name", guard_name, diags) && ok;
        std::vector<Stmt> body;
        body.reserve(node.items.size() - 3);
        for (size_t i = 3; i < node.items.size(); ++i) {
            Stmt s;
            if (decode_stmt_sexpr(node.items[i],
                                  path + ".body[" + std::to_string(i - 3) + "]",
                                  depth + 1, s, diags)) {
                body.push_back(std::move(s));
            } else {
                ok = false;
            }
        }
        if (!ok) return false;
        out = Stmt::make_with_lock(std::move(mtx_expr), std::move(guard_name), std::move(body));
        return true;
    }

    diags.push_back(make_diag(
        ErrorCode::UnknownOp,
        "UnknownStmtOp",
        path,
        "Unknown S-expr statement head '" + head + "' at line " + std::to_string(node.line),
        "let | set | if | while | ret | expr | field_set | deref_set | match | slice_set | slice_copy | atomic_store | with_lock",
        head,
        kStmtHeadVocab));
    return false;
}

bool decode_global_sexpr(const SExpr& node,
                         const std::string& path,
                         GlobalDecl& out,
                         std::vector<RepairDiagnostic>& diags) {
    if (node.items.size() != 5 && node.items.size() != 6) {
        diags.push_back(make_diag(
            ErrorCode::ArityMismatch, "ArityMismatch", path,
            "(global \"<id>\" \"<name>\" [(vis public|private)] <type> <init>) expects 4 or 5 arguments",
            "4 | 5", std::to_string(node.items.size() - 1)));
        return false;
    }
    bool ok = expect_string(node.items[1], path + ".id", out.id, diags);
    ok = expect_string(node.items[2], path + ".name", out.name, diags) && ok;
    if (node.items.size() == 5) {
        ok = decode_type_sexpr(node.items[3], path + ".type", out.type, diags) && ok;
        ok = decode_expr_sexpr(node.items[4], path + ".init", 1, out.init, diags) && ok;
    } else {
        const auto is_vis_list = [](const SExpr& s) {
            return s.kind == SExpr::Kind::List && !s.items.empty() &&
                   s.items[0].kind == SExpr::Kind::Atom && s.items[0].text == "vis";
        };
        if (is_vis_list(node.items[3])) {
            ok = decode_vis_clause(node.items[3], path, out.visibility, diags) && ok;
            ok = decode_type_sexpr(node.items[4], path + ".type", out.type, diags) && ok;
            ok = decode_expr_sexpr(node.items[5], path + ".init", 1, out.init, diags) && ok;
        } else if (is_vis_list(node.items[5])) {
            ok = decode_type_sexpr(node.items[3], path + ".type", out.type, diags) && ok;
            ok = decode_expr_sexpr(node.items[4], path + ".init", 1, out.init, diags) && ok;
            ok = decode_vis_clause(node.items[5], path, out.visibility, diags) && ok;
        } else {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError, "InvalidClause", path,
                "5-argument (global ...) must contain a (vis public|private) clause",
                "(vis public|private)"));
            ok = false;
        }
    }
    return ok;
}

bool decode_params_clause(const SExpr& clause,
                          const std::string& path,
                          std::vector<ParamDecl>& out,
                          std::vector<RepairDiagnostic>& diags) {
    bool ok = true;
    out.reserve(clause.items.size() - 1);
    for (size_t i = 1; i < clause.items.size(); ++i) {
        const auto& p = clause.items[i];
        const std::string p_path = path + ".params[" + std::to_string(i - 1) + "]";
        if (p.kind != SExpr::Kind::List || (p.items.size() != 2 && p.items.size() != 3)) {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError, "InvalidParam", p_path,
                "Parameter must have form (<name> <type>) or (<name> <type> (secret true|false))",
                "(<name> <type>) | (<name> <type> (secret true|false))"));
            ok = false;
            continue;
        }
        ParamDecl decl;
        bool p_ok = expect_atom(p.items[0], p_path + ".name", decl.name, diags);
        p_ok = decode_type_sexpr(p.items[1], p_path + ".type", decl.type, diags) && p_ok;
        if (p.items.size() == 3) {
            const auto& attr = p.items[2];
            if (attr.kind != SExpr::Kind::List || attr.items.empty() ||
                attr.items[0].kind != SExpr::Kind::Atom || attr.items[0].text != "secret") {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidParamAttr", p_path + ".secret",
                    "Optional 3rd item in parameter tuple must be (secret true|false)",
                    "(secret true|false)"));
                p_ok = false;
            } else if (attr.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", p_path + ".secret",
                    "(secret true|false) expects exactly 1 boolean argument",
                    "(secret true|false)"));
                p_ok = false;
            } else {
                std::string b;
                if (expect_atom(attr.items[1], p_path + ".secret", b, diags)) {
                    if (b == "true") {
                        decl.secret = true;
                    } else if (b == "false") {
                        decl.secret = false;
                    } else {
                        static constexpr std::array<std::string_view, 2> kBoolVocab = {
                            {"true", "false"}};
                        diags.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "InvalidBool", p_path + ".secret",
                            "Expected 'true' or 'false' in secret", "true | false", b, kBoolVocab));
                        p_ok = false;
                    }
                } else {
                    p_ok = false;
                }
            }
        }
        if (p_ok) {
            out.push_back(std::move(decl));
        } else {
            ok = false;
        }
    }
    return ok;
}

bool decode_effects_clause(const SExpr& clause,
                           const std::string& path,
                           uint32_t& out_effects,
                           std::vector<RepairDiagnostic>& diags) {
    out_effects = EffectBits::Pure;
    bool ok = true;
    for (size_t i = 1; i < clause.items.size(); ++i) {
        const std::string e_path = path + ".effects[" + std::to_string(i - 1) + "]";
        std::string name;
        if (!expect_atom(clause.items[i], e_path, name, diags)) {
            ok = false;
            continue;
        }
        const auto bit = name_to_effect_bit(name);
        if (!bit.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "UnknownEffect",
                e_path,
                "Unknown effect '" + name + "' at line " + std::to_string(clause.items[i].line),
                "valid effect name",
                name,
                kEffectVocab));
            ok = false;
            continue;
        }
        out_effects |= *bit;
    }
    return ok;
}

bool decode_extern_sexpr(const SExpr& node,
                         const std::string& path,
                         ExternFuncDecl& out,
                         std::vector<RepairDiagnostic>& diags) {
    if (node.items.size() < 2) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".id",
            "(extern \"<id>\" ...) requires symbol id string", "string"));
        return false;
    }
    bool ok = expect_string(node.items[1], path + ".id", out.id, diags);
    bool seen_c_name = false;
    bool seen_params = false;
    bool seen_ret = false;
    bool seen_effects = false;
    bool seen_taint = false;
    bool seen_typestate = false;
    bool seen_requires = false;
    bool seen_ensures = false;

    for (size_t i = 2; i < node.items.size(); ++i) {
        const auto& clause = node.items[i];
        if (clause.kind != SExpr::Kind::List || clause.items.empty() ||
            clause.items[0].kind != SExpr::Kind::Atom) {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError, "InvalidClause", path,
                "Extern clause must be a list starting with a clause name",
                "(c_name|params|ret|effects|taint|typestate|requires|ensures ...)"));
            ok = false;
            continue;
        }
        const std::string& cname = clause.items[0].text;
        if (cname == "c_name") {
            if (seen_c_name || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".c_name",
                    "(c_name \"<name>\") must appear once with 1 string argument"));
                ok = false;
            } else {
                seen_c_name = true;
                ok = expect_string(clause.items[1], path + ".c_name", out.c_name, diags) && ok;
            }
        } else if (cname == "params") {
            if (seen_params) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".params",
                    "Duplicate (params ...) clause in extern"));
                ok = false;
            } else {
                seen_params = true;
                ok = decode_params_clause(clause, path, out.params, diags) && ok;
            }
        } else if (cname == "ret") {
            if (seen_ret || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".ret_type",
                    "(ret <type>) must appear once with 1 type argument"));
                ok = false;
            } else {
                seen_ret = true;
                ok = decode_type_sexpr(clause.items[1], path + ".ret_type", out.ret_type, diags) && ok;
            }
        } else if (cname == "effects") {
            if (seen_effects) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".effects",
                    "Duplicate (effects ...) clause in extern"));
                ok = false;
            } else {
                seen_effects = true;
                ok = decode_effects_clause(clause, path, out.effects, diags) && ok;
            }
        } else if (cname == "taint") {
            if (seen_taint || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".taint_role",
                    "(taint source|sink|sanitizer) must appear once with 1 atom argument"));
                ok = false;
            } else {
                seen_taint = true;
                std::string role;
                if (expect_atom(clause.items[1], path + ".taint_role", role, diags)) {
                    const auto parsed = string_to_taint_role(role);
                    if (!parsed.has_value() || *parsed == TaintRole::None) {
                        diags.push_back(make_diag(
                            ErrorCode::EnumConstraintViolation, "UnknownTaintRole", path + ".taint_role",
                            "Unknown taint role '" + role + "'", "source | sink | sanitizer", role, kTaintRoleVocab));
                        ok = false;
                    } else {
                        out.taint_role = *parsed;
                    }
                } else {
                    ok = false;
                }
            }
        } else if (cname == "typestate") {
            if (seen_typestate || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".typestate_op",
                    "(typestate open|use|close) must appear once with 1 atom argument"));
                ok = false;
            } else {
                seen_typestate = true;
                std::string op;
                if (expect_atom(clause.items[1], path + ".typestate_op", op, diags)) {
                    const auto parsed = string_to_typestate_op(op);
                    if (!parsed.has_value() || *parsed == TypestateOp::None) {
                        diags.push_back(make_diag(
                            ErrorCode::EnumConstraintViolation, "UnknownTypestateOp", path + ".typestate_op",
                            "Unknown typestate op '" + op + "'", "open | use | close", op, kTypestateOpVocab));
                        ok = false;
                    } else {
                        out.typestate_op = *parsed;
                    }
                } else {
                    ok = false;
                }
            }
        } else if (cname == "requires") {
            if (seen_requires) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".requires",
                    "Duplicate (requires ...) clause in extern"));
                ok = false;
            } else {
                seen_requires = true;
                out.requires_exprs.reserve(clause.items.size() - 1);
                for (size_t j = 1; j < clause.items.size(); ++j) {
                    Expr e;
                    if (decode_expr_sexpr(clause.items[j],
                                          path + ".requires[" + std::to_string(j - 1) + "]",
                                          1,
                                          e,
                                          diags)) {
                        out.requires_exprs.push_back(std::move(e));
                    } else {
                        ok = false;
                    }
                }
            }
        } else if (cname == "ensures") {
            if (seen_ensures) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".ensures",
                    "Duplicate (ensures ...) clause in extern"));
                ok = false;
            } else {
                seen_ensures = true;
                out.ensures_exprs.reserve(clause.items.size() - 1);
                for (size_t j = 1; j < clause.items.size(); ++j) {
                    Expr e;
                    if (decode_expr_sexpr(clause.items[j],
                                          path + ".ensures[" + std::to_string(j - 1) + "]",
                                          1,
                                          e,
                                          diags)) {
                        out.ensures_exprs.push_back(std::move(e));
                    } else {
                        ok = false;
                    }
                }
            }
        } else {
            diags.push_back(make_diag(
                ErrorCode::UnknownAttr, "UnknownClause", path + "." + cname,
                "Unknown extern clause '" + cname + "'",
                "c_name | params | ret | effects | taint | typestate | requires | ensures",
                cname,
                kExternClauseVocab));
            ok = false;
        }
    }

    if (!seen_c_name) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".c_name",
            "Extern declaration requires (c_name \"...\")", "(c_name \"...\")"));
        ok = false;
    }
    if (!seen_ret) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".ret_type",
            "Extern declaration requires (ret <type>)", "(ret <type>)"));
        ok = false;
    }
    return ok;
}

bool decode_fn_sexpr(const SExpr& node,
                     const std::string& path,
                     FuncDecl& out,
                     std::vector<RepairDiagnostic>& diags) {
    if (node.items.size() < 2) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".id",
            "(fn \"<id>\" ...) requires symbol id string", "string"));
        return false;
    }
    bool ok = expect_string(node.items[1], path + ".id", out.id, diags);
    bool seen_name = false;
    bool seen_export_c = false;
    bool seen_constant_time = false;
    bool seen_vis = false;
    bool seen_type_params = false;
    bool seen_origin = false;
    bool seen_params = false;
    bool seen_ret = false;
    bool seen_effects = false;
    bool seen_taint = false;
    bool seen_typestate = false;
    bool seen_requires = false;
    bool seen_ensures = false;
    bool seen_decreases = false;
    bool seen_body = false;

    for (size_t i = 2; i < node.items.size(); ++i) {
        const auto& clause = node.items[i];
        if (clause.kind != SExpr::Kind::List || clause.items.empty() ||
            clause.items[0].kind != SExpr::Kind::Atom) {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError, "InvalidClause", path,
                "Function clause must be a list starting with a clause name"));
            ok = false;
            continue;
        }
        const std::string& cname = clause.items[0].text;
        if (cname == "name") {
            if (seen_name || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".name",
                    "(name \"<name>\") must appear once with 1 string argument"));
                ok = false;
            } else {
                seen_name = true;
                ok = expect_string(clause.items[1], path + ".name", out.name, diags) && ok;
            }
        } else if (cname == "export_c") {
            if (seen_export_c || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".export_c",
                    "(export_c true|false) must appear once with 1 boolean argument"));
                ok = false;
            } else {
                seen_export_c = true;
                std::string b;
                if (expect_atom(clause.items[1], path + ".export_c", b, diags)) {
                    if (b == "true") {
                        out.export_c = true;
                    } else if (b == "false") {
                        out.export_c = false;
                    } else {
                        static constexpr std::array<std::string_view, 2> kBoolVocab = {
                            {"true", "false"}};
                        diags.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "InvalidBool", path + ".export_c",
                            "Expected 'true' or 'false' in export_c", "true | false", b, kBoolVocab));
                        ok = false;
                    }
                } else {
                    ok = false;
                }
            }
        } else if (cname == "constant_time") {
            if (seen_constant_time || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".constant_time",
                    "(constant_time true|false) must appear once with 1 boolean argument"));
                ok = false;
            } else {
                seen_constant_time = true;
                std::string b;
                if (expect_atom(clause.items[1], path + ".constant_time", b, diags)) {
                    if (b == "true") {
                        out.constant_time = true;
                    } else if (b == "false") {
                        out.constant_time = false;
                    } else {
                        static constexpr std::array<std::string_view, 2> kBoolVocab = {
                            {"true", "false"}};
                        diags.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "InvalidBool", path + ".constant_time",
                            "Expected 'true' or 'false' in constant_time", "true | false", b, kBoolVocab));
                        ok = false;
                    }
                } else {
                    ok = false;
                }
            }
        } else if (cname == "vis") {
            if (seen_vis) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".visibility",
                    "Duplicate (vis ...) clause in fn"));
                ok = false;
            } else {
                seen_vis = true;
                if (decode_vis_clause(clause, path, out.visibility, diags)) {
                    out.visibility_explicit = true;
                } else {
                    ok = false;
                }
            }
        } else if (cname == "type_params") {
            if (seen_type_params) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".type_params",
                    "Duplicate (type_params ...) clause in fn"));
                ok = false;
            } else {
                seen_type_params = true;
                ok = decode_type_params_clause(clause, path, out.type_params, diags) && ok;
            }
        } else if (cname == "origin") {
            if (seen_origin || clause.items.size() != 4) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".origin",
                    "(origin \"<repo>\" \"<usr>\" \"<sym>\") must appear once with 3 strings"));
                ok = false;
            } else {
                seen_origin = true;
                LegacyOrigin orig;
                bool o_ok = expect_string(clause.items[1], path + ".origin.repo", orig.repo, diags);
                o_ok = expect_string(clause.items[2], path + ".origin.usr", orig.usr, diags) && o_ok;
                o_ok = expect_string(
                           clause.items[3], path + ".origin.legacy_symbol", orig.legacy_symbol, diags) &&
                       o_ok;
                if (o_ok) {
                    out.origin = std::move(orig);
                } else {
                    ok = false;
                }
            }
        } else if (cname == "params") {
            if (seen_params) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".params",
                    "Duplicate (params ...) clause in fn"));
                ok = false;
            } else {
                seen_params = true;
                ok = decode_params_clause(clause, path, out.params, diags) && ok;
            }
        } else if (cname == "ret") {
            if (seen_ret || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".ret_type",
                    "(ret <type>) must appear once with 1 type argument"));
                ok = false;
            } else {
                seen_ret = true;
                ok = decode_type_sexpr(clause.items[1], path + ".ret_type", out.ret_type, diags) && ok;
            }
        } else if (cname == "effects") {
            if (seen_effects) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".effects",
                    "Duplicate (effects ...) clause in fn"));
                ok = false;
            } else {
                seen_effects = true;
                ok = decode_effects_clause(clause, path, out.effects, diags) && ok;
            }
        } else if (cname == "taint") {
            if (seen_taint || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".taint_role",
                    "(taint source|sink|sanitizer) must appear once with 1 atom argument"));
                ok = false;
            } else {
                seen_taint = true;
                std::string role;
                if (expect_atom(clause.items[1], path + ".taint_role", role, diags)) {
                    const auto parsed = string_to_taint_role(role);
                    if (!parsed.has_value() || *parsed == TaintRole::None) {
                        diags.push_back(make_diag(
                            ErrorCode::EnumConstraintViolation, "UnknownTaintRole", path + ".taint_role",
                            "Unknown taint role '" + role + "'", "source | sink | sanitizer", role, kTaintRoleVocab));
                        ok = false;
                    } else {
                        out.taint_role = *parsed;
                    }
                } else {
                    ok = false;
                }
            }
        } else if (cname == "typestate") {
            if (seen_typestate || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".typestate_op",
                    "(typestate open|use|close) must appear once with 1 atom argument"));
                ok = false;
            } else {
                seen_typestate = true;
                std::string op;
                if (expect_atom(clause.items[1], path + ".typestate_op", op, diags)) {
                    const auto parsed = string_to_typestate_op(op);
                    if (!parsed.has_value() || *parsed == TypestateOp::None) {
                        diags.push_back(make_diag(
                            ErrorCode::EnumConstraintViolation, "UnknownTypestateOp", path + ".typestate_op",
                            "Unknown typestate op '" + op + "'", "open | use | close", op, kTypestateOpVocab));
                        ok = false;
                    } else {
                        out.typestate_op = *parsed;
                    }
                } else {
                    ok = false;
                }
            }
        } else if (cname == "requires") {
            if (seen_requires) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".requires",
                    "Duplicate (requires ...) clause in fn"));
                ok = false;
            } else {
                seen_requires = true;
                out.requires_exprs.reserve(clause.items.size() - 1);
                for (size_t j = 1; j < clause.items.size(); ++j) {
                    Expr e;
                    if (decode_expr_sexpr(clause.items[j],
                                          path + ".requires[" + std::to_string(j - 1) + "]",
                                          1,
                                          e,
                                          diags)) {
                        out.requires_exprs.push_back(std::move(e));
                    } else {
                        ok = false;
                    }
                }
            }
        } else if (cname == "ensures") {
            if (seen_ensures) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".ensures",
                    "Duplicate (ensures ...) clause in fn"));
                ok = false;
            } else {
                seen_ensures = true;
                out.ensures_exprs.reserve(clause.items.size() - 1);
                for (size_t j = 1; j < clause.items.size(); ++j) {
                    Expr e;
                    if (decode_expr_sexpr(clause.items[j],
                                          path + ".ensures[" + std::to_string(j - 1) + "]",
                                          1,
                                          e,
                                          diags)) {
                        out.ensures_exprs.push_back(std::move(e));
                    } else {
                        ok = false;
                    }
                }
            }
        } else if (cname == "decreases") {
            if (seen_decreases) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".decreases",
                    "Duplicate (decreases ...) clause in fn"));
                ok = false;
            } else if (clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::ArityMismatch, "ArityMismatch", path + ".decreases",
                    "(decreases <expr>) expects exactly 1 argument", "1",
                    std::to_string(clause.items.size() - 1)));
                ok = false;
            } else {
                seen_decreases = true;
                Expr dec;
                if (decode_expr_sexpr(clause.items[1], path + ".decreases", 1, dec, diags)) {
                    out.decreases_expr = std::move(dec);
                } else {
                    ok = false;
                }
            }
        } else if (cname == "body") {
            if (seen_body) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".body",
                    "Duplicate (body ...) clause in fn"));
                ok = false;
            } else {
                seen_body = true;
                out.body.reserve(clause.items.size() - 1);
                for (size_t j = 1; j < clause.items.size(); ++j) {
                    Stmt s;
                    if (decode_stmt_sexpr(clause.items[j],
                                          path + ".body[" + std::to_string(j - 1) + "]",
                                          1,
                                          s,
                                          diags)) {
                        out.body.push_back(std::move(s));
                    } else {
                        ok = false;
                    }
                }
            }
        } else {
            diags.push_back(make_diag(
                ErrorCode::UnknownAttr, "UnknownClause", path + "." + cname,
                "Unknown function clause '" + cname + "'",
                "name | export_c | constant_time | vis | type_params | origin | params | ret | effects | taint | typestate | requires | ensures | decreases | body",
                cname,
                kFnClauseVocab));
            ok = false;
        }
    }

    if (!seen_name) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".name",
            "Function declaration requires (name \"...\")", "(name \"...\")"));
        ok = false;
    }
    if (!seen_ret) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".ret_type",
            "Function declaration requires (ret <type>)", "(ret <type>)"));
        ok = false;
    }
    if (!seen_body) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".body",
            "Function declaration requires (body ...)", "(body ...)"));
        ok = false;
    }
    return ok;
}

bool decode_test_sexpr(const SExpr& node,
                       const std::string& path,
                       TestDecl& out,
                       std::vector<RepairDiagnostic>& diags) {
    if (node.items.size() < 2) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".id",
            "(test \"<id>\" ...) requires test id string", "string"));
        return false;
    }
    bool ok = expect_string(node.items[1], path + ".id", out.id, diags);
    bool seen_target = false;
    bool seen_synthesized = false;
    bool seen_args = false;
    bool seen_expect = false;

    for (size_t i = 2; i < node.items.size(); ++i) {
        const auto& clause = node.items[i];
        if (clause.kind != SExpr::Kind::List || clause.items.empty() ||
            clause.items[0].kind != SExpr::Kind::Atom) {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError, "InvalidClause", path,
                "Test clause must be a list starting with a clause name",
                "(target|synthesized|args|expect ...)"));
            ok = false;
            continue;
        }
        const std::string& cname = clause.items[0].text;
        if (cname == "target") {
            if (seen_target || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".target_fn_id",
                    "(target \"<fn_id>\") must appear once with 1 string argument"));
                ok = false;
            } else {
                seen_target = true;
                ok = expect_string(clause.items[1], path + ".target_fn_id", out.target_fn_id, diags) && ok;
                ok = check_qualified_name_format(out.target_fn_id, path + ".target_fn_id", diags) && ok;
            }
        } else if (cname == "synthesized") {
            if (seen_synthesized || clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "InvalidClause", path + ".synthesized",
                    "(synthesized true|false) must appear once with 1 boolean argument"));
                ok = false;
            } else {
                seen_synthesized = true;
                std::string b;
                if (expect_atom(clause.items[1], path + ".synthesized", b, diags)) {
                    if (b == "true") {
                        out.synthesized = true;
                    } else if (b == "false") {
                        out.synthesized = false;
                    } else {
                        static constexpr std::array<std::string_view, 2> kBoolVocab = {
                            {"true", "false"}};
                        diags.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "InvalidBool", path + ".synthesized",
                            "Expected 'true' or 'false' in synthesized", "true | false", b, kBoolVocab));
                        ok = false;
                    }
                } else {
                    ok = false;
                }
            }
        } else if (cname == "args") {
            if (seen_args) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".args",
                    "Duplicate (args ...) clause in test"));
                ok = false;
            } else {
                seen_args = true;
                out.args.reserve(clause.items.size() - 1);
                for (size_t j = 1; j < clause.items.size(); ++j) {
                    Expr e;
                    if (decode_expr_sexpr(clause.items[j],
                                          path + ".args[" + std::to_string(j - 1) + "]",
                                          1,
                                          e,
                                          diags)) {
                        out.args.push_back(std::move(e));
                    } else {
                        ok = false;
                    }
                }
            }
        } else if (cname == "expect") {
            if (seen_expect) {
                diags.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateClause", path + ".expected_ret",
                    "Duplicate (expect ...) clause in test"));
                ok = false;
            } else if (clause.items.size() != 2) {
                diags.push_back(make_diag(
                    ErrorCode::ArityMismatch, "ArityMismatch", path + ".expected_ret",
                    "(expect <expr>) expects exactly 1 argument", "1",
                    std::to_string(clause.items.size() - 1)));
                ok = false;
            } else {
                seen_expect = true;
                Expr exp;
                if (decode_expr_sexpr(clause.items[1], path + ".expected_ret", 1, exp, diags)) {
                    out.expected_ret = std::move(exp);
                } else {
                    ok = false;
                }
            }
        } else {
            diags.push_back(make_diag(
                ErrorCode::UnknownAttr, "UnknownClause", path + "." + cname,
                "Unknown test clause '" + cname + "'",
                "target | synthesized | args | expect",
                cname,
                kTestClauseVocab));
            ok = false;
        }
    }

    if (!seen_target) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".target_fn_id",
            "Test declaration requires (target \"...\")", "(target \"...\")"));
        ok = false;
    }
    return ok;
}

}  // namespace

// ============================================================================
// Public S-Expr & Auto-Detect API
// ============================================================================

std::string encode_sexpr(const TelosModule& mod) {
    std::string out;
    out.reserve(512);
    out.append("(module ");
    append_escaped_string(out, mod.module_name);

    const bool has_v13 = uses_v13_features(mod);
    const bool has_v12 = uses_v12_features(mod);
    const bool has_v11 = uses_v11_features(mod);
    const bool has_v10 = uses_v10_features(mod);
    const bool has_v9 = uses_v9_features(mod);
    const bool has_v8 = uses_v8_features(mod);
    const bool has_v7 = uses_v7_features(mod);
    const bool has_v6 = uses_v6_features(mod);
    const bool has_v5 = uses_v5_features(mod);
    const bool has_v4 = uses_v4_features(mod);
    const bool has_v3 = uses_v3_features(mod);
    const bool has_v2 = uses_v2_features(mod);
    const uint32_t inferred_ver =
        has_v13 ? 13U : (has_v12 ? 12U : (has_v11 ? 11U : (has_v10 ? 10U : (has_v9 ? 9U : (has_v8 ? 8U : (has_v7 ? 7U :
        (has_v6 ? 6U : (has_v5 ? 5U : (has_v4 ? 4U : (has_v3 ? 3U : (has_v2 ? 2U : 1U)))))))))));
    if (mod.ir_version != inferred_ver) {
        out.append("\n  (ir_version ");
        out.append(std::to_string(mod.ir_version));
        out.push_back(')');
    }

    for (const auto& imp : mod.imports) {
        out.append("\n  (import ");
        append_escaped_string(out, imp.module_name);
        if (!imp.alias.empty()) {
            out.append(" (as ");
            append_escaped_string(out, imp.alias);
            out.push_back(')');
        }
        if (!imp.symbols.empty()) {
            out.append(" (symbols");
            for (const auto& sym : imp.symbols) {
                out.push_back(' ');
                append_escaped_string(out, sym);
            }
            out.push_back(')');
        }
        out.push_back(')');
    }

    for (const auto& s : mod.structs) {
        out.append("\n  (struct ");
        append_escaped_string(out, s.name);
        if (s.visibility != Visibility::Private) {
            out.append(" (vis ");
            out.append(visibility_to_string(s.visibility));
            out.push_back(')');
        }
        if (!s.type_params.empty()) {
            out.append(" (type_params");
            for (const auto& tp : s.type_params) {
                out.push_back(' ');
                append_atom_or_string(out, tp);
            }
            out.push_back(')');
        }
        if (s.align_bytes > 0) {
            out.append(" (align ");
            out.append(std::to_string(s.align_bytes));
            out.push_back(')');
        }
        if (s.is_linear) {
            out.append(" (linear true)");
        }
        if (s.repr_c) {
            out.append(" (repr c)");
        }
        for (const auto& f : s.fields) {
            out.append(" (field ");
            out.append(f.name);
            out.push_back(' ');
            encode_type_sexpr(f.type, out);
            if (f.align_bytes > 0) {
                out.append(" (align ");
                out.append(std::to_string(f.align_bytes));
                out.push_back(')');
            }
            out.push_back(')');
        }
        if (!s.invariants.empty()) {
            out.append(" (invariant");
            for (const auto& inv : s.invariants) {
                out.push_back(' ');
                encode_expr_sexpr(inv, out);
            }
            out.push_back(')');
        }
        out.push_back(')');
    }

    for (const auto& e : mod.enums) {
        out.append("\n  (enum ");
        append_escaped_string(out, e.name);
        if (e.visibility != Visibility::Private) {
            out.append(" (vis ");
            out.append(visibility_to_string(e.visibility));
            out.push_back(')');
        }
        for (const auto& v : e.variants) {
            out.append(" (variant ");
            out.append(v.name);
            if (v.payload.has_value()) {
                out.push_back(' ');
                encode_type_sexpr(*v.payload, out);
            }
            out.push_back(')');
        }
        out.push_back(')');
    }

    for (const auto& g : mod.globals) {
        out.append("\n  (global ");
        append_escaped_string(out, g.id);
        out.push_back(' ');
        append_escaped_string(out, g.name);
        if (g.visibility != Visibility::Private) {
            out.append(" (vis ");
            out.append(visibility_to_string(g.visibility));
            out.push_back(')');
        }
        out.push_back(' ');
        encode_type_sexpr(g.type, out);
        out.push_back(' ');
        encode_expr_sexpr(g.init, out);
        out.push_back(')');
    }

    for (const auto& ext : mod.externs) {
        out.append("\n  (extern ");
        append_escaped_string(out, ext.id);
        out.append(" (c_name ");
        append_escaped_string(out, ext.c_name);
        out.append(") ");
        encode_params_sexpr(ext.params, out);
        out.append(" (ret ");
        encode_type_sexpr(ext.ret_type, out);
        out.append(") ");
        encode_effects_sexpr(ext.effects, out);
        if (ext.taint_role != TaintRole::None) {
            out.append(" (taint ");
            out.append(taint_role_to_string(ext.taint_role));
            out.push_back(')');
        }
        if (ext.typestate_op != TypestateOp::None) {
            out.append(" (typestate ");
            out.append(typestate_op_to_string(ext.typestate_op));
            out.push_back(')');
        }
        if (!ext.requires_exprs.empty()) {
            out.append("\n    (requires");
            for (const auto& req : ext.requires_exprs) {
                out.push_back(' ');
                encode_expr_sexpr(req, out);
            }
            out.push_back(')');
        }
        if (!ext.ensures_exprs.empty()) {
            out.append("\n    (ensures");
            for (const auto& ens : ext.ensures_exprs) {
                out.push_back(' ');
                encode_expr_sexpr(ens, out);
            }
            out.push_back(')');
        }
        out.push_back(')');
    }

    for (const auto& fn : mod.functions) {
        out.append("\n  (fn ");
        append_escaped_string(out, fn.id);
        out.append(" (name ");
        append_escaped_string(out, fn.name);
        out.append(") (export_c ");
        out.append(fn.export_c ? "true" : "false");
        out.append(") ");
        if (fn.constant_time) {
            out.append("(constant_time true) ");
        }
        if (fn.visibility != Visibility::Private ||
            (fn.export_c && (mod.ir_version >= 5 || fn.visibility_explicit))) {
            out.append("(vis ");
            out.append(visibility_to_string(fn.visibility));
            out.append(") ");
        }
        if (!fn.type_params.empty()) {
            out.append("(type_params");
            for (const auto& tp : fn.type_params) {
                out.push_back(' ');
                append_atom_or_string(out, tp);
            }
            out.append(") ");
        }
        if (fn.origin.has_value()) {
            out.append("(origin ");
            append_escaped_string(out, fn.origin->repo);
            out.push_back(' ');
            append_escaped_string(out, fn.origin->usr);
            out.push_back(' ');
            append_escaped_string(out, fn.origin->legacy_symbol);
            out.append(") ");
        }
        encode_params_sexpr(fn.params, out);
        out.append(" (ret ");
        encode_type_sexpr(fn.ret_type, out);
        out.append(") ");
        encode_effects_sexpr(fn.effects, out);
        if (fn.taint_role != TaintRole::None) {
            out.append(" (taint ");
            out.append(taint_role_to_string(fn.taint_role));
            out.push_back(')');
        }
        if (fn.typestate_op != TypestateOp::None) {
            out.append(" (typestate ");
            out.append(typestate_op_to_string(fn.typestate_op));
            out.push_back(')');
        }

        if (!fn.requires_exprs.empty()) {
            out.append("\n    (requires");
            for (const auto& req : fn.requires_exprs) {
                out.push_back(' ');
                encode_expr_sexpr(req, out);
            }
            out.push_back(')');
        }
        if (!fn.ensures_exprs.empty()) {
            out.append("\n    (ensures");
            for (const auto& ens : fn.ensures_exprs) {
                out.push_back(' ');
                encode_expr_sexpr(ens, out);
            }
            out.push_back(')');
        }
        if (fn.decreases_expr.has_value()) {
            out.append("\n    (decreases ");
            encode_expr_sexpr(*fn.decreases_expr, out);
            out.push_back(')');
        }

        out.append("\n    (body");
        for (const auto& stmt : fn.body) {
            out.push_back('\n');
            encode_stmt_sexpr(stmt, 6, out);
        }
        out.append("))");
    }

    for (const auto& t : mod.tests) {
        out.append("\n  (test ");
        append_escaped_string(out, t.id);
        out.append(" (target ");
        append_escaped_string(out, t.target_fn_id);
        out.push_back(')');
        if (t.synthesized) {
            out.append(" (synthesized true)");
        }
        out.append(" (args");
        for (const auto& arg : t.args) {
            out.push_back(' ');
            encode_expr_sexpr(arg, out);
        }
        out.push_back(')');
        if (t.expected_ret.has_value()) {
            out.append(" (expect ");
            encode_expr_sexpr(*t.expected_ret, out);
            out.push_back(')');
        }
        out.push_back(')');
    }

    out.push_back(')');
    return out;
}

std::string encode_expr_sexpr(const Expr& expr) {
    std::string out;
    encode_expr_sexpr_into(expr, out, 0);
    return out;
}

CodecResult<TelosModule> decode_sexpr(std::string_view sexpr) {
    CodecResult<TelosModule> res;
    if (sexpr.size() > kMaxWireBytes) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "InputTooLarge",
            "$",
            "S-expression input exceeds kMaxWireBytes (" + std::to_string(kMaxWireBytes) + ")",
            "<= " + std::to_string(kMaxWireBytes) + " bytes",
            std::to_string(sexpr.size()) + " bytes"));
        return res;
    }
    SExprParser parser(sexpr);
    SExpr root;
    if (!parser.parse_single(root, res.diagnostics)) {
        return res;
    }

    if (root.kind != SExpr::Kind::List || root.items.size() < 2 ||
        root.items[0].kind != SExpr::Kind::Atom || root.items[0].text != "module") {
        const std::string actual =
            (root.kind == SExpr::Kind::List && !root.items.empty() &&
             root.items[0].kind == SExpr::Kind::Atom)
                ? root.items[0].text
                : "invalid form";
        static constexpr std::array<std::string_view, 1> kModVocab = {{"module"}};
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "InvalidModuleRoot",
            "$",
            "Top-level S-expression must have form (module \"<name>\" <decl>...)",
            "(module \"<name>\" ...)",
            actual,
            kModVocab));
        return res;
    }

    std::optional<uint32_t> explicit_ir_version;
    expect_string(root.items[1], "$.module_name", res.value.module_name, res.diagnostics);

    for (size_t i = 2; i < root.items.size(); ++i) {
        const auto& decl = root.items[i];
        if (decl.kind != SExpr::Kind::List || decl.items.empty() ||
            decl.items[0].kind != SExpr::Kind::Atom) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::WireDecodeError,
                "InvalidTopLevelDecl",
                "$",
                "Top-level module entry must be (ir_version ...), (import ...), (struct ...), (enum ...), (global ...), (extern ...), (fn ...), or (test ...)",
                "(ir_version ...) | (import ...) | (struct ...) | (enum ...) | (global ...) | (extern ...) | (fn ...) | (test ...)"));
            continue;
        }
        const std::string& head = decl.items[0].text;
        if (head == "ir_version") {
            if (explicit_ir_version.has_value()) {
                res.diagnostics.push_back(make_diag(
                    ErrorCode::DuplicateDefinition,
                    "DuplicateClause",
                    "$.ir_version",
                    "Duplicate (ir_version ...) clause in module"));
                continue;
            }
            if (decl.items.size() != 2) {
                res.diagnostics.push_back(make_diag(
                    ErrorCode::ArityMismatch,
                    "ArityMismatch",
                    "$.ir_version",
                    "(ir_version <1..13>) expects exactly 1 integer argument",
                    "1",
                    std::to_string(decl.items.size() - 1)));
                continue;
            }
            int32_t v = 0;
            if (!parse_signed_int_atom(decl.items[1], "$.ir_version", "ir_version", v, res.diagnostics)) {
                continue;
            }
            if (v < 1 || v > static_cast<int32_t>(kMaxIrVersion)) {
                res.diagnostics.push_back(make_diag(
                    ErrorCode::EnumConstraintViolation,
                    "UnsupportedIrVersion",
                    "$.ir_version",
                    "Unsupported TelosIR version; expected 1..13",
                    "1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13",
                    std::to_string(v)));
                continue;
            }
            explicit_ir_version = static_cast<uint32_t>(v);
        } else if (head == "import") {
            ImportDecl imp;
            const std::string ipath =
                "$.imports[" + std::to_string(res.value.imports.size()) + "]";
            if (decode_import_sexpr(decl, ipath, imp, res.diagnostics)) {
                res.value.imports.push_back(std::move(imp));
            }
        } else if (head == "struct") {
            StructDecl sd;
            const std::string spath =
                "$.structs[" + std::to_string(res.value.structs.size()) + "]";
            if (decode_struct_sexpr(decl, spath, sd, res.diagnostics)) {
                res.value.structs.push_back(std::move(sd));
            }
        } else if (head == "enum") {
            EnumDecl ed;
            const std::string epath =
                "$.enums[" + std::to_string(res.value.enums.size()) + "]";
            if (decode_enum_sexpr(decl, epath, ed, res.diagnostics)) {
                res.value.enums.push_back(std::move(ed));
            }
        } else if (head == "global") {
            GlobalDecl gd;
            const std::string gpath =
                "$.globals[" + std::to_string(res.value.globals.size()) + "]";
            if (decode_global_sexpr(decl, gpath, gd, res.diagnostics)) {
                res.value.globals.push_back(std::move(gd));
            }
        } else if (head == "extern") {
            ExternFuncDecl ext;
            const std::string ext_path =
                "$.externs[" + std::to_string(res.value.externs.size()) + "]";
            if (decode_extern_sexpr(decl, ext_path, ext, res.diagnostics)) {
                res.value.externs.push_back(std::move(ext));
            }
        } else if (head == "fn") {
            FuncDecl fn;
            const std::string fn_path =
                "$.functions[" + std::to_string(res.value.functions.size()) + "]";
            if (decode_fn_sexpr(decl, fn_path, fn, res.diagnostics)) {
                res.value.functions.push_back(std::move(fn));
            }
        } else if (head == "test") {
            TestDecl td;
            const std::string test_path =
                "$.tests[" + std::to_string(res.value.tests.size()) + "]";
            if (decode_test_sexpr(decl, test_path, td, res.diagnostics)) {
                res.value.tests.push_back(std::move(td));
            }
        } else {
            res.diagnostics.push_back(make_diag(
                ErrorCode::UnknownOp,
                "UnknownTopLevelDecl",
                "$",
                "Unknown top-level declaration '" + head + "'",
                "ir_version | import | struct | enum | global | extern | fn | test",
                head,
                kTopLevelDeclVocab));
        }
    }

    if (explicit_ir_version.has_value()) {
        res.value.ir_version = *explicit_ir_version;
    } else {
        res.value.ir_version =
            uses_v13_features(res.value)
                ? 13U
                : (uses_v12_features(res.value)
                       ? 12U
                       : (uses_v11_features(res.value)
                              ? 11U
                              : (uses_v10_features(res.value)
                                     ? 10U
                                     : (uses_v9_features(res.value)
                                            ? 9U
                                            : (uses_v8_features(res.value)
                                                   ? 8U
                                                   : (uses_v7_features(res.value)
                                                          ? 7U
                                                          : (uses_v6_features(res.value)
                                                                 ? 6U
                                                                 : (uses_v5_features(res.value)
                                                                        ? 5U
                                                                        : (uses_v4_features(res.value)
                                                                               ? 4U
                                                                               : (uses_v3_features(res.value)
                                                                                      ? 3U
                                                                                      : (uses_v2_features(res.value) ? 2U : 1U)))))))))));
    }

    if (res.value.ir_version >= 5) {
        for (auto& fn : res.value.functions) {
            if (fn.export_c && !fn.visibility_explicit) {
                fn.visibility = Visibility::Public;
            }
        }
    }

    res.ok = res.diagnostics.empty();
    if (!res.ok) {
        res.value = TelosModule{};
    }
    return res;
}

CodecResult<TelosModule> decode_telos_auto(std::string_view text) {
    if (text.size() > kMaxWireBytes) {
        CodecResult<TelosModule> res;
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "InputTooLarge",
            "$",
            "Input exceeds kMaxWireBytes (" + std::to_string(kMaxWireBytes) + ")",
            "<= " + std::to_string(kMaxWireBytes) + " bytes",
            std::to_string(text.size()) + " bytes"));
        return res;
    }
    size_t pos = 0;
    while (pos < text.size() && is_ws(text[pos])) {
        ++pos;
    }
    if (pos >= text.size()) {
        CodecResult<TelosModule> res;
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "EmptyInput",
            "$",
            "Empty TelosIR input; expected S-expression '(' or JSON '{'",
            "'(' or '{'"));
        return res;
    }
    if (text[pos] == '(' || text[pos] == ';') {
        return decode_sexpr(text);
    }
    if (text[pos] == '{') {
        return decode_json(text);
    }
    CodecResult<TelosModule> res;
    res.diagnostics.push_back(make_diag(
        ErrorCode::WireDecodeError,
        "UnrecognizedFormat",
        "$",
        std::string("Unrecognized TelosIR input starting with '") + text[pos] +
            "'; expected '(' (S-expr) or '{' (JSON)",
        "'(' or '{'",
        std::string(1, text[pos])));
    return res;
}

std::string sexpr_grammar_spec() {
    return R"spec(TelosIR v0.6 Canonical S-Expression Grammar
===========================================

module   := "(module" STRING ir_ver? decl* ")"
ir_ver   := "(ir_version" ("1" | "2" | "3" | "4" | "5" | "6") ")"
decl     := import | struct | enum | global | extern | fn | test

import   := "(import" STRING ("(as" STRING ")")? ("(symbols" STRING* ")")? ")"
vis      := "(vis" ("public" | "private") ")"
tparams  := "(type_params" IDENT+ ")"
targs    := "(type_args" type+ ")"
struct   := "(struct" STRING vis? tparams? ("(field" IDENT type ")")* ")"
enum     := "(enum" STRING vis? ("(variant" IDENT type? ")")* ")"
global   := "(global" STRING STRING vis? type expr ")"

extern   := "(extern" STRING
              "(c_name" STRING ")"
              "(params" param* ")"
              "(ret" type ")"
              "(effects" effect* ")"
              taint?
              typestate?
              requires?
              ensures?
            ")"

fn       := "(fn" STRING
              "(name" STRING ")"
              "(export_c" BOOL ")"
              ("(constant_time" BOOL ")")?
              vis?
              tparams?
              origin?
              "(params" param* ")"
              "(ret" type ")"
              "(effects" effect* ")"
              taint?
              typestate?
              requires?
              ensures?
              "(body" stmt* ")"
            ")"

test     := "(test" STRING
              "(target" STRING ")"
              ("(synthesized" BOOL ")")?
              "(args" expr* ")"
              ("(expect" expr ")")?
            ")"

origin    := "(origin" STRING STRING STRING ")"
taint     := "(taint" ("source" | "sink" | "sanitizer") ")"
typestate := "(typestate" ("open" | "use" | "close") ")"
requires  := "(requires" expr* ")"
ensures   := "(ensures" expr* ")"
param     := "(" IDENT type ("(secret" BOOL ")")? ")"

stmt     := "(let" IDENT type expr? ")"
          | "(set" IDENT expr ")"
          | "(field_set" IDENT IDENT expr ")"
          | "(deref_set" IDENT expr ")"
          | "(slice_set" IDENT expr expr ")"
          | "(slice_store_u32_le" IDENT expr expr ")"
          | "(slice_store_u64_le" IDENT expr expr ")"
          | "(slice_copy" expr expr expr expr expr ")"
          | "(atomic_store" mem_order expr expr ")"
          | "(with_lock" expr IDENT stmt* ")"
          | "(if" expr "(then" stmt* ")" ("(else" stmt* ")")? ")"
          | "(while" expr ("(invariant" expr* ")")? ("(decreases" expr ")")? "(body" stmt* ")" ")"
          | "(match" expr ("(arm" STRING IDENT? stmt* ")")* ")"
          | "(ret" expr? ")"
          | "(expr" expr ")"

expr     := "(bool" ("true" | "false") ")"
          | "(i32" INT32 ")"
          | "(i64" INT64 ")"
          | "(u32" UINT32 ")"
          | "(u64" UINT64 ")"
          | "(f32" FLOAT32 ")"
          | "(f64" FLOAT64 ")"
          | "(str_z" STRING ")"
          | "(var" IDENT ")"
          | "(" ("neg" | "not" | "~") expr ")"
          | "(" binop expr expr ")"
          | "(cast" type expr ")"
          | "(bitcast" type expr ")"
          | "(call" STRING targs? expr* ")"
          | "(struct_init" STRING targs? expr* ")"
          | "(field" expr IDENT ")"
          | "(enum_init" STRING STRING expr? ")"
          | "(ok" type type expr ")"
          | "(err" type type expr ")"
          | "(slice_len" expr ")"
          | "(slice_index" expr expr ")"
          | "(slice_load_u32_le" expr expr ")"
          | "(slice_load_u64_le" expr expr ")"
          | "(subslice" expr expr expr ")"
          | "(borrow" IDENT ")"
          | "(borrow_mut" IDENT ")"
          | "(deref" expr ")"
          | "(box_new" type expr ")"
          | "(buf_alloc" type expr ")"
          | "(buf_len" expr ")"
          | "(buf_as_slice" IDENT ")"
          | "(buf_as_mut_slice" IDENT ")"
          | "(mutex_new" type expr ")"
          | "(atomic_new" type expr ")"
          | "(atomic_load" mem_order expr ")"
          | "(atomic_fetch_add" mem_order expr expr ")"
          | "(atomic_cas" mem_order mem_order expr expr expr ")"
          | "(spawn" STRING expr* ")"
          | "(join" IDENT ")"

type     := "void" | "bool" | "i32" | "i64" | "u8" | "u32" | "u64" | "f32" | "f64" | "str_z"
          | "(struct" STRING ")"
          | "(enum" STRING ")"
          | "(result" type type ")"
          | "(slice" type ")"
          | "(mut_slice" type ")"
          | "(box" type ")"
          | "(buf" type ")"
          | "(mutex" type ")"
          | "(atomic" type ")"
          | "(thread_handle" type ")"
          | "(own" type ")"
          | "(ref" type ")"
          | "(mut_ref" type ")"
          | "(handle" STRING ")"
          | "(type_param" IDENT ")"
          | "(type_app" (IDENT | STRING) type+ ")"
effect    := "pure" | "read_mem" | "write_mem" | "alloc" | "lock" | "io" | "ffi" | "thread"
mem_order := "relaxed" | "acquire" | "release" | "acq_rel" | "seq_cst"
binop     := "add" | "sub" | "mul" | "div" | "%" | "&" | "|" | "^" | "<<" | ">>"
           | "eq" | "neq" | "lt" | "lte" | "gt" | "gte" | "and" | "or"
qualified := "alias::symbol_id_or_name" (cross-module references in call/spawn/var/struct/enum/struct_init/enum_init/test)
comments  := ";" to end of line
escapes   := \" \\ \n \t \r \0
limits    := max IR depth kMaxIrDepth = 128, max type depth kMaxTypeDepth = 16

Canonical Example (Hello, World!):
(module "hello"
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:main" (name "main") (export_c true) (params) (ret i32) (effects ffi io)
    (body
      (expr (call "extern:puts" (str_z "Hello, World!")))
      (ret (i32 0)))))
)spec";
}

}  // namespace telos
