#include "telos/codec.hpp"

#include "buffer_view.hpp"
#include "node.hpp"

#include <nlohmann/json.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <exception>
#include <limits>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace telos {

namespace {

using OrderedJson = nlohmann::ordered_json;
using Json = nlohmann::json;
using dendron::ErrorCode;
using dendron::synth::RepairDiagnostic;
using dendron::synth::SynthStage;

inline constexpr std::array<std::string_view, 29> kTypeVocab = {{
    "void", "bool", "i32", "i64", "u8", "str_z", "u32", "u64", "f32", "f64",
    "struct", "enum", "result", "slice", "own", "ref", "mut_ref", "handle", "linear_handle",
    "mut_slice", "box", "buf", "stack_buf", "arena", "mutex", "atomic", "thread_handle",
    "type_param", "type_app",
}};

inline constexpr std::array<std::string_view, 18> kCompoundTypeVocab = {{
    "struct", "enum", "result", "slice", "own", "ref", "mut_ref", "handle", "linear_handle",
    "mut_slice", "box", "buf", "stack_buf", "mutex", "atomic", "thread_handle",
    "type_param", "type_app",
}};

inline constexpr std::array<std::string_view, 4> kTaintRoleVocab = {{
    "none", "source", "sink", "sanitizer",
}};

inline constexpr std::array<std::string_view, 4> kTypestateOpVocab = {{
    "none", "open", "use", "close",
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

inline constexpr std::array<std::string_view, 3> kUnaryOpVocab = {{
    "neg", "not", "bit_not",
}};

inline constexpr std::array<std::string_view, 18> kBinaryOpVocab = {{
    "add", "sub", "mul", "div", "rem", "bit_and", "bit_or", "bit_xor", "shl", "shr",
    "eq", "neq", "lt", "lte", "gt", "gte", "and", "or",
}};

inline constexpr std::array<std::string_view, 43> kExprKindVocab = {{
    "lit_bool", "lit_i32", "lit_i64", "lit_str_z", "var", "unary", "binary", "call",
    "struct_init", "field_get", "enum_init", "ok", "err",
    "slice_len", "slice_index", "subslice", "slice_load_le", "borrow", "borrow_mut", "deref",
    "lit_u32", "lit_u64", "lit_f32", "lit_f64", "cast", "bitcast",
    "box_new", "buf_alloc", "stack_buf_zero",
    "arena_create", "arena_alloc", "arena_used", "arena_cap",
    "buf_len", "buf_as_slice", "buf_as_mut_slice",
    "mutex_new", "atomic_new", "atomic_load", "atomic_fetch_add", "atomic_cas",
    "spawn", "join",
}};

inline constexpr std::array<std::string_view, 15> kStmtKindVocab = {{
    "let", "assign", "if", "while", "return", "expr",
    "field_set", "deref_assign", "match",
    "slice_set", "slice_copy", "slice_store_le", "atomic_store", "with_lock", "arena_reset",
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

std::string format_nonfinite_f32(float v) {
    if (std::isinf(v)) {
        return std::signbit(v) ? "-Inf" : "Inf";
    }
    const uint32_t bits = std::bit_cast<uint32_t>(v);
    const uint32_t canon = std::bit_cast<uint32_t>(std::numeric_limits<float>::quiet_NaN());
    if (bits == canon) {
        return "NaN";
    }
    char buf[32];
    std::snprintf(buf, sizeof(buf), "nan:0x%08x", bits);
    return std::string(buf);
}

std::string format_nonfinite_f64(double v) {
    if (std::isinf(v)) {
        return std::signbit(v) ? "-Inf" : "Inf";
    }
    const uint64_t bits = std::bit_cast<uint64_t>(v);
    const uint64_t canon = std::bit_cast<uint64_t>(std::numeric_limits<double>::quiet_NaN());
    if (bits == canon) {
        return "NaN";
    }
    char buf[32];
    std::snprintf(buf, sizeof(buf), "nan:0x%016llx", static_cast<unsigned long long>(bits));
    return std::string(buf);
}

std::optional<float> parse_nonfinite_f32(std::string_view s) noexcept {
    if (s == "Inf" || s == "+Inf") return std::numeric_limits<float>::infinity();
    if (s == "-Inf") return -std::numeric_limits<float>::infinity();
    if (s == "NaN") return std::numeric_limits<float>::quiet_NaN();
    if (s.starts_with("nan:0x") && s.size() > 6) {
        uint32_t bits = 0;
        const auto [ptr, ec] = std::from_chars(s.data() + 6, s.data() + s.size(), bits, 16);
        if (ec == std::errc{} && ptr == s.data() + s.size()) {
            const float f = std::bit_cast<float>(bits);
            if (std::isnan(f)) return f;
        }
    }
    return std::nullopt;
}

std::optional<double> parse_nonfinite_f64(std::string_view s) noexcept {
    if (s == "Inf" || s == "+Inf") return std::numeric_limits<double>::infinity();
    if (s == "-Inf") return -std::numeric_limits<double>::infinity();
    if (s == "NaN") return std::numeric_limits<double>::quiet_NaN();
    if (s.starts_with("nan:0x") && s.size() > 6) {
        uint64_t bits = 0;
        const auto [ptr, ec] = std::from_chars(s.data() + 6, s.data() + s.size(), bits, 16);
        if (ec == std::errc{} && ptr == s.data() + s.size()) {
            const double d = std::bit_cast<double>(bits);
            if (std::isnan(d)) return d;
        }
    }
    return std::nullopt;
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

// Lightweight O(N) pre-parse bracket/brace nesting check so adversarial JSON
// cannot stack-overflow nlohmann::json::parse before IR depth enforcement.
bool check_raw_json_nesting(std::string_view input,
                            uint32_t max_raw_depth,
                            std::vector<RepairDiagnostic>& diags) {
    uint32_t depth = 0;
    bool in_string = false;
    bool escape = false;
    for (size_t i = 0; i < input.size(); ++i) {
        const char c = input[i];
        if (in_string) {
            if (escape) {
                escape = false;
            } else if (c == '\\') {
                escape = true;
            } else if (c == '"') {
                in_string = false;
            }
            continue;
        }
        if (c == '"') {
            in_string = true;
        } else if (c == '{' || c == '[') {
            ++depth;
            if (depth > max_raw_depth) {
                diags.push_back(make_diag(
                    ErrorCode::DepthLimitExceeded,
                    "DepthLimitExceeded",
                    "$",
                    "JSON nesting depth exceeds maximum allowed limit (" +
                        std::to_string(kMaxIrDepth) + ")",
                    "<= " + std::to_string(kMaxIrDepth),
                    std::to_string(depth)));
                return false;
            }
        } else if (c == '}' || c == ']') {
            if (depth > 0) {
                --depth;
            }
        }
    }
    return true;
}

// ============================================================================
// JSON Encoders (Deterministic Field Order)
// ============================================================================

OrderedJson encode_type_json(const TelosType& t) {
    if (is_primitive_kind(t.kind)) {
        return OrderedJson(std::string(primitive_type_to_string(t.kind)));
    }
    OrderedJson obj = OrderedJson::object();
    obj["kind"] = (t.kind == TypeKind::Handle && t.is_linear)
                      ? std::string("linear_handle")
                      : std::string(primitive_type_to_string(t.kind));
    switch (t.kind) {
        case TypeKind::Struct:
        case TypeKind::Enum:
        case TypeKind::Handle:
        case TypeKind::TypeParam:
            obj["name"] = t.name;
            break;
        case TypeKind::StackBuf:
            obj["elem"] = t.elem ? encode_type_json(*t.elem) : OrderedJson("void");
            obj["len"] = t.array_len;
            break;
        case TypeKind::TypeApp: {
            obj["name"] = t.name;
            OrderedJson targs = OrderedJson::array();
            for (const auto& ta : t.type_args) {
                targs.push_back(encode_type_json(ta));
            }
            obj["type_args"] = std::move(targs);
            break;
        }
        case TypeKind::Result:
            obj["ok"] = t.elem ? encode_type_json(*t.elem) : OrderedJson("void");
            obj["err"] = t.err_type ? encode_type_json(*t.err_type) : OrderedJson("void");
            break;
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
            obj["elem"] = t.elem ? encode_type_json(*t.elem) : OrderedJson("void");
            break;
        case TypeKind::FnPtr: {
            OrderedJson params = OrderedJson::array();
            for (const auto& pt : t.fn_params) {
                params.push_back(encode_type_json(pt));
            }
            obj["params"] = std::move(params);
            obj["ret"] = t.elem ? encode_type_json(*t.elem) : OrderedJson("void");
            OrderedJson effs = OrderedJson::array();
            for (const auto& ename : effects_to_names(t.fn_effects)) {
                effs.push_back(ename);
            }
            obj["effects"] = std::move(effs);
            break;
        }
        default:
            break;
    }
    return obj;
}

OrderedJson encode_import_json(const ImportDecl& imp) {
    OrderedJson obj = OrderedJson::object();
    obj["module_name"] = imp.module_name;
    if (!imp.alias.empty()) {
        obj["alias"] = imp.alias;
    }
    if (!imp.symbols.empty()) {
        OrderedJson syms = OrderedJson::array();
        for (const auto& s : imp.symbols) {
            syms.push_back(s);
        }
        obj["symbols"] = std::move(syms);
    }
    return obj;
}

OrderedJson encode_expr_json(const Expr& expr);

OrderedJson encode_struct_json(const StructDecl& s, bool emit_vis = false) {
    OrderedJson obj = OrderedJson::object();
    obj["name"] = s.name;
    if (emit_vis || s.visibility != Visibility::Private) {
        obj["visibility"] = std::string(visibility_to_string(s.visibility));
    }
    if (!s.type_params.empty()) {
        OrderedJson tparams = OrderedJson::array();
        for (const auto& tp : s.type_params) {
            tparams.push_back(tp);
        }
        obj["type_params"] = std::move(tparams);
    }
    if (s.align_bytes > 0) {
        obj["align"] = s.align_bytes;
    }
    if (s.is_linear) {
        obj["linear"] = true;
    }
    if (s.repr_c) {
        obj["repr_c"] = true;
    }
    OrderedJson fields = OrderedJson::array();
    for (const auto& f : s.fields) {
        OrderedJson fobj = OrderedJson::object();
        fobj["name"] = f.name;
        fobj["type"] = encode_type_json(f.type);
        if (f.align_bytes > 0) {
            fobj["align"] = f.align_bytes;
        }
        fields.push_back(std::move(fobj));
    }
    obj["fields"] = std::move(fields);
    if (!s.invariants.empty()) {
        OrderedJson invs = OrderedJson::array();
        for (const auto& inv : s.invariants) {
            invs.push_back(encode_expr_json(inv));
        }
        obj["invariants"] = std::move(invs);
    }
    return obj;
}

OrderedJson encode_enum_json(const EnumDecl& e, bool emit_vis = false) {
    OrderedJson obj = OrderedJson::object();
    obj["name"] = e.name;
    if (emit_vis || e.visibility != Visibility::Private) {
        obj["visibility"] = std::string(visibility_to_string(e.visibility));
    }
    OrderedJson variants = OrderedJson::array();
    for (const auto& v : e.variants) {
        OrderedJson vobj = OrderedJson::object();
        vobj["name"] = v.name;
        if (v.payload.has_value()) {
            vobj["payload"] = encode_type_json(*v.payload);
        }
        variants.push_back(std::move(vobj));
    }
    obj["variants"] = std::move(variants);
    return obj;
}

OrderedJson encode_expr_json(const Expr& expr) {
    return std::visit(
        [](const auto& node) -> OrderedJson {
            using T = std::decay_t<decltype(node)>;
            OrderedJson obj = OrderedJson::object();
            if constexpr (std::is_same_v<T, Expr::LitBool>) {
                obj["kind"] = "lit_bool";
                obj["value"] = node.value;
            } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                obj["kind"] = "lit_i32";
                obj["value"] = node.value;
            } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                obj["kind"] = "lit_i64";
                obj["value"] = node.value;
            } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                obj["kind"] = "lit_str_z";
                obj["value"] = node.value;
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                obj["kind"] = "var";
                obj["name"] = node.name;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                obj["kind"] = "unary";
                obj["op"] = std::string(unary_op_to_string(node.op));
                obj["operand"] = node.operand ? encode_expr_json(*node.operand) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                obj["kind"] = "binary";
                obj["op"] = std::string(binary_op_to_string(node.op));
                obj["lhs"] = node.lhs ? encode_expr_json(*node.lhs) : OrderedJson(nullptr);
                obj["rhs"] = node.rhs ? encode_expr_json(*node.rhs) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                obj["kind"] = "call";
                obj["callee_id"] = node.callee_id;
                if (!node.type_args.empty()) {
                    OrderedJson targs = OrderedJson::array();
                    for (const auto& ta : node.type_args) {
                        targs.push_back(encode_type_json(ta));
                    }
                    obj["type_args"] = std::move(targs);
                }
                OrderedJson args = OrderedJson::array();
                for (const auto& arg : node.args) {
                    args.push_back(encode_expr_json(arg));
                }
                obj["args"] = std::move(args);
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                obj["kind"] = "struct_init";
                obj["type_name"] = node.type_name;
                if (!node.type_args.empty()) {
                    OrderedJson targs = OrderedJson::array();
                    for (const auto& ta : node.type_args) {
                        targs.push_back(encode_type_json(ta));
                    }
                    obj["type_args"] = std::move(targs);
                }
                OrderedJson vals = OrderedJson::array();
                for (const auto& fv : node.field_values) {
                    vals.push_back(encode_expr_json(fv));
                }
                obj["field_values"] = std::move(vals);
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                obj["kind"] = "field_get";
                obj["base"] = node.base ? encode_expr_json(*node.base) : OrderedJson(nullptr);
                obj["field_name"] = node.field_name;
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                obj["kind"] = "enum_init";
                obj["enum_name"] = node.enum_name;
                obj["variant_name"] = node.variant_name;
                if (node.payload) {
                    obj["payload"] = encode_expr_json(*node.payload);
                }
            } else if constexpr (std::is_same_v<T, Expr::OkExpr>) {
                obj["kind"] = "ok";
                obj["ok_type"] = encode_type_json(node.ok_type);
                obj["err_type"] = encode_type_json(node.err_type);
                obj["value"] = node.value ? encode_expr_json(*node.value) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::ErrExpr>) {
                obj["kind"] = "err";
                obj["ok_type"] = encode_type_json(node.ok_type);
                obj["err_type"] = encode_type_json(node.err_type);
                obj["value"] = node.value ? encode_expr_json(*node.value) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                obj["kind"] = "slice_len";
                obj["slice"] = node.slice ? encode_expr_json(*node.slice) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                obj["kind"] = "slice_index";
                obj["slice"] = node.slice ? encode_expr_json(*node.slice) : OrderedJson(nullptr);
                obj["index"] = node.index ? encode_expr_json(*node.index) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                obj["kind"] = "subslice";
                obj["slice"] = node.slice ? encode_expr_json(*node.slice) : OrderedJson(nullptr);
                obj["start"] = node.start ? encode_expr_json(*node.start) : OrderedJson(nullptr);
                obj["len"] = node.len ? encode_expr_json(*node.len) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                obj["kind"] = "slice_load_le";
                obj["target_type"] = encode_type_json(node.target_type);
                obj["slice"] = node.slice ? encode_expr_json(*node.slice) : OrderedJson(nullptr);
                obj["offset"] = node.offset ? encode_expr_json(*node.offset) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::Borrow>) {
                obj["kind"] = "borrow";
                obj["var_name"] = node.var_name;
            } else if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                obj["kind"] = "borrow_mut";
                obj["var_name"] = node.var_name;
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                obj["kind"] = "deref";
                obj["operand"] = node.operand ? encode_expr_json(*node.operand) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                obj["kind"] = "lit_u32";
                obj["value"] = node.value;
            } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                obj["kind"] = "lit_u64";
                obj["value"] = node.value;
            } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                obj["kind"] = "lit_f32";
                if (std::isfinite(node.value)) {
                    obj["value"] = static_cast<double>(node.value);
                } else {
                    obj["value"] = format_nonfinite_f32(node.value);
                }
            } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                obj["kind"] = "lit_f64";
                if (std::isfinite(node.value)) {
                    obj["value"] = node.value;
                } else {
                    obj["value"] = format_nonfinite_f64(node.value);
                }
            } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                obj["kind"] = "cast";
                obj["target_type"] = encode_type_json(node.target_type);
                obj["operand"] = node.operand ? encode_expr_json(*node.operand) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                obj["kind"] = "bitcast";
                obj["target_type"] = encode_type_json(node.target_type);
                obj["operand"] = node.operand ? encode_expr_json(*node.operand) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                obj["kind"] = "box_new";
                obj["elem_type"] = encode_type_json(node.elem_type);
                obj["value"] = node.value ? encode_expr_json(*node.value) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                obj["kind"] = "buf_alloc";
                obj["elem_type"] = encode_type_json(node.elem_type);
                obj["len"] = node.len ? encode_expr_json(*node.len) : OrderedJson(nullptr);
                if (node.align_bytes > 0) {
                    obj["align"] = node.align_bytes;
                }
            } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                obj["kind"] = "stack_buf_zero";
                obj["elem_type"] = encode_type_json(node.elem_type);
                obj["len"] = node.len;
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                obj["kind"] = "arena_create";
                obj["cap"] = node.cap ? encode_expr_json(*node.cap) : OrderedJson(nullptr);
                if (node.align_bytes > 0) {
                    obj["align"] = node.align_bytes;
                }
            } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                obj["kind"] = "arena_alloc";
                obj["var_name"] = node.var_name;
                obj["elem_type"] = encode_type_json(node.elem_type);
                obj["len"] = node.len ? encode_expr_json(*node.len) : OrderedJson(nullptr);
                if (node.align_bytes > 0) {
                    obj["align"] = node.align_bytes;
                }
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed>) {
                obj["kind"] = "arena_used";
                obj["arena"] = node.arena ? encode_expr_json(*node.arena) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCap>) {
                obj["kind"] = "arena_cap";
                obj["arena"] = node.arena ? encode_expr_json(*node.arena) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                obj["kind"] = "buf_len";
                obj["buf"] = node.buf ? encode_expr_json(*node.buf) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::BufAsSlice>) {
                obj["kind"] = "buf_as_slice";
                obj["var_name"] = node.var_name;
            } else if constexpr (std::is_same_v<T, Expr::BufAsMutSlice>) {
                obj["kind"] = "buf_as_mut_slice";
                obj["var_name"] = node.var_name;
            } else if constexpr (std::is_same_v<T, Expr::MutexNew>) {
                obj["kind"] = "mutex_new";
                obj["elem_type"] = encode_type_json(node.elem_type);
                obj["init"] = node.init ? encode_expr_json(*node.init) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::AtomicNew>) {
                obj["kind"] = "atomic_new";
                obj["elem_type"] = encode_type_json(node.elem_type);
                obj["init"] = node.init ? encode_expr_json(*node.init) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                obj["kind"] = "atomic_load";
                obj["target"] = node.target ? encode_expr_json(*node.target) : OrderedJson(nullptr);
                obj["order"] = std::string(memory_order_to_string(node.order));
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                obj["kind"] = "atomic_fetch_add";
                obj["target"] = node.target ? encode_expr_json(*node.target) : OrderedJson(nullptr);
                obj["delta"] = node.delta ? encode_expr_json(*node.delta) : OrderedJson(nullptr);
                obj["order"] = std::string(memory_order_to_string(node.order));
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                obj["kind"] = "atomic_cas";
                obj["target"] = node.target ? encode_expr_json(*node.target) : OrderedJson(nullptr);
                obj["expected"] = node.expected ? encode_expr_json(*node.expected) : OrderedJson(nullptr);
                obj["desired"] = node.desired ? encode_expr_json(*node.desired) : OrderedJson(nullptr);
                obj["success_order"] = std::string(memory_order_to_string(node.success_order));
                obj["failure_order"] = std::string(memory_order_to_string(node.failure_order));
            } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                obj["kind"] = "spawn";
                obj["callee_id"] = node.callee_id;
                OrderedJson args = OrderedJson::array();
                for (const auto& arg : node.args) {
                    args.push_back(encode_expr_json(arg));
                }
                obj["args"] = std::move(args);
            } else if constexpr (std::is_same_v<T, Expr::Join>) {
                obj["kind"] = "join";
                obj["handle_var"] = node.handle_var;
            } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                obj["kind"] = "fn_addr";
                obj["callee_id"] = node.callee_id;
            } else if constexpr (std::is_same_v<T, Expr::FnPtrNull>) {
                obj["kind"] = "fn_ptr_null";
                obj["fn_ptr_type"] = encode_type_json(node.fn_ptr_type);
            } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                obj["kind"] = "fn_ptr_is_null";
                obj["operand"] = node.operand ? encode_expr_json(*node.operand) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                obj["kind"] = "call_indirect";
                obj["callee"] = node.callee ? encode_expr_json(*node.callee) : OrderedJson(nullptr);
                OrderedJson args = OrderedJson::array();
                for (const auto& arg : node.args) {
                    args.push_back(encode_expr_json(arg));
                }
                obj["args"] = std::move(args);
            } else if constexpr (std::is_same_v<T, Expr::CondVarNew>) {
                obj["kind"] = "condvar_new";
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                obj["kind"] = "condvar_wait_timeout";
                obj["condvar"] = node.condvar ? encode_expr_json(*node.condvar) : OrderedJson(nullptr);
                obj["mutex"] = node.mutex ? encode_expr_json(*node.mutex) : OrderedJson(nullptr);
                obj["timeout_ns"] = node.timeout_ns ? encode_expr_json(*node.timeout_ns) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                obj["kind"] = "rwlock_new";
                obj["elem_type"] = encode_type_json(node.elem_type);
                obj["init"] = node.init ? encode_expr_json(*node.init) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                obj["kind"] = "arc_new";
                obj["elem_type"] = encode_type_json(node.elem_type);
                obj["value"] = node.value ? encode_expr_json(*node.value) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::ArcClone>) {
                obj["kind"] = "arc_clone";
                obj["arc"] = node.arc ? encode_expr_json(*node.arc) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                obj["kind"] = "arc_deref";
                obj["arc"] = node.arc ? encode_expr_json(*node.arc) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::ArcStrongCount>) {
                obj["kind"] = "arc_strong_count";
                obj["arc"] = node.arc ? encode_expr_json(*node.arc) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::ClockMonotonicNs>) {
                obj["kind"] = "clock_monotonic_ns";
            } else if constexpr (std::is_same_v<T, Expr::ClockRealtimeNs>) {
                obj["kind"] = "clock_realtime_ns";
            } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                obj["kind"] = "vec_new";
                obj["elem_type"] = encode_type_json(node.elem_type);
            } else if constexpr (std::is_same_v<T, Expr::VecLen>) {
                obj["kind"] = "vec_len";
                obj["vec"] = node.vec ? encode_expr_json(*node.vec) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::VecCap>) {
                obj["kind"] = "vec_cap";
                obj["vec"] = node.vec ? encode_expr_json(*node.vec) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                obj["kind"] = "vec_push";
                obj["vec"] = node.vec ? encode_expr_json(*node.vec) : OrderedJson(nullptr);
                obj["value"] = node.value ? encode_expr_json(*node.value) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::VecPop>) {
                obj["kind"] = "vec_pop";
                obj["vec"] = node.vec ? encode_expr_json(*node.vec) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::VecGet>) {
                obj["kind"] = "vec_get";
                obj["vec"] = node.vec ? encode_expr_json(*node.vec) : OrderedJson(nullptr);
                obj["index"] = node.index ? encode_expr_json(*node.index) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::VecBorrow>) {
                obj["kind"] = "vec_borrow";
                obj["vec"] = node.vec ? encode_expr_json(*node.vec) : OrderedJson(nullptr);
                obj["index"] = node.index ? encode_expr_json(*node.index) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::VecBorrowMut>) {
                obj["kind"] = "vec_borrow_mut";
                obj["vec"] = node.vec ? encode_expr_json(*node.vec) : OrderedJson(nullptr);
                obj["index"] = node.index ? encode_expr_json(*node.index) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::VecRemove>) {
                obj["kind"] = "vec_remove";
                obj["vec"] = node.vec ? encode_expr_json(*node.vec) : OrderedJson(nullptr);
                obj["index"] = node.index ? encode_expr_json(*node.index) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::VecAsSlice>) {
                obj["kind"] = "vec_as_slice";
                obj["vec"] = node.vec ? encode_expr_json(*node.vec) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::VecAsMutSlice>) {
                obj["kind"] = "vec_as_mut_slice";
                obj["vec"] = node.vec ? encode_expr_json(*node.vec) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                obj["kind"] = "arc_new_with_drop";
                obj["elem_type"] = encode_type_json(node.elem_type);
                obj["value"] = node.value ? encode_expr_json(*node.value) : OrderedJson(nullptr);
                obj["drop_fn"] = node.drop_fn ? encode_expr_json(*node.drop_fn) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                obj["kind"] = "arc_into_raw";
                obj["arc"] = node.arc ? encode_expr_json(*node.arc) : OrderedJson(nullptr);
                obj["tag"] = node.tag;
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw>) {
                obj["kind"] = "arc_from_raw";
                obj["elem_type"] = encode_type_json(node.elem_type);
                obj["raw"] = node.raw ? encode_expr_json(*node.raw) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::ArcBorrowRaw>) {
                obj["kind"] = "arc_borrow_raw";
                obj["elem_type"] = encode_type_json(node.elem_type);
                obj["raw"] = node.raw ? encode_expr_json(*node.raw) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::ArcCloneRaw>) {
                obj["kind"] = "arc_clone_raw";
                obj["elem_type"] = encode_type_json(node.elem_type);
                obj["raw"] = node.raw ? encode_expr_json(*node.raw) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                obj["kind"] = "atomic_fetch_sub";
                obj["order"] = std::string(memory_order_to_string(node.order));
                obj["target"] = node.target ? encode_expr_json(*node.target) : OrderedJson(nullptr);
                obj["delta"] = node.delta ? encode_expr_json(*node.delta) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                obj["kind"] = "atomic_swap";
                obj["order"] = std::string(memory_order_to_string(node.order));
                obj["target"] = node.target ? encode_expr_json(*node.target) : OrderedJson(nullptr);
                obj["value"] = node.value ? encode_expr_json(*node.value) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::HandleNull>) {
                obj["kind"] = "handle_null";
                obj["tag"] = node.tag;
            } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                obj["kind"] = "handle_is_null";
                obj["operand"] = node.operand ? encode_expr_json(*node.operand) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice>) {
                obj["kind"] = "raw_ptr_as_slice";
                obj["ptr"] = node.ptr ? encode_expr_json(*node.ptr) : OrderedJson(nullptr);
                obj["len"] = node.len ? encode_expr_json(*node.len) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                obj["kind"] = "raw_ptr_as_mut_slice";
                obj["ptr"] = node.ptr ? encode_expr_json(*node.ptr) : OrderedJson(nullptr);
                obj["len"] = node.len ? encode_expr_json(*node.len) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                obj["kind"] = "slice_as_raw_ptr";
                obj["slice"] = node.slice ? encode_expr_json(*node.slice) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::OsErrnoGet>) {
                obj["kind"] = "os_errno_get";
            } else if constexpr (std::is_same_v<T, Expr::CpuCount>) {
                obj["kind"] = "cpu_count";
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                obj["kind"] = "aligned_alloc_bytes";
                obj["align"] = node.align ? encode_expr_json(*node.align) : OrderedJson(nullptr);
                obj["size"] = node.size ? encode_expr_json(*node.size) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                obj["kind"] = "strz_as_slice";
                obj["operand"] = node.operand ? encode_expr_json(*node.operand) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp>) {
                obj["kind"] = "slice_cmp";
                obj["a"] = node.a ? encode_expr_json(*node.a) : OrderedJson(nullptr);
                obj["b"] = node.b ? encode_expr_json(*node.b) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::SliceEq>) {
                obj["kind"] = "slice_eq";
                obj["a"] = node.a ? encode_expr_json(*node.a) : OrderedJson(nullptr);
                obj["b"] = node.b ? encode_expr_json(*node.b) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                obj["kind"] = "slice_find_byte";
                obj["slice"] = node.slice ? encode_expr_json(*node.slice) : OrderedJson(nullptr);
                obj["needle"] = node.needle ? encode_expr_json(*node.needle) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                obj["kind"] = "vec_reserve";
                obj["vec"] = node.vec ? encode_expr_json(*node.vec) : OrderedJson(nullptr);
                obj["additional"] = node.additional ? encode_expr_json(*node.additional) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                obj["kind"] = "vec_extend_slice";
                obj["vec"] = node.vec ? encode_expr_json(*node.vec) : OrderedJson(nullptr);
                obj["src"] = node.src ? encode_expr_json(*node.src) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe>) {
                obj["kind"] = "slice_load_be";
                obj["target_type"] = encode_type_json(node.target_type);
                obj["slice"] = node.slice ? encode_expr_json(*node.slice) : OrderedJson(nullptr);
                obj["offset"] = node.offset ? encode_expr_json(*node.offset) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadU16>) {
                obj["kind"] = "slice_load_u16";
                obj["big_endian"] = node.big_endian;
                obj["slice"] = node.slice ? encode_expr_json(*node.slice) : OrderedJson(nullptr);
                obj["offset"] = node.offset ? encode_expr_json(*node.offset) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::VarAddrMut>) {
                obj["kind"] = "var_addr_mut";
                obj["var_name"] = node.var_name;
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                obj["kind"] = "raw_ptr_offset";
                obj["ptr"] = node.ptr ? encode_expr_json(*node.ptr) : OrderedJson(nullptr);
                obj["byte_offset"] = node.byte_offset ? encode_expr_json(*node.byte_offset) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                obj["kind"] = "raw_ptr_load_ptr";
                obj["ptr"] = node.ptr ? encode_expr_json(*node.ptr) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                obj["kind"] = "raw_ptr_load_scalar";
                obj["value_type"] = encode_type_json(node.value_type);
                obj["ptr"] = node.ptr ? encode_expr_json(*node.ptr) : OrderedJson(nullptr);
            } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                obj["kind"] = "sizeof_type";
                obj["target_type"] = encode_type_json(node.target_type);
            }
            return obj;
        },
        expr.node);
}

OrderedJson encode_stmt_json(const Stmt& stmt) {
    return std::visit(
        [](const auto& node) -> OrderedJson {
            using T = std::decay_t<decltype(node)>;
            OrderedJson obj = OrderedJson::object();
            if constexpr (std::is_same_v<T, Stmt::Let>) {
                obj["kind"] = "let";
                obj["name"] = node.name;
                obj["type"] = encode_type_json(node.type);
                if (node.init.has_value()) {
                    obj["init"] = encode_expr_json(*node.init);
                }
            } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                obj["kind"] = "assign";
                obj["name"] = node.name;
                obj["value"] = encode_expr_json(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::If>) {
                obj["kind"] = "if";
                obj["cond"] = encode_expr_json(node.cond);
                OrderedJson then_arr = OrderedJson::array();
                for (const auto& s : node.then_body) {
                    then_arr.push_back(encode_stmt_json(s));
                }
                obj["then_body"] = std::move(then_arr);
                OrderedJson else_arr = OrderedJson::array();
                for (const auto& s : node.else_body) {
                    else_arr.push_back(encode_stmt_json(s));
                }
                obj["else_body"] = std::move(else_arr);
            } else if constexpr (std::is_same_v<T, Stmt::While>) {
                obj["kind"] = "while";
                obj["cond"] = encode_expr_json(node.cond);
                OrderedJson inv_arr = OrderedJson::array();
                for (const auto& inv : node.invariants) {
                    inv_arr.push_back(encode_expr_json(inv));
                }
                obj["invariants"] = std::move(inv_arr);
                if (node.decreases.has_value()) {
                    obj["decreases"] = encode_expr_json(*node.decreases);
                }
                OrderedJson body_arr = OrderedJson::array();
                for (const auto& s : node.body) {
                    body_arr.push_back(encode_stmt_json(s));
                }
                obj["body"] = std::move(body_arr);
            } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                obj["kind"] = "return";
                if (node.value.has_value()) {
                    obj["value"] = encode_expr_json(*node.value);
                }
            } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                obj["kind"] = "expr";
                obj["expr"] = encode_expr_json(node.expr);
            } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                obj["kind"] = "field_set";
                obj["var_name"] = node.var_name;
                obj["field_name"] = node.field_name;
                obj["value"] = encode_expr_json(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                obj["kind"] = "deref_assign";
                obj["var_name"] = node.var_name;
                obj["value"] = encode_expr_json(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                obj["kind"] = "match";
                obj["scrutinee"] = encode_expr_json(node.scrutinee);
                OrderedJson arms_arr = OrderedJson::array();
                for (const auto& arm : node.arms) {
                    OrderedJson aobj = OrderedJson::object();
                    aobj["variant_name"] = arm.variant_name;
                    if (arm.bind_name.has_value()) {
                        aobj["bind_name"] = *arm.bind_name;
                    }
                    OrderedJson b_arr = OrderedJson::array();
                    for (const auto& s : arm.body) {
                        b_arr.push_back(encode_stmt_json(s));
                    }
                    aobj["body"] = std::move(b_arr);
                    arms_arr.push_back(std::move(aobj));
                }
                obj["arms"] = std::move(arms_arr);
            } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                obj["kind"] = "slice_set";
                obj["var_name"] = node.var_name;
                obj["index"] = encode_expr_json(node.index);
                obj["value"] = encode_expr_json(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                obj["kind"] = "slice_store_le";
                obj["value_type"] = encode_type_json(node.value_type);
                obj["var_name"] = node.var_name;
                obj["offset"] = encode_expr_json(node.offset);
                obj["value"] = encode_expr_json(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                obj["kind"] = "slice_copy";
                obj["dst"] = encode_expr_json(node.dst);
                obj["dst_ofs"] = encode_expr_json(node.dst_ofs);
                obj["src"] = encode_expr_json(node.src);
                obj["src_ofs"] = encode_expr_json(node.src_ofs);
                obj["len"] = encode_expr_json(node.len);
            } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                obj["kind"] = "atomic_store";
                obj["target"] = encode_expr_json(node.target);
                obj["value"] = encode_expr_json(node.value);
                obj["order"] = std::string(memory_order_to_string(node.order));
            } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                obj["kind"] = "with_lock";
                obj["mutex_expr"] = encode_expr_json(node.mutex_expr);
                obj["guard_name"] = node.guard_name;
                OrderedJson body_arr = OrderedJson::array();
                for (const auto& s : node.body) {
                    body_arr.push_back(encode_stmt_json(s));
                }
                obj["body"] = std::move(body_arr);
            } else if constexpr (std::is_same_v<T, Stmt::ArenaReset>) {
                obj["kind"] = "arena_reset";
                obj["var_name"] = node.var_name;
            } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                obj["kind"] = "condvar_wait";
                obj["condvar"] = encode_expr_json(node.condvar);
                obj["mutex"] = encode_expr_json(node.mutex);
            } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                obj["kind"] = node.all ? "condvar_notify_all" : "condvar_notify_one";
                obj["condvar"] = encode_expr_json(node.condvar);
            } else if constexpr (std::is_same_v<T, Stmt::WithReadLock>) {
                obj["kind"] = "with_read_lock";
                obj["rwlock_expr"] = encode_expr_json(node.rwlock_expr);
                obj["guard_name"] = node.guard_name;
                OrderedJson body_arr = OrderedJson::array();
                for (const auto& s : node.body) {
                    body_arr.push_back(encode_stmt_json(s));
                }
                obj["body"] = std::move(body_arr);
            } else if constexpr (std::is_same_v<T, Stmt::WithWriteLock>) {
                obj["kind"] = "with_write_lock";
                obj["rwlock_expr"] = encode_expr_json(node.rwlock_expr);
                obj["guard_name"] = node.guard_name;
                OrderedJson body_arr = OrderedJson::array();
                for (const auto& s : node.body) {
                    body_arr.push_back(encode_stmt_json(s));
                }
                obj["body"] = std::move(body_arr);
            } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                obj["kind"] = "vec_set";
                obj["vec"] = encode_expr_json(node.vec);
                obj["index"] = encode_expr_json(node.index);
                obj["value"] = encode_expr_json(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                obj["kind"] = "vec_clear";
                obj["vec"] = encode_expr_json(node.vec);
            } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                obj["kind"] = "os_errno_set";
                obj["value"] = encode_expr_json(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::ThreadYield>) {
                obj["kind"] = "thread_yield";
            } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                obj["kind"] = "aligned_free_bytes";
                obj["ptr"] = encode_expr_json(node.ptr);
            } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                obj["kind"] = "slice_fill";
                obj["dst"] = encode_expr_json(node.dst);
                obj["value"] = encode_expr_json(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                obj["kind"] = "vec_truncate";
                obj["vec"] = encode_expr_json(node.vec);
                obj["new_len"] = encode_expr_json(node.new_len);
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe>) {
                obj["kind"] = "slice_store_be";
                obj["value_type"] = encode_type_json(node.value_type);
                obj["var_name"] = node.var_name;
                obj["offset"] = encode_expr_json(node.offset);
                obj["value"] = encode_expr_json(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreU16>) {
                obj["kind"] = "slice_store_u16";
                obj["big_endian"] = node.big_endian;
                obj["var_name"] = node.var_name;
                obj["offset"] = encode_expr_json(node.offset);
                obj["value"] = encode_expr_json(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                obj["kind"] = "thread_sleep_ns";
                obj["ns"] = encode_expr_json(node.ns);
            } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr>) {
                obj["kind"] = "raw_ptr_store_ptr";
                obj["ptr"] = encode_expr_json(node.ptr);
                obj["value"] = encode_expr_json(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                obj["kind"] = "raw_ptr_store_scalar";
                obj["value_type"] = encode_type_json(node.value_type);
                obj["ptr"] = encode_expr_json(node.ptr);
                obj["value"] = encode_expr_json(node.value);
            }
            return obj;
        },
        stmt.node);
}

OrderedJson encode_global_json(const GlobalDecl& g, bool emit_vis = false) {
    OrderedJson obj = OrderedJson::object();
    obj["id"] = g.id;
    obj["name"] = g.name;
    if (emit_vis || g.visibility != Visibility::Private) {
        obj["visibility"] = std::string(visibility_to_string(g.visibility));
    }
    obj["type"] = encode_type_json(g.type);
    obj["init"] = encode_expr_json(g.init);
    return obj;
}

OrderedJson encode_param_json(const ParamDecl& p) {
    OrderedJson obj = OrderedJson::object();
    obj["name"] = p.name;
    obj["type"] = encode_type_json(p.type);
    if (p.secret) {
        obj["secret"] = true;
    }
    return obj;
}

OrderedJson encode_effects_json(uint32_t effects) {
    OrderedJson arr = OrderedJson::array();
    for (const auto& name : effects_to_names(effects)) {
        arr.push_back(name);
    }
    return arr;
}

OrderedJson encode_extern_json(const ExternFuncDecl& ext) {
    OrderedJson obj = OrderedJson::object();
    obj["id"] = ext.id;
    obj["c_name"] = ext.c_name;
    OrderedJson params = OrderedJson::array();
    for (const auto& p : ext.params) {
        params.push_back(encode_param_json(p));
    }
    obj["params"] = std::move(params);
    obj["ret_type"] = encode_type_json(ext.ret_type);
    obj["effects"] = encode_effects_json(ext.effects);
    if (ext.taint_role != TaintRole::None) {
        obj["taint_role"] = std::string(taint_role_to_string(ext.taint_role));
    }
    if (ext.typestate_op != TypestateOp::None) {
        obj["typestate_op"] = std::string(typestate_op_to_string(ext.typestate_op));
    }
    if (!ext.requires_exprs.empty()) {
        OrderedJson req = OrderedJson::array();
        for (const auto& e : ext.requires_exprs) {
            req.push_back(encode_expr_json(e));
        }
        obj["requires"] = std::move(req);
    }
    if (!ext.ensures_exprs.empty()) {
        OrderedJson ens = OrderedJson::array();
        for (const auto& e : ext.ensures_exprs) {
            ens.push_back(encode_expr_json(e));
        }
        obj["ensures"] = std::move(ens);
    }
    return obj;
}

OrderedJson encode_test_json(const TestDecl& test) {
    OrderedJson obj = OrderedJson::object();
    obj["id"] = test.id;
    obj["target_fn_id"] = test.target_fn_id;
    OrderedJson args = OrderedJson::array();
    for (const auto& arg : test.args) {
        args.push_back(encode_expr_json(arg));
    }
    obj["args"] = std::move(args);
    if (test.expected_ret.has_value()) {
        obj["expected_ret"] = encode_expr_json(*test.expected_ret);
    }
    obj["synthesized"] = test.synthesized;
    return obj;
}

OrderedJson encode_func_json(const FuncDecl& fn, bool emit_vis = false) {
    OrderedJson obj = OrderedJson::object();
    obj["id"] = fn.id;
    obj["name"] = fn.name;
    obj["export_c"] = fn.export_c;
    if (fn.constant_time) {
        obj["constant_time"] = true;
    }
    if (emit_vis || fn.visibility != Visibility::Private ||
        (fn.export_c && fn.visibility_explicit)) {
        obj["visibility"] = std::string(visibility_to_string(fn.visibility));
    }
    if (!fn.type_params.empty()) {
        OrderedJson tparams = OrderedJson::array();
        for (const auto& tp : fn.type_params) {
            tparams.push_back(tp);
        }
        obj["type_params"] = std::move(tparams);
    }
    OrderedJson params = OrderedJson::array();
    for (const auto& p : fn.params) {
        params.push_back(encode_param_json(p));
    }
    obj["params"] = std::move(params);
    obj["ret_type"] = encode_type_json(fn.ret_type);
    obj["effects"] = encode_effects_json(fn.effects);
    if (fn.taint_role != TaintRole::None) {
        obj["taint_role"] = std::string(taint_role_to_string(fn.taint_role));
    }
    if (fn.typestate_op != TypestateOp::None) {
        obj["typestate_op"] = std::string(typestate_op_to_string(fn.typestate_op));
    }
    if (fn.origin.has_value()) {
        OrderedJson orig = OrderedJson::object();
        orig["repo"] = fn.origin->repo;
        orig["usr"] = fn.origin->usr;
        orig["legacy_symbol"] = fn.origin->legacy_symbol;
        obj["origin"] = std::move(orig);
    }
    OrderedJson req = OrderedJson::array();
    for (const auto& e : fn.requires_exprs) {
        req.push_back(encode_expr_json(e));
    }
    obj["requires"] = std::move(req);
    OrderedJson ens = OrderedJson::array();
    for (const auto& e : fn.ensures_exprs) {
        ens.push_back(encode_expr_json(e));
    }
    obj["ensures"] = std::move(ens);
    if (fn.decreases_expr.has_value()) {
        obj["decreases"] = encode_expr_json(*fn.decreases_expr);
    }
    OrderedJson body = OrderedJson::array();
    for (const auto& s : fn.body) {
        body.push_back(encode_stmt_json(s));
    }
    obj["body"] = std::move(body);
    return obj;
}

// ============================================================================
// JSON Decoders (Strict Validation + RepairDiagnostics)
// ============================================================================

bool reject_unknown_keys(const Json& obj,
                         std::span<const std::string_view> allowed,
                         const std::string& path,
                         std::vector<RepairDiagnostic>& diags) {
    bool ok = true;
    for (auto it = obj.begin(); it != obj.end(); ++it) {
        const std::string& k = it.key();
        const bool found = std::any_of(
            allowed.begin(), allowed.end(), [&](std::string_view a) { return a == k; });
        if (!found) {
            diags.push_back(make_diag(
                ErrorCode::UnknownAttr,
                "UnknownField",
                path + "." + k,
                "Unknown field '" + k + "'",
                "known object field",
                k,
                allowed));
            ok = false;
        }
    }
    return ok;
}

bool decode_required_string(const Json& obj,
                            std::string_view key,
                            const std::string& path,
                            std::string& out,
                            std::vector<RepairDiagnostic>& diags) {
    const std::string key_str(key);
    const std::string field_path = path + "." + key_str;
    auto it = obj.find(key_str);
    if (it == obj.end()) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr,
            "MissingField",
            field_path,
            "Missing required string field '" + key_str + "'",
            "string"));
        return false;
    }
    if (!it->is_string()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            field_path,
            "Field '" + key_str + "' must be a string",
            "string",
            it->type_name()));
        return false;
    }
    out = it->get<std::string>();
    return true;
}

bool decode_type_value(const Json& val,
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
    if (val.is_string()) {
        const std::string s = val.get<std::string>();
        const auto parsed = string_to_type(s);
        if (!parsed.has_value() || !is_primitive_kind(parsed->kind)) {
            diags.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "UnknownType",
                path,
                "Unknown or non-primitive TelosType string '" + s + "'",
                "primitive TelosType string or compound type object",
                s,
                kTypeVocab));
            return false;
        }
        out = *parsed;
        return true;
    }
    if (!val.is_object()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            path,
            "TelosType must be a string or compound type object",
            "string | object",
            val.type_name()));
        return false;
    }
    std::string kind;
    if (!decode_required_string(val, "kind", path, kind, diags)) {
        return false;
    }
    if (kind == "struct" || kind == "enum" || kind == "handle" || kind == "linear_handle" ||
        kind == "type_param") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "name"}};
        bool ok = reject_unknown_keys(val, kKeys, path, diags);
        std::string name;
        ok = decode_required_string(val, "name", path, name, diags) && ok;
        if (ok && (kind == "struct" || kind == "enum")) {
            ok = check_qualified_name_format(name, path + ".name", diags) && ok;
        }
        if (!ok) return false;
        if (kind == "struct") {
            out = TelosType::make_struct(std::move(name));
        } else if (kind == "enum") {
            out = TelosType::make_enum(std::move(name));
        } else if (kind == "handle") {
            out = TelosType::make_handle(std::move(name));
        } else if (kind == "linear_handle") {
            out = TelosType::make_linear_handle(std::move(name));
        } else {
            out = TelosType::make_type_param(std::move(name));
        }
        return true;
    }
    if (kind == "stack_buf") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem", "len"}};
        bool ok = reject_unknown_keys(val, kKeys, path, diags);
        TelosType elem;
        auto it = val.find("elem");
        if (it == val.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".elem",
                "Compound type 'stack_buf' requires 'elem'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*it, path + ".elem", elem, diags, type_depth + 1) && ok;
        }
        uint64_t len = 0;
        auto lit = val.find("len");
        if (lit == val.end() || (!lit->is_number_unsigned() && (!lit->is_number_integer() || lit->get<int64_t>() < 0))) {
            diags.push_back(make_diag(
                lit == val.end() ? ErrorCode::MissingRequiredAttr : ErrorCode::AttrTypeMismatch,
                lit == val.end() ? "MissingField" : "TypeMismatch",
                path + ".len", "Compound type 'stack_buf' requires non-negative integer 'len'", "u64"));
            ok = false;
        } else {
            len = lit->get<uint64_t>();
        }
        if (!ok) return false;
        out = TelosType::make_stack_buf(std::move(elem), len);
        return true;
    }
    if (kind == "type_app") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "name", "type_args"}};
        bool ok = reject_unknown_keys(val, kKeys, path, diags);
        std::string name;
        ok = decode_required_string(val, "name", path, name, diags) && ok;
        if (ok) {
            ok = check_qualified_name_format(name, path + ".name", diags) && ok;
        }
        auto ta_it = val.find("type_args");
        std::vector<TelosType> targs;
        if (ta_it == val.end() || !ta_it->is_array()) {
            diags.push_back(make_diag(
                ta_it == val.end() ? ErrorCode::MissingRequiredAttr : ErrorCode::AttrTypeMismatch,
                ta_it == val.end() ? "MissingField" : "TypeMismatch",
                path + ".type_args",
                "type_app requires non-empty array 'type_args'",
                "array<TelosType>",
                ta_it == val.end() ? "missing" : ta_it->type_name()));
            ok = false;
        } else if (ta_it->empty()) {
            diags.push_back(make_diag(
                ErrorCode::ArityMismatch,
                "EmptyTypeArgs",
                path + ".type_args",
                "type_app 'type_args' must contain at least one type argument",
                ">= 1",
                "0"));
            ok = false;
        } else {
            targs.reserve(ta_it->size());
            for (size_t i = 0; i < ta_it->size(); ++i) {
                TelosType ta;
                if (decode_type_value((*ta_it)[i],
                                      path + ".type_args[" + std::to_string(i) + "]",
                                      ta,
                                      diags,
                                      type_depth + 1)) {
                    targs.push_back(std::move(ta));
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) return false;
        out = TelosType::make_type_app(std::move(name), std::move(targs));
        return true;
    }
    if (kind == "slice" || kind == "own" || kind == "ref" || kind == "mut_ref" ||
        kind == "mut_slice" || kind == "box" || kind == "buf" || kind == "mutex" ||
        kind == "atomic" || kind == "thread_handle" || kind == "rwlock" || kind == "arc" ||
        kind == "vec") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "elem"}};
        bool ok = reject_unknown_keys(val, kKeys, path, diags);
        auto it = val.find("elem");
        if (it == val.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".elem",
                "Compound type '" + kind + "' requires 'elem'", "TelosType"));
            return false;
        }
        TelosType elem;
        if (!decode_type_value(*it, path + ".elem", elem, diags, type_depth + 1)) {
            return false;
        }
        if (!ok) return false;
        if (kind == "slice") {
            out = TelosType::make_slice(std::move(elem));
        } else if (kind == "own") {
            out = TelosType::make_own(std::move(elem));
        } else if (kind == "ref") {
            out = TelosType::make_ref(std::move(elem));
        } else if (kind == "mut_ref") {
            out = TelosType::make_mut_ref(std::move(elem));
        } else if (kind == "mut_slice") {
            out = TelosType::make_mut_slice(std::move(elem));
        } else if (kind == "box") {
            out = TelosType::make_box(std::move(elem));
        } else if (kind == "buf") {
            out = TelosType::make_buf(std::move(elem));
        } else if (kind == "mutex") {
            out = TelosType::make_mutex(std::move(elem));
        } else if (kind == "atomic") {
            out = TelosType::make_atomic(std::move(elem));
        } else if (kind == "rwlock") {
            out = TelosType::make_rwlock(std::move(elem));
        } else if (kind == "arc") {
            out = TelosType::make_arc(std::move(elem));
        } else if (kind == "vec") {
            out = TelosType::make_vec(std::move(elem));
        } else {
            out = TelosType::make_thread_handle(std::move(elem));
        }
        return true;
    }
    if (kind == "fn_ptr") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "params", "ret", "effects"}};
        bool ok = reject_unknown_keys(val, kKeys, path, diags);
        std::vector<TelosType> fparams;
        if (auto pit = val.find("params"); pit != val.end()) {
            if (!pit->is_array()) {
                diags.push_back(make_diag(ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".params",
                                          "fn_ptr 'params' must be an array", "array", pit->type_name()));
                ok = false;
            } else {
                for (size_t i = 0; i < pit->size(); ++i) {
                    TelosType pt;
                    if (decode_type_value((*pit)[i], path + ".params[" + std::to_string(i) + "]", pt, diags, type_depth + 1)) {
                        fparams.push_back(std::move(pt));
                    } else {
                        ok = false;
                    }
                }
            }
        }
        TelosType fret{TypeKind::Void};
        if (auto rit = val.find("ret"); rit != val.end()) {
            ok = decode_type_value(*rit, path + ".ret", fret, diags, type_depth + 1) && ok;
        }
        uint32_t feffects = EffectBits::Pure;
        if (auto eit = val.find("effects"); eit != val.end()) {
            if (!eit->is_array()) {
                diags.push_back(make_diag(ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".effects",
                                          "fn_ptr 'effects' must be an array", "array", eit->type_name()));
                ok = false;
            } else {
                for (const auto& e : *eit) {
                    if (!e.is_string()) {
                        ok = false;
                        continue;
                    }
                    const auto bit = name_to_effect_bit(e.get<std::string>());
                    if (!bit.has_value()) {
                        ok = false;
                    } else {
                        feffects |= *bit;
                    }
                }
            }
        }
        if (!ok) return false;
        out = TelosType::make_fn_ptr(std::move(fparams), std::move(fret), feffects);
        return true;
    }
    if (kind == "result") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "ok", "err"}};
        bool ok = reject_unknown_keys(val, kKeys, path, diags);
        auto ok_it = val.find("ok");
        auto err_it = val.find("err");
        TelosType ok_t;
        TelosType err_t;
        if (ok_it == val.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".ok",
                "result type requires 'ok'", "TelosType"));
            ok = false;
        } else if (!decode_type_value(*ok_it, path + ".ok", ok_t, diags, type_depth + 1)) {
            ok = false;
        }
        if (err_it == val.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".err",
                "result type requires 'err'", "TelosType"));
            ok = false;
        } else if (!decode_type_value(*err_it, path + ".err", err_t, diags, type_depth + 1)) {
            ok = false;
        }
        if (!ok) return false;
        out = TelosType::make_result(std::move(ok_t), std::move(err_t));
        return true;
    }
    diags.push_back(make_diag(
        ErrorCode::EnumConstraintViolation,
        "UnknownType",
        path + ".kind",
        "Unknown compound TelosType kind '" + kind + "'",
        "struct | enum | result | slice | own | ref | mut_ref | handle | mut_slice | box | buf | mutex | atomic | thread_handle | type_param | type_app",
        kind,
        kCompoundTypeVocab));
    return false;
}

bool decode_type_params_json(const Json& obj,
                             const std::string& path,
                             std::vector<std::string>& out,
                             std::vector<RepairDiagnostic>& diags) {
    auto it = obj.find("type_params");
    if (it == obj.end() || it->is_null()) {
        return true;
    }
    const std::string tp_path = path + ".type_params";
    if (!it->is_array()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", tp_path,
            "Field 'type_params' must be an array of strings", "array<string>", it->type_name()));
        return false;
    }
    bool ok = true;
    out.reserve(it->size());
    for (size_t i = 0; i < it->size(); ++i) {
        if (!(*it)[i].is_string()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch",
                tp_path + "[" + std::to_string(i) + "]",
                "Type parameter name must be a string", "string", (*it)[i].type_name()));
            ok = false;
        } else {
            out.push_back((*it)[i].get<std::string>());
        }
    }
    return ok;
}

bool decode_type_args_json(const Json& obj,
                           const std::string& path,
                           std::vector<TelosType>& out,
                           std::vector<RepairDiagnostic>& diags) {
    auto it = obj.find("type_args");
    if (it == obj.end() || it->is_null()) {
        return true;
    }
    const std::string ta_path = path + ".type_args";
    if (!it->is_array()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", ta_path,
            "Field 'type_args' must be an array of TelosType", "array<TelosType>", it->type_name()));
        return false;
    }
    bool ok = true;
    out.reserve(it->size());
    for (size_t i = 0; i < it->size(); ++i) {
        TelosType ta;
        if (decode_type_value((*it)[i], ta_path + "[" + std::to_string(i) + "]", ta, diags, 0)) {
            out.push_back(std::move(ta));
        } else {
            ok = false;
        }
    }
    return ok;
}

bool decode_memory_order_field(const Json& obj,
                               std::string_view key,
                               const std::string& path,
                               MemoryOrder& out,
                               std::vector<RepairDiagnostic>& diags) {
    std::string s;
    if (!decode_required_string(obj, key, path, s, diags)) {
        return false;
    }
    const auto parsed = string_to_memory_order(s);
    if (!parsed.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::EnumConstraintViolation,
            "InvalidMemoryOrder",
            path + "." + std::string(key),
            "Unknown memory order '" + s + "'",
            "relaxed | acquire | release | acq_rel | seq_cst",
            s,
            kMemoryOrderVocab));
        return false;
    }
    out = *parsed;
    return true;
}

bool decode_taint_role_field(const Json& obj,
                             const std::string& path,
                             TaintRole& out,
                             std::vector<RepairDiagnostic>& diags) {
    out = TaintRole::None;
    auto it = obj.find("taint_role");
    if (it == obj.end() || it->is_null()) {
        return true;
    }
    const std::string field_path = path + ".taint_role";
    if (!it->is_string()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", field_path,
            "Field 'taint_role' must be a string", "none | source | sink | sanitizer", it->type_name()));
        return false;
    }
    const std::string s = it->get<std::string>();
    const auto parsed = string_to_taint_role(s);
    if (!parsed.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::EnumConstraintViolation, "UnknownTaintRole", field_path,
            "Unknown taint_role '" + s + "'", "none | source | sink | sanitizer", s, kTaintRoleVocab));
        return false;
    }
    out = *parsed;
    return true;
}

bool decode_typestate_op_field(const Json& obj,
                               const std::string& path,
                               TypestateOp& out,
                               std::vector<RepairDiagnostic>& diags) {
    out = TypestateOp::None;
    auto it = obj.find("typestate_op");
    if (it == obj.end() || it->is_null()) {
        return true;
    }
    const std::string field_path = path + ".typestate_op";
    if (!it->is_string()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", field_path,
            "Field 'typestate_op' must be a string", "none | open | use | close", it->type_name()));
        return false;
    }
    const std::string s = it->get<std::string>();
    const auto parsed = string_to_typestate_op(s);
    if (!parsed.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::EnumConstraintViolation, "UnknownTypestateOp", field_path,
            "Unknown typestate_op '" + s + "'", "none | open | use | close", s, kTypestateOpVocab));
        return false;
    }
    out = *parsed;
    return true;
}

bool decode_visibility_field(const Json& obj,
                             const std::string& path,
                             Visibility& out,
                             bool* out_explicit,
                             std::vector<RepairDiagnostic>& diags) {
    out = Visibility::Private;
    if (out_explicit != nullptr) {
        *out_explicit = false;
    }
    auto it = obj.find("visibility");
    if (it == obj.end() || it->is_null()) {
        return true;
    }
    const std::string field_path = path + ".visibility";
    if (!it->is_string()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", field_path,
            "Field 'visibility' must be a string", "private | public", it->type_name()));
        return false;
    }
    const std::string s = it->get<std::string>();
    const auto parsed = string_to_visibility(s);
    if (!parsed.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::EnumConstraintViolation, "UnknownVisibility", field_path,
            "Unknown visibility '" + s + "'", "private | public", s, kVisibilityVocab));
        return false;
    }
    out = *parsed;
    if (out_explicit != nullptr) {
        *out_explicit = true;
    }
    return true;
}

bool decode_import_json(const Json& j,
                        const std::string& path,
                        ImportDecl& out,
                        std::vector<RepairDiagnostic>& diags) {
    if (!j.is_object()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", path,
            "ImportDecl must be a JSON object", "object", j.type_name()));
        return false;
    }
    static constexpr std::array<std::string_view, 3> kKeys = {{"module_name", "alias", "symbols"}};
    bool ok = reject_unknown_keys(j, kKeys, path, diags);
    ok = decode_required_string(j, "module_name", path, out.module_name, diags) && ok;
    if (auto ait = j.find("alias"); ait != j.end() && !ait->is_null()) {
        if (!ait->is_string()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".alias",
                "Field 'alias' must be a string", "string", ait->type_name()));
            ok = false;
        } else {
            out.alias = ait->get<std::string>();
        }
    }
    if (auto sit = j.find("symbols"); sit != j.end() && !sit->is_null()) {
        if (!sit->is_array()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".symbols",
                "Field 'symbols' must be an array of strings", "array<string>", sit->type_name()));
            ok = false;
        } else {
            out.symbols.reserve(sit->size());
            for (size_t i = 0; i < sit->size(); ++i) {
                if (!(*sit)[i].is_string()) {
                    diags.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch, "TypeMismatch",
                        path + ".symbols[" + std::to_string(i) + "]",
                        "Imported symbol entry must be a string", "string", (*sit)[i].type_name()));
                    ok = false;
                } else {
                    out.symbols.push_back((*sit)[i].get<std::string>());
                }
            }
        }
    }
    return ok;
}

bool decode_expr_json(const Json& j,
                      const std::string& path,
                      uint32_t depth,
                      Expr& out,
                      std::vector<RepairDiagnostic>& diags);

bool decode_struct_json(const Json& j,
                        const std::string& path,
                        StructDecl& out,
                        std::vector<RepairDiagnostic>& diags) {
    if (!j.is_object()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", path,
            "StructDecl must be a JSON object", "object", j.type_name()));
        return false;
    }
    static constexpr std::array<std::string_view, 8> kKeys = {
        {"name", "fields", "visibility", "type_params", "align", "linear", "repr_c", "invariants"}};
    bool ok = reject_unknown_keys(j, kKeys, path, diags);
    ok = decode_required_string(j, "name", path, out.name, diags) && ok;
    ok = decode_visibility_field(j, path, out.visibility, nullptr, diags) && ok;
    ok = decode_type_params_json(j, path, out.type_params, diags) && ok;
    if (auto ait = j.find("align"); ait != j.end()) {
        if ((!ait->is_number_unsigned() && (!ait->is_number_integer() || ait->get<int64_t>() < 0)) ||
            ait->get<uint64_t>() > UINT32_MAX) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".align",
                "StructDecl 'align' must be a u32 integer", "u32", ait->type_name()));
            ok = false;
        } else {
            out.align_bytes = static_cast<uint32_t>(ait->get<uint64_t>());
        }
    }
    if (auto lit = j.find("linear"); lit != j.end()) {
        if (!lit->is_boolean()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".linear",
                "StructDecl 'linear' must be a boolean", "bool", lit->type_name()));
            ok = false;
        } else {
            out.is_linear = lit->get<bool>();
        }
    }
    if (auto rit = j.find("repr_c"); rit != j.end()) {
        if (!rit->is_boolean()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".repr_c",
                "StructDecl 'repr_c' must be a boolean", "bool", rit->type_name()));
            ok = false;
        } else {
            out.repr_c = rit->get<bool>();
        }
    }
    auto fit = j.find("fields");
    if (fit == j.end() || !fit->is_array()) {
        diags.push_back(make_diag(
            fit == j.end() ? ErrorCode::MissingRequiredAttr : ErrorCode::AttrTypeMismatch,
            fit == j.end() ? "MissingField" : "TypeMismatch",
            path + ".fields", "StructDecl requires array 'fields'", "array<FieldDecl>",
            fit == j.end() ? "missing" : fit->type_name()));
        return false;
    }
    static constexpr std::array<std::string_view, 3> kFieldKeys = {{"name", "type", "align"}};
    out.fields.reserve(fit->size());
    for (size_t i = 0; i < fit->size(); ++i) {
        const auto& f = (*fit)[i];
        const std::string fpath = path + ".fields[" + std::to_string(i) + "]";
        if (!f.is_object()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", fpath,
                "FieldDecl must be an object", "object", f.type_name()));
            ok = false;
            continue;
        }
        bool f_ok = reject_unknown_keys(f, kFieldKeys, fpath, diags);
        FieldDecl decl;
        f_ok = decode_required_string(f, "name", fpath, decl.name, diags) && f_ok;
        auto tit = f.find("type");
        if (tit == f.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", fpath + ".type",
                "FieldDecl requires 'type'", "TelosType"));
            f_ok = false;
        } else {
            f_ok = decode_type_value(*tit, fpath + ".type", decl.type, diags) && f_ok;
        }
        if (auto fait = f.find("align"); fait != f.end()) {
            if ((!fait->is_number_unsigned() && (!fait->is_number_integer() || fait->get<int64_t>() < 0)) ||
                fait->get<uint64_t>() > UINT32_MAX) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", fpath + ".align",
                    "FieldDecl 'align' must be a u32 integer", "u32", fait->type_name()));
                f_ok = false;
            } else {
                decl.align_bytes = static_cast<uint32_t>(fait->get<uint64_t>());
            }
        }
        if (f_ok) {
            out.fields.push_back(std::move(decl));
        } else {
            ok = false;
        }
    }
    if (auto inv_it = j.find("invariants"); inv_it != j.end()) {
        if (!inv_it->is_array()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".invariants",
                "StructDecl 'invariants' must be an array", "array<Expr>", inv_it->type_name()));
            ok = false;
        } else {
            out.invariants.reserve(inv_it->size());
            for (size_t i = 0; i < inv_it->size(); ++i) {
                Expr inv;
                if (decode_expr_json(
                        (*inv_it)[i], path + ".invariants[" + std::to_string(i) + "]",
                        0, inv, diags)) {
                    out.invariants.push_back(std::move(inv));
                } else {
                    ok = false;
                }
            }
        }
    }
    return ok;
}

bool decode_enum_json(const Json& j,
                      const std::string& path,
                      EnumDecl& out,
                      std::vector<RepairDiagnostic>& diags) {
    if (!j.is_object()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", path,
            "EnumDecl must be a JSON object", "object", j.type_name()));
        return false;
    }
    static constexpr std::array<std::string_view, 3> kKeys = {{"name", "variants", "visibility"}};
    bool ok = reject_unknown_keys(j, kKeys, path, diags);
    ok = decode_required_string(j, "name", path, out.name, diags) && ok;
    ok = decode_visibility_field(j, path, out.visibility, nullptr, diags) && ok;
    auto vit = j.find("variants");
    if (vit == j.end() || !vit->is_array()) {
        diags.push_back(make_diag(
            vit == j.end() ? ErrorCode::MissingRequiredAttr : ErrorCode::AttrTypeMismatch,
            vit == j.end() ? "MissingField" : "TypeMismatch",
            path + ".variants", "EnumDecl requires array 'variants'", "array<VariantDecl>",
            vit == j.end() ? "missing" : vit->type_name()));
        return false;
    }
    static constexpr std::array<std::string_view, 2> kVarKeys = {{"name", "payload"}};
    out.variants.reserve(vit->size());
    for (size_t i = 0; i < vit->size(); ++i) {
        const auto& v = (*vit)[i];
        const std::string vpath = path + ".variants[" + std::to_string(i) + "]";
        if (!v.is_object()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", vpath,
                "VariantDecl must be an object", "object", v.type_name()));
            ok = false;
            continue;
        }
        bool v_ok = reject_unknown_keys(v, kVarKeys, vpath, diags);
        VariantDecl decl;
        v_ok = decode_required_string(v, "name", vpath, decl.name, diags) && v_ok;
        auto pit = v.find("payload");
        if (pit != v.end() && !pit->is_null()) {
            TelosType pt;
            if (decode_type_value(*pit, vpath + ".payload", pt, diags)) {
                decl.payload = std::move(pt);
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

bool decode_effects_field(const Json& obj,
                          const std::string& path,
                          uint32_t& out_effects,
                          std::vector<RepairDiagnostic>& diags) {
    out_effects = EffectBits::Pure;
    auto it = obj.find("effects");
    if (it == obj.end()) {
        return true;
    }
    const std::string eff_path = path + ".effects";
    if (!it->is_array()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            eff_path,
            "Field 'effects' must be an array of effect names",
            "array<string>",
            it->type_name()));
        return false;
    }
    bool ok = true;
    for (size_t i = 0; i < it->size(); ++i) {
        const auto& elem = (*it)[i];
        const std::string elem_path = eff_path + "[" + std::to_string(i) + "]";
        if (!elem.is_string()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                elem_path,
                "Effect entry must be a string",
                "effect name string",
                elem.type_name()));
            ok = false;
            continue;
        }
        const std::string name = elem.get<std::string>();
        const auto bit = name_to_effect_bit(name);
        if (!bit.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "UnknownEffect",
                elem_path,
                "Unknown effect name '" + name + "'",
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

bool decode_i32_value(const Json& val,
                      const std::string& path,
                      int32_t& out,
                      std::vector<RepairDiagnostic>& diags) {
    if (!val.is_number_integer()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            path,
            "Expected signed 32-bit integer",
            "i32",
            val.type_name()));
        return false;
    }
    if (val.is_number_unsigned()) {
        const uint64_t u = val.get<uint64_t>();
        if (u > static_cast<uint64_t>(std::numeric_limits<int32_t>::max())) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "IntegerOutOfRange",
                path,
                "Integer value out of i32 range",
                "i32 [-2147483648..2147483647]",
                std::to_string(u)));
            return false;
        }
        out = static_cast<int32_t>(u);
        return true;
    }
    const int64_t v = val.get<int64_t>();
    if (v < std::numeric_limits<int32_t>::min() || v > std::numeric_limits<int32_t>::max()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "IntegerOutOfRange",
            path,
            "Integer value out of i32 range",
            "i32 [-2147483648..2147483647]",
            std::to_string(v)));
        return false;
    }
    out = static_cast<int32_t>(v);
    return true;
}

bool decode_i64_value(const Json& val,
                      const std::string& path,
                      int64_t& out,
                      std::vector<RepairDiagnostic>& diags) {
    if (!val.is_number_integer()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            path,
            "Expected signed 64-bit integer",
            "i64",
            val.type_name()));
        return false;
    }
    if (val.is_number_unsigned()) {
        const uint64_t u = val.get<uint64_t>();
        if (u > static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "IntegerOutOfRange",
                path,
                "Integer value out of signed i64 range",
                "i64",
                std::to_string(u)));
            return false;
        }
        out = static_cast<int64_t>(u);
        return true;
    }
    out = val.get<int64_t>();
    return true;
}

bool decode_u32_value(const Json& val,
                      const std::string& path,
                      uint32_t& out,
                      std::vector<RepairDiagnostic>& diags) {
    if (!val.is_number_integer()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", path,
            "Expected unsigned 32-bit integer", "u32", val.type_name()));
        return false;
    }
    if (val.is_number_unsigned()) {
        const uint64_t u = val.get<uint64_t>();
        if (u > std::numeric_limits<uint32_t>::max()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "IntegerOutOfRange", path,
                "Integer value out of u32 range", "u32 [0..4294967295]", std::to_string(u)));
            return false;
        }
        out = static_cast<uint32_t>(u);
        return true;
    }
    const int64_t v = val.get<int64_t>();
    if (v < 0 || v > static_cast<int64_t>(std::numeric_limits<uint32_t>::max())) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "IntegerOutOfRange", path,
            "Integer value out of u32 range", "u32 [0..4294967295]", std::to_string(v)));
        return false;
    }
    out = static_cast<uint32_t>(v);
    return true;
}

bool decode_u64_value(const Json& val,
                      const std::string& path,
                      uint64_t& out,
                      std::vector<RepairDiagnostic>& diags) {
    if (!val.is_number_integer()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", path,
            "Expected unsigned 64-bit integer", "u64", val.type_name()));
        return false;
    }
    if (val.is_number_unsigned()) {
        out = val.get<uint64_t>();
        return true;
    }
    const int64_t v = val.get<int64_t>();
    if (v < 0) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "IntegerOutOfRange", path,
            "Negative integer value out of u64 range", "u64 [0..18446744073709551615]",
            std::to_string(v)));
        return false;
    }
    out = static_cast<uint64_t>(v);
    return true;
}

bool decode_f32_value(const Json& val,
                      const std::string& path,
                      float& out,
                      std::vector<RepairDiagnostic>& diags) {
    if (val.is_string()) {
        const std::string s = val.get<std::string>();
        const auto nf = parse_nonfinite_f32(s);
        if (!nf.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "InvalidFloat", path,
                "Invalid non-finite f32 literal '" + s + "'", "f32 number | Inf | -Inf | NaN", s));
            return false;
        }
        out = *nf;
        return true;
    }
    if (!val.is_number()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", path,
            "Expected f32 number or non-finite string", "f32", val.type_name()));
        return false;
    }
    const double d = val.get<double>();
    const float f = static_cast<float>(d);
    if (!std::isfinite(f)) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "FloatOutOfRange", path,
            "Float literal overflows f32 finite range", "finite f32", val.dump()));
        return false;
    }
    out = f;
    return true;
}

bool decode_f64_value(const Json& val,
                      const std::string& path,
                      double& out,
                      std::vector<RepairDiagnostic>& diags) {
    if (val.is_string()) {
        const std::string s = val.get<std::string>();
        const auto nf = parse_nonfinite_f64(s);
        if (!nf.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "InvalidFloat", path,
                "Invalid non-finite f64 literal '" + s + "'", "f64 number | Inf | -Inf | NaN", s));
            return false;
        }
        out = *nf;
        return true;
    }
    if (!val.is_number()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", path,
            "Expected f64 number or non-finite string", "f64", val.type_name()));
        return false;
    }
    out = val.get<double>();
    return true;
}

bool decode_expr_json(const Json& j,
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
    if (!j.is_object()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            path,
            "Expression must be a JSON object",
            "object",
            j.type_name()));
        return false;
    }
    std::string kind;
    if (!decode_required_string(j, "kind", path, kind, diags)) {
        return false;
    }

    if (kind == "lit_bool") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("value");
        if (it == j.end() || !it->is_boolean()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                path + ".value",
                "lit_bool requires boolean 'value'",
                "bool",
                it == j.end() ? "missing" : it->type_name()));
            return false;
        }
        out = Expr::make_bool(it->get<bool>());
        return keys_ok;
    }

    if (kind == "lit_i32") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("value");
        if (it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr,
                "MissingField",
                path + ".value",
                "lit_i32 requires integer 'value'",
                "i32"));
            return false;
        }
        int32_t v = 0;
        if (!decode_i32_value(*it, path + ".value", v, diags)) {
            return false;
        }
        out = Expr::make_i32(v);
        return keys_ok;
    }

    if (kind == "lit_i64") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("value");
        if (it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr,
                "MissingField",
                path + ".value",
                "lit_i64 requires integer 'value'",
                "i64"));
            return false;
        }
        int64_t v = 0;
        if (!decode_i64_value(*it, path + ".value", v, diags)) {
            return false;
        }
        out = Expr::make_i64(v);
        return keys_ok;
    }

    if (kind == "lit_str_z") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string v;
        if (!decode_required_string(j, "value", path, v, diags)) {
            return false;
        }
        out = Expr::make_str_z(std::move(v));
        return keys_ok;
    }

    if (kind == "var") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "name"}};
        bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string name;
        if (!decode_required_string(j, "name", path, name, diags)) {
            return false;
        }
        keys_ok = check_qualified_name_format(name, path + ".name", diags) && keys_ok;
        out = Expr::make_var(std::move(name));
        return keys_ok;
    }

    if (kind == "unary") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "op", "operand"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string op_str;
        if (!decode_required_string(j, "op", path, op_str, diags)) {
            return false;
        }
        const auto op = string_to_unary_op(op_str);
        if (!op.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::UnknownOp,
                "UnknownUnaryOp",
                path + ".op",
                "Unknown unary operator '" + op_str + "'",
                "neg | not | bit_not",
                op_str,
                kUnaryOpVocab));
            return false;
        }
        auto it = j.find("operand");
        if (it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr,
                "MissingField",
                path + ".operand",
                "unary expression requires 'operand'",
                "Expr"));
            return false;
        }
        Expr operand;
        if (!decode_expr_json(*it, path + ".operand", depth + 1, operand, diags)) {
            return false;
        }
        out = Expr::make_unary(*op, std::move(operand));
        return keys_ok;
    }

    if (kind == "binary") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "op", "lhs", "rhs"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string op_str;
        if (!decode_required_string(j, "op", path, op_str, diags)) {
            return false;
        }
        const auto op = string_to_binary_op(op_str);
        if (!op.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::UnknownOp,
                "UnknownBinaryOp",
                path + ".op",
                "Unknown binary operator '" + op_str + "'",
                "valid binary op",
                op_str,
                kBinaryOpVocab));
            return false;
        }
        auto lhs_it = j.find("lhs");
        auto rhs_it = j.find("rhs");
        Expr lhs;
        Expr rhs;
        if (lhs_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".lhs",
                "binary expression requires 'lhs'", "Expr"));
            ok = false;
        } else if (!decode_expr_json(*lhs_it, path + ".lhs", depth + 1, lhs, diags)) {
            ok = false;
        }
        if (rhs_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".rhs",
                "binary expression requires 'rhs'", "Expr"));
            ok = false;
        } else if (!decode_expr_json(*rhs_it, path + ".rhs", depth + 1, rhs, diags)) {
            ok = false;
        }
        if (!ok) {
            return false;
        }
        out = Expr::make_binary(*op, std::move(lhs), std::move(rhs));
        return true;
    }

    if (kind == "call") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "callee_id", "args", "type_args"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string callee_id;
        if (!decode_required_string(j, "callee_id", path, callee_id, diags)) {
            return false;
        }
        ok = check_qualified_name_format(callee_id, path + ".callee_id", diags) && ok;
        std::vector<TelosType> type_args;
        ok = decode_type_args_json(j, path, type_args, diags) && ok;
        std::vector<Expr> args;
        auto it = j.find("args");
        if (it != j.end()) {
            if (!it->is_array()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch,
                    "TypeMismatch",
                    path + ".args",
                    "call 'args' must be an array",
                    "array<Expr>",
                    it->type_name()));
                return false;
            }
            args.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                Expr arg;
                if (!decode_expr_json(
                        (*it)[i], path + ".args[" + std::to_string(i) + "]", depth + 1, arg, diags)) {
                    ok = false;
                } else {
                    args.push_back(std::move(arg));
                }
            }
        }
        if (!ok) {
            return false;
        }
        out = Expr::make_call(std::move(callee_id), std::move(args), std::move(type_args));
        return true;
    }

    if (kind == "struct_init") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "type_name", "field_values", "type_args"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string type_name;
        ok = decode_required_string(j, "type_name", path, type_name, diags) && ok;
        ok = check_qualified_name_format(type_name, path + ".type_name", diags) && ok;
        std::vector<TelosType> type_args;
        ok = decode_type_args_json(j, path, type_args, diags) && ok;
        std::vector<Expr> vals;
        auto it = j.find("field_values");
        if (it != j.end()) {
            if (!it->is_array()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".field_values",
                    "struct_init 'field_values' must be an array", "array<Expr>", it->type_name()));
                return false;
            }
            vals.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                Expr fv;
                if (decode_expr_json(
                        (*it)[i], path + ".field_values[" + std::to_string(i) + "]", depth + 1, fv, diags)) {
                    vals.push_back(std::move(fv));
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) return false;
        out = Expr::make_struct_init(std::move(type_name), std::move(vals), std::move(type_args));
        return true;
    }

    if (kind == "field_get") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "base", "field_name"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string field_name;
        ok = decode_required_string(j, "field_name", path, field_name, diags) && ok;
        auto it = j.find("base");
        Expr base;
        if (it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".base",
                "field_get expression requires 'base'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*it, path + ".base", depth + 1, base, diags) && ok;
        }
        if (!ok) return false;
        out = Expr::make_field_get(std::move(base), std::move(field_name));
        return true;
    }

    if (kind == "enum_init") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "enum_name", "variant_name", "payload"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string enum_name;
        std::string variant_name;
        ok = decode_required_string(j, "enum_name", path, enum_name, diags) && ok;
        ok = check_qualified_name_format(enum_name, path + ".enum_name", diags) && ok;
        ok = decode_required_string(j, "variant_name", path, variant_name, diags) && ok;
        std::optional<Expr> payload;
        auto pit = j.find("payload");
        if (pit != j.end() && !pit->is_null()) {
            Expr p;
            if (decode_expr_json(*pit, path + ".payload", depth + 1, p, diags)) {
                payload = std::move(p);
            } else {
                ok = false;
            }
        }
        if (!ok) return false;
        out = Expr::make_enum_init(std::move(enum_name), std::move(variant_name), std::move(payload));
        return true;
    }

    if (kind == "ok" || kind == "err") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "ok_type", "err_type", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        TelosType ok_t;
        TelosType err_t;
        Expr val;
        auto ok_it = j.find("ok_type");
        if (ok_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".ok_type",
                kind + " expression requires 'ok_type'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*ok_it, path + ".ok_type", ok_t, diags, /*type_depth=*/1) && ok;
        }
        auto err_it = j.find("err_type");
        if (err_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".err_type",
                kind + " expression requires 'err_type'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*err_it, path + ".err_type", err_t, diags, /*type_depth=*/1) && ok;
        }
        auto val_it = j.find("value");
        if (val_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                kind + " expression requires 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*val_it, path + ".value", depth + 1, val, diags) && ok;
        }
        if (!ok) return false;
        out = (kind == "ok") ? Expr::make_ok(std::move(ok_t), std::move(err_t), std::move(val))
                             : Expr::make_err(std::move(ok_t), std::move(err_t), std::move(val));
        return true;
    }

    if (kind == "slice_len") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "slice"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("slice");
        Expr s;
        if (it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".slice",
                "slice_len expression requires 'slice'", "Expr"));
            return false;
        }
        ok = decode_expr_json(*it, path + ".slice", depth + 1, s, diags) && ok;
        if (!ok) return false;
        out = Expr::make_slice_len(std::move(s));
        return true;
    }

    if (kind == "slice_index") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "slice", "index"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr s;
        Expr idx;
        auto sit = j.find("slice");
        if (sit == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".slice",
                "slice_index expression requires 'slice'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*sit, path + ".slice", depth + 1, s, diags) && ok;
        }
        auto iit = j.find("index");
        if (iit == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".index",
                "slice_index expression requires 'index'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*iit, path + ".index", depth + 1, idx, diags) && ok;
        }
        if (!ok) return false;
        out = Expr::make_slice_index(std::move(s), std::move(idx));
        return true;
    }

    if (kind == "slice_load_le") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "target_type", "slice", "offset"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        TelosType target_t;
        Expr s;
        Expr ofs;
        auto tt_it = j.find("target_type");
        if (tt_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".target_type",
                "slice_load_le expression requires 'target_type'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*tt_it, path + ".target_type", target_t, diags) && ok;
        }
        auto sit = j.find("slice");
        if (sit == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".slice",
                "slice_load_le expression requires 'slice'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*sit, path + ".slice", depth + 1, s, diags) && ok;
        }
        auto oit = j.find("offset");
        if (oit == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".offset",
                "slice_load_le expression requires 'offset'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*oit, path + ".offset", depth + 1, ofs, diags) && ok;
        }
        if (!ok) return false;
        out = Expr::make_slice_load_le(std::move(target_t), std::move(s), std::move(ofs));
        return true;
    }

    if (kind == "subslice") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "slice", "start", "len"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr s;
        Expr st;
        Expr ln;
        auto sit = j.find("slice");
        if (sit == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".slice",
                "subslice expression requires 'slice'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*sit, path + ".slice", depth + 1, s, diags) && ok;
        }
        auto stit = j.find("start");
        if (stit == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".start",
                "subslice expression requires 'start'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*stit, path + ".start", depth + 1, st, diags) && ok;
        }
        auto lnit = j.find("len");
        if (lnit == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".len",
                "subslice expression requires 'len'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*lnit, path + ".len", depth + 1, ln, diags) && ok;
        }
        if (!ok) return false;
        out = Expr::make_subslice(std::move(s), std::move(st), std::move(ln));
        return true;
    }

    if (kind == "borrow" || kind == "borrow_mut") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "var_name"}};
        bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string var_name;
        if (!decode_required_string(j, "var_name", path, var_name, diags)) {
            return false;
        }
        keys_ok = check_qualified_name_format(var_name, path + ".var_name", diags) && keys_ok;
        out = (kind == "borrow") ? Expr::make_borrow(std::move(var_name))
                                 : Expr::make_borrow_mut(std::move(var_name));
        return keys_ok;
    }

    if (kind == "deref") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "operand"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("operand");
        Expr op;
        if (it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".operand",
                "deref expression requires 'operand'", "Expr"));
            return false;
        }
        ok = decode_expr_json(*it, path + ".operand", depth + 1, op, diags) && ok;
        if (!ok) return false;
        out = Expr::make_deref(std::move(op));
        return true;
    }

    if (kind == "lit_u32") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("value");
        if (it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "lit_u32 requires unsigned integer 'value'", "u32"));
            return false;
        }
        uint32_t v = 0;
        if (!decode_u32_value(*it, path + ".value", v, diags)) return false;
        out = Expr::make_u32(v);
        return keys_ok;
    }

    if (kind == "lit_u64") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("value");
        if (it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "lit_u64 requires unsigned integer 'value'", "u64"));
            return false;
        }
        uint64_t v = 0;
        if (!decode_u64_value(*it, path + ".value", v, diags)) return false;
        out = Expr::make_u64(v);
        return keys_ok;
    }

    if (kind == "lit_f32") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("value");
        if (it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "lit_f32 requires float 'value'", "f32"));
            return false;
        }
        float v = 0.0f;
        if (!decode_f32_value(*it, path + ".value", v, diags)) return false;
        out = Expr::make_f32(v);
        return keys_ok;
    }

    if (kind == "lit_f64") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("value");
        if (it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "lit_f64 requires float 'value'", "f64"));
            return false;
        }
        double v = 0.0;
        if (!decode_f64_value(*it, path + ".value", v, diags)) return false;
        out = Expr::make_f64(v);
        return keys_ok;
    }

    if (kind == "cast") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "target_type", "operand"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        TelosType target_t;
        Expr op;
        auto tt_it = j.find("target_type");
        if (tt_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".target_type",
                "cast expression requires 'target_type'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*tt_it, path + ".target_type", target_t, diags) && ok;
        }
        auto op_it = j.find("operand");
        if (op_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".operand",
                "cast expression requires 'operand'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*op_it, path + ".operand", depth + 1, op, diags) && ok;
        }
        if (!ok) return false;
        out = Expr::make_cast(std::move(target_t), std::move(op));
        return true;
    }

    if (kind == "bitcast") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "target_type", "operand"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        TelosType target_t;
        Expr op;
        auto tt_it = j.find("target_type");
        if (tt_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".target_type",
                "bitcast expression requires 'target_type'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*tt_it, path + ".target_type", target_t, diags) && ok;
        }
        auto op_it = j.find("operand");
        if (op_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".operand",
                "bitcast expression requires 'operand'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*op_it, path + ".operand", depth + 1, op, diags) && ok;
        }
        if (!ok) return false;
        out = Expr::make_bitcast(std::move(target_t), std::move(op));
        return true;
    }

    if (kind == "box_new") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem_type", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        TelosType elem_t;
        Expr val;
        auto et_it = j.find("elem_type");
        if (et_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".elem_type",
                "box_new requires 'elem_type'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*et_it, path + ".elem_type", elem_t, diags, /*type_depth=*/2) && ok;
        }
        auto val_it = j.find("value");
        if (val_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "box_new requires 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*val_it, path + ".value", depth + 1, val, diags) && ok;
        }
        if (!ok) return false;
        out = Expr::make_box_new(std::move(elem_t), std::move(val));
        return true;
    }

    if (kind == "buf_alloc") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "elem_type", "len", "align"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        TelosType elem_t;
        Expr len;
        uint32_t align_bytes = 0;
        auto et_it = j.find("elem_type");
        if (et_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".elem_type",
                "buf_alloc requires 'elem_type'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*et_it, path + ".elem_type", elem_t, diags, /*type_depth=*/2) && ok;
        }
        auto len_it = j.find("len");
        if (len_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".len",
                "buf_alloc requires 'len'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*len_it, path + ".len", depth + 1, len, diags) && ok;
        }
        if (auto ait = j.find("align"); ait != j.end()) {
            if ((!ait->is_number_unsigned() && (!ait->is_number_integer() || ait->get<int64_t>() < 0)) ||
                ait->get<uint64_t>() > UINT32_MAX) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".align",
                    "buf_alloc 'align' must be a u32 integer", "u32", ait->type_name()));
                ok = false;
            } else {
                align_bytes = static_cast<uint32_t>(ait->get<uint64_t>());
            }
        }
        if (!ok) return false;
        out = Expr::make_buf_alloc(std::move(elem_t), std::move(len), align_bytes);
        return true;
    }

    if (kind == "stack_buf_zero") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem_type", "len"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        TelosType elem_t;
        uint64_t len = 0;
        auto et_it = j.find("elem_type");
        if (et_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".elem_type",
                "stack_buf_zero requires 'elem_type'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*et_it, path + ".elem_type", elem_t, diags, /*type_depth=*/2) && ok;
        }
        auto len_it = j.find("len");
        if (len_it == j.end() ||
            (!len_it->is_number_unsigned() && (!len_it->is_number_integer() || len_it->get<int64_t>() < 0))) {
            diags.push_back(make_diag(
                len_it == j.end() ? ErrorCode::MissingRequiredAttr : ErrorCode::AttrTypeMismatch,
                len_it == j.end() ? "MissingField" : "TypeMismatch",
                path + ".len", "stack_buf_zero requires non-negative integer 'len'", "u64"));
            ok = false;
        } else {
            len = len_it->get<uint64_t>();
        }
        if (!ok) return false;
        out = Expr::make_stack_buf_zero(std::move(elem_t), len);
        return true;
    }

    if (kind == "arena_create") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "cap", "align"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr cap;
        auto cap_it = j.find("cap");
        if (cap_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".cap",
                "arena_create requires 'cap'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*cap_it, path + ".cap", depth + 1, cap, diags) && ok;
        }
        uint32_t align_bytes = 0;
        if (auto al_it = j.find("align"); al_it != j.end() && !al_it->is_null()) {
            if (!al_it->is_number_unsigned() && (!al_it->is_number_integer() || al_it->get<int64_t>() < 0)) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".align",
                    "arena_create 'align' must be a non-negative integer", "u32"));
                ok = false;
            } else {
                align_bytes = static_cast<uint32_t>(al_it->get<uint64_t>());
            }
        }
        if (!ok) return false;
        out = Expr::make_arena_create(std::move(cap), align_bytes);
        return true;
    }

    if (kind == "arena_alloc") {
        static constexpr std::array<std::string_view, 5> kKeys = {
            {"kind", "var_name", "elem_type", "len", "align"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string var_name;
        ok = decode_required_string(j, "var_name", path, var_name, diags) && ok;
        TelosType elem_t;
        auto et_it = j.find("elem_type");
        if (et_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".elem_type",
                "arena_alloc requires 'elem_type'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*et_it, path + ".elem_type", elem_t, diags, /*type_depth=*/2) && ok;
        }
        Expr len;
        auto len_it = j.find("len");
        if (len_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".len",
                "arena_alloc requires 'len'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*len_it, path + ".len", depth + 1, len, diags) && ok;
        }
        uint32_t align_bytes = 0;
        if (auto al_it = j.find("align"); al_it != j.end() && !al_it->is_null()) {
            if (!al_it->is_number_unsigned() && (!al_it->is_number_integer() || al_it->get<int64_t>() < 0)) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".align",
                    "arena_alloc 'align' must be a non-negative integer", "u32"));
                ok = false;
            } else {
                align_bytes = static_cast<uint32_t>(al_it->get<uint64_t>());
            }
        }
        if (!ok) return false;
        out = Expr::make_arena_alloc(std::move(var_name), std::move(elem_t), std::move(len), align_bytes);
        return true;
    }

    if (kind == "arena_used" || kind == "arena_cap") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "arena"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("arena");
        Expr a;
        if (it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".arena",
                kind + " requires 'arena'", "Expr"));
            return false;
        }
        ok = decode_expr_json(*it, path + ".arena", depth + 1, a, diags) && ok;
        if (!ok) return false;
        out = (kind == "arena_used") ? Expr::make_arena_used(std::move(a))
                                     : Expr::make_arena_cap(std::move(a));
        return true;
    }

    if (kind == "buf_len") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "buf"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("buf");
        Expr b;
        if (it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".buf",
                "buf_len requires 'buf'", "Expr"));
            return false;
        }
        ok = decode_expr_json(*it, path + ".buf", depth + 1, b, diags) && ok;
        if (!ok) return false;
        out = Expr::make_buf_len(std::move(b));
        return true;
    }

    if (kind == "buf_as_slice" || kind == "buf_as_mut_slice") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "var_name"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string var_name;
        if (!decode_required_string(j, "var_name", path, var_name, diags)) return false;
        out = (kind == "buf_as_slice") ? Expr::make_buf_as_slice(std::move(var_name))
                                       : Expr::make_buf_as_mut_slice(std::move(var_name));
        return keys_ok;
    }

    if (kind == "mutex_new" || kind == "atomic_new") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem_type", "init"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        TelosType elem_t;
        Expr init_e;
        auto et_it = j.find("elem_type");
        if (et_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".elem_type",
                kind + " requires 'elem_type'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*et_it, path + ".elem_type", elem_t, diags, /*type_depth=*/1) && ok;
        }
        auto init_it = j.find("init");
        if (init_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".init",
                kind + " requires 'init'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*init_it, path + ".init", depth + 1, init_e, diags) && ok;
        }
        if (!ok) return false;
        out = (kind == "mutex_new") ? Expr::make_mutex_new(std::move(elem_t), std::move(init_e))
                                    : Expr::make_atomic_new(std::move(elem_t), std::move(init_e));
        return true;
    }

    if (kind == "atomic_load") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "target", "order"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr tgt;
        MemoryOrder ord = MemoryOrder::SeqCst;
        auto t_it = j.find("target");
        if (t_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".target",
                "atomic_load requires 'target'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*t_it, path + ".target", depth + 1, tgt, diags) && ok;
        }
        ok = decode_memory_order_field(j, "order", path, ord, diags) && ok;
        if (!ok) return false;
        out = Expr::make_atomic_load(std::move(tgt), ord);
        return true;
    }

    if (kind == "atomic_fetch_add") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "target", "delta", "order"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr tgt;
        Expr delta;
        MemoryOrder ord = MemoryOrder::SeqCst;
        auto t_it = j.find("target");
        if (t_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".target",
                "atomic_fetch_add requires 'target'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*t_it, path + ".target", depth + 1, tgt, diags) && ok;
        }
        auto d_it = j.find("delta");
        if (d_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".delta",
                "atomic_fetch_add requires 'delta'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*d_it, path + ".delta", depth + 1, delta, diags) && ok;
        }
        ok = decode_memory_order_field(j, "order", path, ord, diags) && ok;
        if (!ok) return false;
        out = Expr::make_atomic_fetch_add(std::move(tgt), std::move(delta), ord);
        return true;
    }

    if (kind == "atomic_cas") {
        static constexpr std::array<std::string_view, 6> kKeys = {
            {"kind", "target", "expected", "desired", "success_order", "failure_order"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr tgt;
        Expr exp_e;
        Expr des_e;
        MemoryOrder succ = MemoryOrder::SeqCst;
        MemoryOrder fail = MemoryOrder::Acquire;
        auto t_it = j.find("target");
        if (t_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".target",
                "atomic_cas requires 'target'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*t_it, path + ".target", depth + 1, tgt, diags) && ok;
        }
        auto e_it = j.find("expected");
        if (e_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".expected",
                "atomic_cas requires 'expected'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*e_it, path + ".expected", depth + 1, exp_e, diags) && ok;
        }
        auto d_it = j.find("desired");
        if (d_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".desired",
                "atomic_cas requires 'desired'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*d_it, path + ".desired", depth + 1, des_e, diags) && ok;
        }
        ok = decode_memory_order_field(j, "success_order", path, succ, diags) && ok;
        ok = decode_memory_order_field(j, "failure_order", path, fail, diags) && ok;
        if (!ok) return false;
        out = Expr::make_atomic_cas(std::move(tgt), std::move(exp_e), std::move(des_e), succ, fail);
        return true;
    }

    if (kind == "spawn") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "callee_id", "args"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string callee_id;
        if (!decode_required_string(j, "callee_id", path, callee_id, diags)) return false;
        ok = check_qualified_name_format(callee_id, path + ".callee_id", diags) && ok;
        std::vector<Expr> args;
        auto it = j.find("args");
        if (it != j.end()) {
            if (!it->is_array()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".args",
                    "spawn 'args' must be an array", "array<Expr>", it->type_name()));
                return false;
            }
            args.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                Expr arg;
                if (decode_expr_json((*it)[i], path + ".args[" + std::to_string(i) + "]",
                                     depth + 1, arg, diags)) {
                    args.push_back(std::move(arg));
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) return false;
        out = Expr::make_spawn(std::move(callee_id), std::move(args));
        return true;
    }

    if (kind == "join") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "handle_var"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string handle_var;
        if (!decode_required_string(j, "handle_var", path, handle_var, diags)) return false;
        out = Expr::make_join(std::move(handle_var));
        return keys_ok;
    }

    if (kind == "fn_addr") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "callee_id"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string callee_id;
        ok = decode_required_string(j, "callee_id", path, callee_id, diags) && ok;
        if (!ok) return false;
        out = Expr::make_fn_addr(std::move(callee_id));
        return true;
    }

    if (kind == "fn_ptr_null") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "fn_ptr_type"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        TelosType fp_t;
        auto it = j.find("fn_ptr_type");
        if (it == j.end()) {
            diags.push_back(make_diag(ErrorCode::MissingRequiredAttr, "MissingField", path + ".fn_ptr_type",
                                      "fn_ptr_null requires 'fn_ptr_type'", "TelosType"));
            return false;
        }
        ok = decode_type_value(*it, path + ".fn_ptr_type", fp_t, diags) && ok;
        if (!ok) return false;
        out = Expr::make_fn_ptr_null(std::move(fp_t));
        return true;
    }

    if (kind == "fn_ptr_is_null") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "operand"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr op;
        auto it = j.find("operand");
        if (it == j.end()) {
            diags.push_back(make_diag(ErrorCode::MissingRequiredAttr, "MissingField", path + ".operand",
                                      "fn_ptr_is_null requires 'operand'", "Expr"));
            return false;
        }
        ok = decode_expr_json(*it, path + ".operand", depth + 1, op, diags) && ok;
        if (!ok) return false;
        out = Expr::make_fn_ptr_is_null(std::move(op));
        return true;
    }

    if (kind == "call_indirect") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "callee", "args"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr callee;
        auto cit = j.find("callee");
        if (cit == j.end()) {
            diags.push_back(make_diag(ErrorCode::MissingRequiredAttr, "MissingField", path + ".callee",
                                      "call_indirect requires 'callee'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*cit, path + ".callee", depth + 1, callee, diags) && ok;
        }
        std::vector<Expr> args;
        if (auto ait = j.find("args"); ait != j.end()) {
            if (!ait->is_array()) {
                ok = false;
            } else {
                for (size_t i = 0; i < ait->size(); ++i) {
                    Expr a;
                    if (decode_expr_json((*ait)[i], path + ".args[" + std::to_string(i) + "]", depth + 1, a, diags)) {
                        args.push_back(std::move(a));
                    } else {
                        ok = false;
                    }
                }
            }
        }
        if (!ok) return false;
        out = Expr::make_call_indirect(std::move(callee), std::move(args));
        return true;
    }

    if (kind == "condvar_new") {
        static constexpr std::array<std::string_view, 1> kKeys = {{"kind"}};
        if (!reject_unknown_keys(j, kKeys, path, diags)) return false;
        out = Expr::make_condvar_new();
        return true;
    }

    if (kind == "condvar_wait_timeout") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "condvar", "mutex", "timeout_ns"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr cv, mtx, tns;
        auto cv_it = j.find("condvar");
        auto m_it = j.find("mutex");
        auto t_it = j.find("timeout_ns");
        if (cv_it == j.end() || m_it == j.end() || t_it == j.end()) return false;
        ok = decode_expr_json(*cv_it, path + ".condvar", depth + 1, cv, diags) && ok;
        ok = decode_expr_json(*m_it, path + ".mutex", depth + 1, mtx, diags) && ok;
        ok = decode_expr_json(*t_it, path + ".timeout_ns", depth + 1, tns, diags) && ok;
        if (!ok) return false;
        out = Expr::make_condvar_wait_timeout(std::move(cv), std::move(mtx), std::move(tns));
        return true;
    }

    if (kind == "rwlock_new") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem_type", "init"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        TelosType et;
        Expr init_e;
        auto et_it = j.find("elem_type");
        auto in_it = j.find("init");
        if (et_it == j.end() || in_it == j.end()) return false;
        ok = decode_type_value(*et_it, path + ".elem_type", et, diags) && ok;
        ok = decode_expr_json(*in_it, path + ".init", depth + 1, init_e, diags) && ok;
        if (!ok) return false;
        out = Expr::make_rwlock_new(std::move(et), std::move(init_e));
        return true;
    }

    if (kind == "arc_new") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem_type", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        TelosType et;
        Expr val_e;
        auto et_it = j.find("elem_type");
        auto v_it = j.find("value");
        if (et_it == j.end() || v_it == j.end()) return false;
        ok = decode_type_value(*et_it, path + ".elem_type", et, diags) && ok;
        ok = decode_expr_json(*v_it, path + ".value", depth + 1, val_e, diags) && ok;
        if (!ok) return false;
        out = Expr::make_arc_new(std::move(et), std::move(val_e));
        return true;
    }

    if (kind == "arc_clone" || kind == "arc_deref" || kind == "arc_strong_count") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "arc"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr a;
        auto a_it = j.find("arc");
        if (a_it == j.end()) return false;
        ok = decode_expr_json(*a_it, path + ".arc", depth + 1, a, diags) && ok;
        if (!ok) return false;
        if (kind == "arc_clone") out = Expr::make_arc_clone(std::move(a));
        else if (kind == "arc_deref") out = Expr::make_arc_deref(std::move(a));
        else out = Expr::make_arc_strong_count(std::move(a));
        return true;
    }

    if (kind == "clock_monotonic_ns") {
        static constexpr std::array<std::string_view, 1> kKeys = {{"kind"}};
        if (!reject_unknown_keys(j, kKeys, path, diags)) return false;
        out = Expr::make_clock_monotonic_ns();
        return true;
    }

    if (kind == "clock_realtime_ns") {
        static constexpr std::array<std::string_view, 1> kKeys = {{"kind"}};
        if (!reject_unknown_keys(j, kKeys, path, diags)) return false;
        out = Expr::make_clock_realtime_ns();
        return true;
    }

    if (kind == "vec_new") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "elem_type"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("elem_type");
        if (it == j.end()) return false;
        TelosType et;
        ok = decode_type_value(*it, path + ".elem_type", et, diags) && ok;
        if (!ok) return false;
        out = Expr::make_vec_new(std::move(et));
        return true;
    }

    if (kind == "vec_len" || kind == "vec_cap" || kind == "vec_pop" ||
        kind == "vec_as_slice" || kind == "vec_as_mut_slice") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "vec"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto it = j.find("vec");
        if (it == j.end()) return false;
        Expr v;
        ok = decode_expr_json(*it, path + ".vec", depth + 1, v, diags) && ok;
        if (!ok) return false;
        if (kind == "vec_len") out = Expr::make_vec_len(std::move(v));
        else if (kind == "vec_cap") out = Expr::make_vec_cap(std::move(v));
        else if (kind == "vec_pop") out = Expr::make_vec_pop(std::move(v));
        else if (kind == "vec_as_slice") out = Expr::make_vec_as_slice(std::move(v));
        else out = Expr::make_vec_as_mut_slice(std::move(v));
        return true;
    }

    if (kind == "vec_push") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "vec", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto vit = j.find("vec");
        auto xit = j.find("value");
        if (vit == j.end() || xit == j.end()) return false;
        Expr v, val;
        ok = decode_expr_json(*vit, path + ".vec", depth + 1, v, diags) && ok;
        ok = decode_expr_json(*xit, path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Expr::make_vec_push(std::move(v), std::move(val));
        return true;
    }

    if (kind == "vec_get" || kind == "vec_borrow" || kind == "vec_borrow_mut" || kind == "vec_remove") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "vec", "index"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto vit = j.find("vec");
        auto iit = j.find("index");
        if (vit == j.end() || iit == j.end()) return false;
        Expr v, idx;
        ok = decode_expr_json(*vit, path + ".vec", depth + 1, v, diags) && ok;
        ok = decode_expr_json(*iit, path + ".index", depth + 1, idx, diags) && ok;
        if (!ok) return false;
        if (kind == "vec_get") out = Expr::make_vec_get(std::move(v), std::move(idx));
        else if (kind == "vec_borrow") out = Expr::make_vec_borrow(std::move(v), std::move(idx));
        else if (kind == "vec_borrow_mut") out = Expr::make_vec_borrow_mut(std::move(v), std::move(idx));
        else out = Expr::make_vec_remove(std::move(v), std::move(idx));
        return true;
    }

    if (kind == "arc_new_with_drop") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "elem_type", "value", "drop_fn"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto eit = j.find("elem_type");
        auto vit = j.find("value");
        auto dit = j.find("drop_fn");
        if (eit == j.end() || vit == j.end() || dit == j.end()) return false;
        TelosType et;
        Expr val, dfn;
        ok = decode_type_value(*eit, path + ".elem_type", et, diags) && ok;
        ok = decode_expr_json(*vit, path + ".value", depth + 1, val, diags) && ok;
        ok = decode_expr_json(*dit, path + ".drop_fn", depth + 1, dfn, diags) && ok;
        if (!ok) return false;
        out = Expr::make_arc_new_with_drop(std::move(et), std::move(val), std::move(dfn));
        return true;
    }

    if (kind == "arc_into_raw") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "arc", "tag"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto ait = j.find("arc");
        if (ait == j.end()) return false;
        Expr a;
        std::string tag_s;
        ok = decode_expr_json(*ait, path + ".arc", depth + 1, a, diags) && ok;
        ok = decode_required_string(j, "tag", path, tag_s, diags) && ok;
        if (!ok) return false;
        out = Expr::make_arc_into_raw(std::move(a), std::move(tag_s));
        return true;
    }

    if (kind == "arc_from_raw" || kind == "arc_borrow_raw" || kind == "arc_clone_raw") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem_type", "raw"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto eit = j.find("elem_type");
        auto rit = j.find("raw");
        if (eit == j.end() || rit == j.end()) return false;
        TelosType et;
        Expr raw;
        ok = decode_type_value(*eit, path + ".elem_type", et, diags) && ok;
        ok = decode_expr_json(*rit, path + ".raw", depth + 1, raw, diags) && ok;
        if (!ok) return false;
        if (kind == "arc_from_raw") out = Expr::make_arc_from_raw(std::move(et), std::move(raw));
        else if (kind == "arc_borrow_raw") out = Expr::make_arc_borrow_raw(std::move(et), std::move(raw));
        else out = Expr::make_arc_clone_raw(std::move(et), std::move(raw));
        return true;
    }

    if (kind == "atomic_fetch_sub") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "order", "target", "delta"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string ord_s;
        ok = decode_required_string(j, "order", path, ord_s, diags) && ok;
        auto ord = string_to_memory_order(ord_s);
        auto tit = j.find("target");
        auto dit = j.find("delta");
        if (!ord.has_value() || tit == j.end() || dit == j.end()) return false;
        Expr tgt, delta;
        ok = decode_expr_json(*tit, path + ".target", depth + 1, tgt, diags) && ok;
        ok = decode_expr_json(*dit, path + ".delta", depth + 1, delta, diags) && ok;
        if (!ok) return false;
        out = Expr::make_atomic_fetch_sub(std::move(tgt), std::move(delta), *ord);
        return true;
    }

    if (kind == "atomic_swap") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "order", "target", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string ord_s;
        ok = decode_required_string(j, "order", path, ord_s, diags) && ok;
        auto ord = string_to_memory_order(ord_s);
        auto tit = j.find("target");
        auto vit = j.find("value");
        if (!ord.has_value() || tit == j.end() || vit == j.end()) return false;
        Expr tgt, val;
        ok = decode_expr_json(*tit, path + ".target", depth + 1, tgt, diags) && ok;
        ok = decode_expr_json(*vit, path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Expr::make_atomic_swap(std::move(tgt), std::move(val), *ord);
        return true;
    }

    if (kind == "handle_null") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "tag"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string tag_s;
        ok = decode_required_string(j, "tag", path, tag_s, diags) && ok;
        if (!ok) return false;
        out = Expr::make_handle_null(std::move(tag_s));
        return true;
    }

    if (kind == "handle_is_null") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "operand"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto oit = j.find("operand");
        if (oit == j.end()) return false;
        Expr op;
        ok = decode_expr_json(*oit, path + ".operand", depth + 1, op, diags) && ok;
        if (!ok) return false;
        out = Expr::make_handle_is_null(std::move(op));
        return true;
    }

    if (kind == "raw_ptr_as_slice" || kind == "raw_ptr_as_mut_slice") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "ptr", "len"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto pit = j.find("ptr");
        auto lit = j.find("len");
        if (pit == j.end() || lit == j.end()) return false;
        Expr p, l;
        ok = decode_expr_json(*pit, path + ".ptr", depth + 1, p, diags) && ok;
        ok = decode_expr_json(*lit, path + ".len", depth + 1, l, diags) && ok;
        if (!ok) return false;
        out = (kind == "raw_ptr_as_slice")
                  ? Expr::make_raw_ptr_as_slice(std::move(p), std::move(l))
                  : Expr::make_raw_ptr_as_mut_slice(std::move(p), std::move(l));
        return true;
    }

    if (kind == "slice_as_raw_ptr") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "slice"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto sit = j.find("slice");
        if (sit == j.end()) return false;
        Expr s;
        ok = decode_expr_json(*sit, path + ".slice", depth + 1, s, diags) && ok;
        if (!ok) return false;
        out = Expr::make_slice_as_raw_ptr(std::move(s));
        return true;
    }

    if (kind == "os_errno_get" || kind == "cpu_count") {
        static constexpr std::array<std::string_view, 1> kKeys = {{"kind"}};
        if (!reject_unknown_keys(j, kKeys, path, diags)) return false;
        out = (kind == "os_errno_get") ? Expr::make_os_errno_get() : Expr::make_cpu_count();
        return true;
    }

    if (kind == "aligned_alloc_bytes") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "align", "size"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto ait = j.find("align");
        auto sit = j.find("size");
        if (ait == j.end() || sit == j.end()) return false;
        Expr al, sz;
        ok = decode_expr_json(*ait, path + ".align", depth + 1, al, diags) && ok;
        ok = decode_expr_json(*sit, path + ".size", depth + 1, sz, diags) && ok;
        if (!ok) return false;
        out = Expr::make_aligned_alloc_bytes(std::move(al), std::move(sz));
        return true;
    }

    if (kind == "strz_as_slice") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "operand"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto oit = j.find("operand");
        if (oit == j.end()) return false;
        Expr op;
        ok = decode_expr_json(*oit, path + ".operand", depth + 1, op, diags) && ok;
        if (!ok) return false;
        out = Expr::make_strz_as_slice(std::move(op));
        return true;
    }

    if (kind == "slice_cmp" || kind == "slice_eq") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "a", "b"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto ait = j.find("a");
        auto bit = j.find("b");
        if (ait == j.end() || bit == j.end()) return false;
        Expr a, b;
        ok = decode_expr_json(*ait, path + ".a", depth + 1, a, diags) && ok;
        ok = decode_expr_json(*bit, path + ".b", depth + 1, b, diags) && ok;
        if (!ok) return false;
        out = (kind == "slice_cmp") ? Expr::make_slice_cmp(std::move(a), std::move(b))
                                    : Expr::make_slice_eq(std::move(a), std::move(b));
        return true;
    }

    if (kind == "slice_find_byte") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "slice", "needle"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto sit = j.find("slice");
        auto nit = j.find("needle");
        if (sit == j.end() || nit == j.end()) return false;
        Expr s, n;
        ok = decode_expr_json(*sit, path + ".slice", depth + 1, s, diags) && ok;
        ok = decode_expr_json(*nit, path + ".needle", depth + 1, n, diags) && ok;
        if (!ok) return false;
        out = Expr::make_slice_find_byte(std::move(s), std::move(n));
        return true;
    }

    if (kind == "vec_reserve") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "vec", "additional"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto vit = j.find("vec");
        auto ait = j.find("additional");
        if (vit == j.end() || ait == j.end()) return false;
        Expr v, a;
        ok = decode_expr_json(*vit, path + ".vec", depth + 1, v, diags) && ok;
        ok = decode_expr_json(*ait, path + ".additional", depth + 1, a, diags) && ok;
        if (!ok) return false;
        out = Expr::make_vec_reserve(std::move(v), std::move(a));
        return true;
    }

    if (kind == "vec_extend_slice") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "vec", "src"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto vit = j.find("vec");
        auto sit = j.find("src");
        if (vit == j.end() || sit == j.end()) return false;
        Expr v, s;
        ok = decode_expr_json(*vit, path + ".vec", depth + 1, v, diags) && ok;
        ok = decode_expr_json(*sit, path + ".src", depth + 1, s, diags) && ok;
        if (!ok) return false;
        out = Expr::make_vec_extend_slice(std::move(v), std::move(s));
        return true;
    }

    if (kind == "slice_load_be") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "target_type", "slice", "offset"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto tit = j.find("target_type");
        auto sit = j.find("slice");
        auto oit = j.find("offset");
        if (tit == j.end() || sit == j.end() || oit == j.end()) return false;
        TelosType tt;
        Expr s, ofs;
        ok = decode_type_value(*tit, path + ".target_type", tt, diags) && ok;
        ok = decode_expr_json(*sit, path + ".slice", depth + 1, s, diags) && ok;
        ok = decode_expr_json(*oit, path + ".offset", depth + 1, ofs, diags) && ok;
        if (!ok) return false;
        out = Expr::make_slice_load_be(std::move(tt), std::move(s), std::move(ofs));
        return true;
    }

    if (kind == "slice_load_u16") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "big_endian", "slice", "offset"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto bit = j.find("big_endian");
        auto sit = j.find("slice");
        auto oit = j.find("offset");
        if (bit == j.end() || !bit->is_boolean() || sit == j.end() || oit == j.end()) return false;
        Expr s, ofs;
        ok = decode_expr_json(*sit, path + ".slice", depth + 1, s, diags) && ok;
        ok = decode_expr_json(*oit, path + ".offset", depth + 1, ofs, diags) && ok;
        if (!ok) return false;
        out = Expr::make_slice_load_u16(bit->get<bool>(), std::move(s), std::move(ofs));
        return true;
    }

    if (kind == "var_addr_mut") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "var_name"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string vname;
        ok = decode_required_string(j, "var_name", path, vname, diags) && ok;
        if (!ok) return false;
        out = Expr::make_var_addr_mut(std::move(vname));
        return true;
    }

    if (kind == "raw_ptr_offset") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "ptr", "byte_offset"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto pit = j.find("ptr");
        auto oit = j.find("byte_offset");
        if (pit == j.end() || oit == j.end()) return false;
        Expr p, ofs;
        ok = decode_expr_json(*pit, path + ".ptr", depth + 1, p, diags) && ok;
        ok = decode_expr_json(*oit, path + ".byte_offset", depth + 1, ofs, diags) && ok;
        if (!ok) return false;
        out = Expr::make_raw_ptr_offset(std::move(p), std::move(ofs));
        return true;
    }

    if (kind == "raw_ptr_load_ptr") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "ptr"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto pit = j.find("ptr");
        if (pit == j.end()) return false;
        Expr p;
        ok = decode_expr_json(*pit, path + ".ptr", depth + 1, p, diags) && ok;
        if (!ok) return false;
        out = Expr::make_raw_ptr_load_ptr(std::move(p));
        return true;
    }

    if (kind == "raw_ptr_load_scalar") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "value_type", "ptr"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto vit = j.find("value_type");
        auto pit = j.find("ptr");
        if (vit == j.end() || pit == j.end()) return false;
        TelosType vt;
        Expr p;
        ok = decode_type_value(*vit, path + ".value_type", vt, diags) && ok;
        ok = decode_expr_json(*pit, path + ".ptr", depth + 1, p, diags) && ok;
        if (!ok) return false;
        out = Expr::make_raw_ptr_load_scalar(std::move(vt), std::move(p));
        return true;
    }

    if (kind == "sizeof_type") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "target_type"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto tit = j.find("target_type");
        if (tit == j.end()) return false;
        TelosType tt;
        ok = decode_type_value(*tit, path + ".target_type", tt, diags) && ok;
        if (!ok) return false;
        out = Expr::make_sizeof_type(std::move(tt));
        return true;
    }

    diags.push_back(make_diag(
        ErrorCode::UnknownOp,
        "UnknownExprKind",
        path + ".kind",
        "Unknown expression kind '" + kind + "'",
        "valid Expr kind",
        kind,
        kExprKindVocab));
    return false;
}

bool decode_stmt_json(const Json& j,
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
    if (!j.is_object()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            path,
            "Statement must be a JSON object",
            "object",
            j.type_name()));
        return false;
    }
    std::string kind;
    if (!decode_required_string(j, "kind", path, kind, diags)) {
        return false;
    }

    if (kind == "let") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "name", "type", "init"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Stmt::Let stmt;
        ok = decode_required_string(j, "name", path, stmt.name, diags) && ok;
        auto type_it = j.find("type");
        if (type_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".type",
                "let statement requires 'type'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*type_it, path + ".type", stmt.type, diags) && ok;
        }
        auto init_it = j.find("init");
        if (init_it != j.end() && !init_it->is_null()) {
            Expr init_expr;
            if (!decode_expr_json(*init_it, path + ".init", depth + 1, init_expr, diags)) {
                ok = false;
            } else {
                stmt.init = std::move(init_expr);
            }
        }
        if (!ok) {
            return false;
        }
        out = Stmt(std::move(stmt));
        return true;
    }

    if (kind == "assign") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "name", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string name;
        ok = decode_required_string(j, "name", path, name, diags) && ok;
        auto val_it = j.find("value");
        Expr val;
        if (val_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "assign statement requires 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*val_it, path + ".value", depth + 1, val, diags) && ok;
        }
        if (!ok) {
            return false;
        }
        out = Stmt(Stmt::Assign{std::move(name), std::move(val)});
        return true;
    }

    if (kind == "if") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "cond", "then_body", "else_body"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Stmt::If stmt;
        auto cond_it = j.find("cond");
        if (cond_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".cond",
                "if statement requires 'cond'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*cond_it, path + ".cond", depth + 1, stmt.cond, diags) && ok;
        }

        auto then_it = j.find("then_body");
        if (then_it == j.end() || !then_it->is_array()) {
            diags.push_back(make_diag(
                then_it == j.end() ? ErrorCode::MissingRequiredAttr : ErrorCode::AttrTypeMismatch,
                then_it == j.end() ? "MissingField" : "TypeMismatch",
                path + ".then_body",
                "if statement requires array 'then_body'",
                "array<Stmt>",
                then_it == j.end() ? "missing" : then_it->type_name()));
            ok = false;
        } else {
            stmt.then_body.reserve(then_it->size());
            for (size_t i = 0; i < then_it->size(); ++i) {
                Stmt s;
                if (decode_stmt_json((*then_it)[i],
                                     path + ".then_body[" + std::to_string(i) + "]",
                                     depth + 1,
                                     s,
                                     diags)) {
                    stmt.then_body.push_back(std::move(s));
                } else {
                    ok = false;
                }
            }
        }

        auto else_it = j.find("else_body");
        if (else_it != j.end() && !else_it->is_null()) {
            if (!else_it->is_array()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch,
                    "TypeMismatch",
                    path + ".else_body",
                    "if 'else_body' must be an array",
                    "array<Stmt>",
                    else_it->type_name()));
                ok = false;
            } else {
                stmt.else_body.reserve(else_it->size());
                for (size_t i = 0; i < else_it->size(); ++i) {
                    Stmt s;
                    if (decode_stmt_json((*else_it)[i],
                                         path + ".else_body[" + std::to_string(i) + "]",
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

    if (kind == "while") {
        static constexpr std::array<std::string_view, 5> kKeys = {
            {"kind", "cond", "invariants", "decreases", "body"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Stmt::While stmt;

        auto cond_it = j.find("cond");
        if (cond_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".cond",
                "while statement requires 'cond'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*cond_it, path + ".cond", depth + 1, stmt.cond, diags) && ok;
        }

        auto inv_it = j.find("invariants");
        if (inv_it != j.end() && !inv_it->is_null()) {
            if (!inv_it->is_array()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch,
                    "TypeMismatch",
                    path + ".invariants",
                    "while 'invariants' must be an array",
                    "array<Expr>",
                    inv_it->type_name()));
                ok = false;
            } else {
                stmt.invariants.reserve(inv_it->size());
                for (size_t i = 0; i < inv_it->size(); ++i) {
                    Expr inv;
                    if (decode_expr_json((*inv_it)[i],
                                         path + ".invariants[" + std::to_string(i) + "]",
                                         depth + 1,
                                         inv,
                                         diags)) {
                        stmt.invariants.push_back(std::move(inv));
                    } else {
                        ok = false;
                    }
                }
            }
        }

        auto dec_it = j.find("decreases");
        if (dec_it != j.end() && !dec_it->is_null()) {
            Expr dec;
            if (decode_expr_json(*dec_it, path + ".decreases", depth + 1, dec, diags)) {
                stmt.decreases = std::move(dec);
            } else {
                ok = false;
            }
        }

        auto body_it = j.find("body");
        if (body_it == j.end() || !body_it->is_array()) {
            diags.push_back(make_diag(
                body_it == j.end() ? ErrorCode::MissingRequiredAttr : ErrorCode::AttrTypeMismatch,
                body_it == j.end() ? "MissingField" : "TypeMismatch",
                path + ".body",
                "while statement requires array 'body'",
                "array<Stmt>",
                body_it == j.end() ? "missing" : body_it->type_name()));
            ok = false;
        } else {
            stmt.body.reserve(body_it->size());
            for (size_t i = 0; i < body_it->size(); ++i) {
                Stmt s;
                if (decode_stmt_json((*body_it)[i],
                                     path + ".body[" + std::to_string(i) + "]",
                                     depth + 1,
                                     s,
                                     diags)) {
                    stmt.body.push_back(std::move(s));
                } else {
                    ok = false;
                }
            }
        }

        if (!ok) {
            return false;
        }
        out = Stmt(std::move(stmt));
        return true;
    }

    if (kind == "return") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        Stmt::Return stmt;
        auto val_it = j.find("value");
        if (val_it != j.end() && !val_it->is_null()) {
            Expr val;
            if (!decode_expr_json(*val_it, path + ".value", depth + 1, val, diags)) {
                return false;
            }
            stmt.value = std::move(val);
        }
        out = Stmt(std::move(stmt));
        return keys_ok;
    }

    if (kind == "expr") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "expr"}};
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        auto expr_it = j.find("expr");
        if (expr_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".expr",
                "expr statement requires 'expr'", "Expr"));
            return false;
        }
        Expr expr;
        if (!decode_expr_json(*expr_it, path + ".expr", depth + 1, expr, diags)) {
            return false;
        }
        out = Stmt(Stmt::ExprStmt{std::move(expr)});
        return keys_ok;
    }

    if (kind == "field_set") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "var_name", "field_name", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string var_name;
        std::string field_name;
        ok = decode_required_string(j, "var_name", path, var_name, diags) && ok;
        ok = decode_required_string(j, "field_name", path, field_name, diags) && ok;
        auto val_it = j.find("value");
        Expr val;
        if (val_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "field_set statement requires 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*val_it, path + ".value", depth + 1, val, diags) && ok;
        }
        if (!ok) return false;
        out = Stmt::make_field_set(std::move(var_name), std::move(field_name), std::move(val));
        return true;
    }

    if (kind == "deref_assign") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "var_name", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string var_name;
        ok = decode_required_string(j, "var_name", path, var_name, diags) && ok;
        auto val_it = j.find("value");
        Expr val;
        if (val_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "deref_assign statement requires 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*val_it, path + ".value", depth + 1, val, diags) && ok;
        }
        if (!ok) return false;
        out = Stmt::make_deref_assign(std::move(var_name), std::move(val));
        return true;
    }

    if (kind == "match") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "scrutinee", "arms"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Stmt::Match stmt;
        auto sc_it = j.find("scrutinee");
        if (sc_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".scrutinee",
                "match statement requires 'scrutinee'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*sc_it, path + ".scrutinee", depth + 1, stmt.scrutinee, diags) && ok;
        }
        auto arms_it = j.find("arms");
        if (arms_it == j.end() || !arms_it->is_array()) {
            diags.push_back(make_diag(
                arms_it == j.end() ? ErrorCode::MissingRequiredAttr : ErrorCode::AttrTypeMismatch,
                arms_it == j.end() ? "MissingField" : "TypeMismatch",
                path + ".arms", "match statement requires array 'arms'", "array<MatchArm>",
                arms_it == j.end() ? "missing" : arms_it->type_name()));
            ok = false;
        } else {
            static constexpr std::array<std::string_view, 3> kArmKeys = {
                {"variant_name", "bind_name", "body"}};
            stmt.arms.reserve(arms_it->size());
            for (size_t i = 0; i < arms_it->size(); ++i) {
                const auto& a = (*arms_it)[i];
                const std::string apath = path + ".arms[" + std::to_string(i) + "]";
                if (!a.is_object()) {
                    diags.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch, "TypeMismatch", apath,
                        "MatchArm must be an object", "object", a.type_name()));
                    ok = false;
                    continue;
                }
                bool a_ok = reject_unknown_keys(a, kArmKeys, apath, diags);
                MatchArm arm;
                a_ok = decode_required_string(a, "variant_name", apath, arm.variant_name, diags) && a_ok;
                auto bit = a.find("bind_name");
                if (bit != a.end() && !bit->is_null()) {
                    if (!bit->is_string()) {
                        diags.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", apath + ".bind_name",
                            "MatchArm 'bind_name' must be a string", "string", bit->type_name()));
                        a_ok = false;
                    } else {
                        arm.bind_name = bit->get<std::string>();
                    }
                }
                auto body_it = a.find("body");
                if (body_it == a.end() || !body_it->is_array()) {
                    diags.push_back(make_diag(
                        body_it == a.end() ? ErrorCode::MissingRequiredAttr : ErrorCode::AttrTypeMismatch,
                        body_it == a.end() ? "MissingField" : "TypeMismatch",
                        apath + ".body", "MatchArm requires array 'body'", "array<Stmt>",
                        body_it == a.end() ? "missing" : body_it->type_name()));
                    a_ok = false;
                } else {
                    arm.body.reserve(body_it->size());
                    for (size_t k = 0; k < body_it->size(); ++k) {
                        Stmt s;
                        if (decode_stmt_json((*body_it)[k],
                                             apath + ".body[" + std::to_string(k) + "]",
                                             depth + 1, s, diags)) {
                            arm.body.push_back(std::move(s));
                        } else {
                            a_ok = false;
                        }
                    }
                }
                if (a_ok) {
                    stmt.arms.push_back(std::move(arm));
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) return false;
        out = Stmt(std::move(stmt));
        return true;
    }

    if (kind == "slice_set") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "var_name", "index", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string var_name;
        ok = decode_required_string(j, "var_name", path, var_name, diags) && ok;
        Expr idx;
        Expr val;
        auto i_it = j.find("index");
        if (i_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".index",
                "slice_set requires 'index'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*i_it, path + ".index", depth + 1, idx, diags) && ok;
        }
        auto v_it = j.find("value");
        if (v_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "slice_set requires 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*v_it, path + ".value", depth + 1, val, diags) && ok;
        }
        if (!ok) return false;
        out = Stmt::make_slice_set(std::move(var_name), std::move(idx), std::move(val));
        return true;
    }

    if (kind == "slice_store_le") {
        static constexpr std::array<std::string_view, 5> kKeys = {
            {"kind", "value_type", "var_name", "offset", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        TelosType val_t;
        auto vt_it = j.find("value_type");
        if (vt_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value_type",
                "slice_store_le requires 'value_type'", "TelosType"));
            ok = false;
        } else {
            ok = decode_type_value(*vt_it, path + ".value_type", val_t, diags) && ok;
        }
        std::string var_name;
        ok = decode_required_string(j, "var_name", path, var_name, diags) && ok;
        Expr ofs;
        Expr val;
        auto o_it = j.find("offset");
        if (o_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".offset",
                "slice_store_le requires 'offset'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*o_it, path + ".offset", depth + 1, ofs, diags) && ok;
        }
        auto v_it = j.find("value");
        if (v_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "slice_store_le requires 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*v_it, path + ".value", depth + 1, val, diags) && ok;
        }
        if (!ok) return false;
        out = Stmt::make_slice_store_le(
            std::move(val_t), std::move(var_name), std::move(ofs), std::move(val));
        return true;
    }

    if (kind == "slice_copy") {
        static constexpr std::array<std::string_view, 6> kKeys = {
            {"kind", "dst", "dst_ofs", "src", "src_ofs", "len"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr dst, dst_ofs, src, src_ofs, len;
        auto decode_req_expr = [&](const char* field, Expr& target) {
            auto it = j.find(field);
            if (it == j.end()) {
                diags.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr, "MissingField", path + "." + field,
                    std::string("slice_copy requires '") + field + "'", "Expr"));
                ok = false;
            } else {
                ok = decode_expr_json(*it, path + "." + field, depth + 1, target, diags) && ok;
            }
        };
        decode_req_expr("dst", dst);
        decode_req_expr("dst_ofs", dst_ofs);
        decode_req_expr("src", src);
        decode_req_expr("src_ofs", src_ofs);
        decode_req_expr("len", len);
        if (!ok) return false;
        out = Stmt::make_slice_copy(
            std::move(dst), std::move(dst_ofs), std::move(src), std::move(src_ofs), std::move(len));
        return true;
    }

    if (kind == "atomic_store") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "target", "value", "order"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr tgt;
        Expr val;
        MemoryOrder ord = MemoryOrder::SeqCst;
        auto t_it = j.find("target");
        if (t_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".target",
                "atomic_store requires 'target'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*t_it, path + ".target", depth + 1, tgt, diags) && ok;
        }
        auto v_it = j.find("value");
        if (v_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "atomic_store requires 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*v_it, path + ".value", depth + 1, val, diags) && ok;
        }
        ok = decode_memory_order_field(j, "order", path, ord, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_atomic_store(std::move(tgt), std::move(val), ord);
        return true;
    }

    if (kind == "arena_reset") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "var_name"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string var_name;
        ok = decode_required_string(j, "var_name", path, var_name, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_arena_reset(std::move(var_name));
        return true;
    }

    if (kind == "condvar_wait") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "condvar", "mutex"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr cv, mtx;
        auto cv_it = j.find("condvar");
        auto m_it = j.find("mutex");
        if (cv_it == j.end() || m_it == j.end()) return false;
        ok = decode_expr_json(*cv_it, path + ".condvar", depth + 1, cv, diags) && ok;
        ok = decode_expr_json(*m_it, path + ".mutex", depth + 1, mtx, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_condvar_wait(std::move(cv), std::move(mtx));
        return true;
    }

    if (kind == "condvar_notify_one" || kind == "condvar_notify_all") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "condvar"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr cv;
        auto cv_it = j.find("condvar");
        if (cv_it == j.end()) return false;
        ok = decode_expr_json(*cv_it, path + ".condvar", depth + 1, cv, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_condvar_notify(std::move(cv), kind == "condvar_notify_all");
        return true;
    }

    if (kind == "with_read_lock" || kind == "with_write_lock") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "rwlock_expr", "guard_name", "body"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr rw_expr;
        std::string guard_name;
        std::vector<Stmt> body;
        auto r_it = j.find("rwlock_expr");
        if (r_it == j.end()) return false;
        ok = decode_expr_json(*r_it, path + ".rwlock_expr", depth + 1, rw_expr, diags) && ok;
        ok = decode_required_string(j, "guard_name", path, guard_name, diags) && ok;
        auto b_it = j.find("body");
        if (b_it == j.end() || !b_it->is_array()) return false;
        for (size_t i = 0; i < b_it->size(); ++i) {
            Stmt s;
            if (decode_stmt_json((*b_it)[i], path + ".body[" + std::to_string(i) + "]", depth + 1, s, diags)) {
                body.push_back(std::move(s));
            } else {
                ok = false;
            }
        }
        if (!ok) return false;
        out = (kind == "with_read_lock")
                  ? Stmt::make_with_read_lock(std::move(rw_expr), std::move(guard_name), std::move(body))
                  : Stmt::make_with_write_lock(std::move(rw_expr), std::move(guard_name), std::move(body));
        return true;
    }

    if (kind == "vec_set") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "vec", "index", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto vit = j.find("vec");
        auto iit = j.find("index");
        auto xit = j.find("value");
        if (vit == j.end() || iit == j.end() || xit == j.end()) return false;
        Expr v, idx, val;
        ok = decode_expr_json(*vit, path + ".vec", depth + 1, v, diags) && ok;
        ok = decode_expr_json(*iit, path + ".index", depth + 1, idx, diags) && ok;
        ok = decode_expr_json(*xit, path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_vec_set(std::move(v), std::move(idx), std::move(val));
        return true;
    }

    if (kind == "vec_clear") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "vec"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto vit = j.find("vec");
        if (vit == j.end()) return false;
        Expr v;
        ok = decode_expr_json(*vit, path + ".vec", depth + 1, v, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_vec_clear(std::move(v));
        return true;
    }

    if (kind == "os_errno_set") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto vit = j.find("value");
        if (vit == j.end()) return false;
        Expr val;
        ok = decode_expr_json(*vit, path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_os_errno_set(std::move(val));
        return true;
    }

    if (kind == "thread_yield") {
        static constexpr std::array<std::string_view, 1> kKeys = {{"kind"}};
        if (!reject_unknown_keys(j, kKeys, path, diags)) return false;
        out = Stmt::make_thread_yield();
        return true;
    }

    if (kind == "aligned_free_bytes") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "ptr"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto pit = j.find("ptr");
        if (pit == j.end()) return false;
        Expr p;
        ok = decode_expr_json(*pit, path + ".ptr", depth + 1, p, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_aligned_free_bytes(std::move(p));
        return true;
    }

    if (kind == "slice_fill") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "dst", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto dit = j.find("dst");
        auto vit = j.find("value");
        if (dit == j.end() || vit == j.end()) return false;
        Expr d, v;
        ok = decode_expr_json(*dit, path + ".dst", depth + 1, d, diags) && ok;
        ok = decode_expr_json(*vit, path + ".value", depth + 1, v, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_slice_fill(std::move(d), std::move(v));
        return true;
    }

    if (kind == "vec_truncate") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "vec", "new_len"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto vit = j.find("vec");
        auto nit = j.find("new_len");
        if (vit == j.end() || nit == j.end()) return false;
        Expr v, n;
        ok = decode_expr_json(*vit, path + ".vec", depth + 1, v, diags) && ok;
        ok = decode_expr_json(*nit, path + ".new_len", depth + 1, n, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_vec_truncate(std::move(v), std::move(n));
        return true;
    }

    if (kind == "slice_store_be") {
        static constexpr std::array<std::string_view, 5> kKeys = {
            {"kind", "value_type", "var_name", "offset", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto tit = j.find("value_type");
        auto oit = j.find("offset");
        auto vit = j.find("value");
        if (tit == j.end() || oit == j.end() || vit == j.end()) return false;
        TelosType vt;
        std::string vname;
        Expr ofs, val;
        ok = decode_type_value(*tit, path + ".value_type", vt, diags) && ok;
        ok = decode_required_string(j, "var_name", path, vname, diags) && ok;
        ok = decode_expr_json(*oit, path + ".offset", depth + 1, ofs, diags) && ok;
        ok = decode_expr_json(*vit, path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_slice_store_be(std::move(vt), std::move(vname), std::move(ofs), std::move(val));
        return true;
    }

    if (kind == "slice_store_u16") {
        static constexpr std::array<std::string_view, 5> kKeys = {
            {"kind", "big_endian", "var_name", "offset", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto bit = j.find("big_endian");
        auto oit = j.find("offset");
        auto vit = j.find("value");
        if (bit == j.end() || !bit->is_boolean() || oit == j.end() || vit == j.end()) return false;
        std::string vname;
        Expr ofs, val;
        ok = decode_required_string(j, "var_name", path, vname, diags) && ok;
        ok = decode_expr_json(*oit, path + ".offset", depth + 1, ofs, diags) && ok;
        ok = decode_expr_json(*vit, path + ".value", depth + 1, val, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_slice_store_u16(bit->get<bool>(), std::move(vname), std::move(ofs), std::move(val));
        return true;
    }

    if (kind == "thread_sleep_ns") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "ns"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto nit = j.find("ns");
        if (nit == j.end()) return false;
        Expr ns;
        ok = decode_expr_json(*nit, path + ".ns", depth + 1, ns, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_thread_sleep_ns(std::move(ns));
        return true;
    }

    if (kind == "raw_ptr_store_ptr") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "ptr", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto pit = j.find("ptr");
        auto vit = j.find("value");
        if (pit == j.end() || vit == j.end()) return false;
        Expr p, v;
        ok = decode_expr_json(*pit, path + ".ptr", depth + 1, p, diags) && ok;
        ok = decode_expr_json(*vit, path + ".value", depth + 1, v, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_raw_ptr_store_ptr(std::move(p), std::move(v));
        return true;
    }

    if (kind == "raw_ptr_store_scalar") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "value_type", "ptr", "value"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        auto tit = j.find("value_type");
        auto pit = j.find("ptr");
        auto vit = j.find("value");
        if (tit == j.end() || pit == j.end() || vit == j.end()) return false;
        TelosType vt;
        Expr p, v;
        ok = decode_type_value(*tit, path + ".value_type", vt, diags) && ok;
        ok = decode_expr_json(*pit, path + ".ptr", depth + 1, p, diags) && ok;
        ok = decode_expr_json(*vit, path + ".value", depth + 1, v, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_raw_ptr_store_scalar(std::move(vt), std::move(p), std::move(v));
        return true;
    }

    if (kind == "with_lock") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "mutex_expr", "guard_name", "body"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
        Expr mutex_expr;
        std::string guard_name;
        std::vector<Stmt> body;
        auto m_it = j.find("mutex_expr");
        if (m_it == j.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".mutex_expr",
                "with_lock requires 'mutex_expr'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_json(*m_it, path + ".mutex_expr", depth + 1, mutex_expr, diags) && ok;
        }
        ok = decode_required_string(j, "guard_name", path, guard_name, diags) && ok;
        auto b_it = j.find("body");
        if (b_it == j.end() || !b_it->is_array()) {
            diags.push_back(make_diag(
                b_it == j.end() ? ErrorCode::MissingRequiredAttr : ErrorCode::AttrTypeMismatch,
                b_it == j.end() ? "MissingField" : "TypeMismatch",
                path + ".body", "with_lock requires array 'body'", "array<Stmt>",
                b_it == j.end() ? "missing" : b_it->type_name()));
            ok = false;
        } else {
            body.reserve(b_it->size());
            for (size_t i = 0; i < b_it->size(); ++i) {
                Stmt s;
                if (decode_stmt_json((*b_it)[i], path + ".body[" + std::to_string(i) + "]",
                                     depth + 1, s, diags)) {
                    body.push_back(std::move(s));
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) return false;
        out = Stmt::make_with_lock(std::move(mutex_expr), std::move(guard_name), std::move(body));
        return true;
    }

    diags.push_back(make_diag(
        ErrorCode::UnknownOp,
        "UnknownStmtKind",
        path + ".kind",
        "Unknown statement kind '" + kind + "'",
        "valid Stmt kind",
        kind,
        kStmtKindVocab));
    return false;
}

bool decode_global_json(const Json& j,
                        const std::string& path,
                        GlobalDecl& out,
                        std::vector<RepairDiagnostic>& diags) {
    if (!j.is_object()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", path,
            "GlobalDecl must be a JSON object", "object", j.type_name()));
        return false;
    }
    static constexpr std::array<std::string_view, 5> kKeys = {{"id", "name", "type", "init", "visibility"}};
    bool ok = reject_unknown_keys(j, kKeys, path, diags);
    ok = decode_required_string(j, "id", path, out.id, diags) && ok;
    ok = decode_required_string(j, "name", path, out.name, diags) && ok;
    ok = decode_visibility_field(j, path, out.visibility, nullptr, diags) && ok;
    auto t_it = j.find("type");
    if (t_it == j.end()) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".type",
            "GlobalDecl requires 'type'", "TelosType"));
        ok = false;
    } else {
        ok = decode_type_value(*t_it, path + ".type", out.type, diags) && ok;
    }
    auto i_it = j.find("init");
    if (i_it == j.end()) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".init",
            "GlobalDecl requires 'init'", "Expr"));
        ok = false;
    } else {
        ok = decode_expr_json(*i_it, path + ".init", 1, out.init, diags) && ok;
    }
    return ok;
}

bool decode_params_field(const Json& obj,
                         const std::string& path,
                         std::vector<ParamDecl>& out,
                         std::vector<RepairDiagnostic>& diags) {
    auto it = obj.find("params");
    if (it == obj.end()) {
        return true;
    }
    const std::string params_path = path + ".params";
    if (!it->is_array()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            params_path,
            "Field 'params' must be an array",
            "array<ParamDecl>",
            it->type_name()));
        return false;
    }
    static constexpr std::array<std::string_view, 3> kParamKeys = {{"name", "type", "secret"}};
    bool ok = true;
    out.reserve(it->size());
    for (size_t i = 0; i < it->size(); ++i) {
        const auto& p = (*it)[i];
        const std::string p_path = params_path + "[" + std::to_string(i) + "]";
        if (!p.is_object()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                p_path,
                "Parameter declaration must be an object",
                "object",
                p.type_name()));
            ok = false;
            continue;
        }
        bool p_ok = reject_unknown_keys(p, kParamKeys, p_path, diags);
        ParamDecl decl;
        p_ok = decode_required_string(p, "name", p_path, decl.name, diags) && p_ok;
        auto t_it = p.find("type");
        if (t_it == p.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", p_path + ".type",
                "Parameter requires 'type'", "TelosType"));
            p_ok = false;
        } else {
            p_ok = decode_type_value(*t_it, p_path + ".type", decl.type, diags) && p_ok;
        }
        if (auto sec_it = p.find("secret"); sec_it != p.end()) {
            if (!sec_it->is_boolean()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch,
                    "TypeMismatch",
                    p_path + ".secret",
                    "Field 'secret' must be a boolean",
                    "bool",
                    sec_it->type_name()));
                p_ok = false;
            } else {
                decl.secret = sec_it->get<bool>();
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

bool decode_expr_list_json(const Json& obj,
                           const char* field_name,
                           const std::string& path,
                           std::vector<Expr>& target,
                           uint32_t depth,
                           std::vector<RepairDiagnostic>& diags) {
    auto it = obj.find(field_name);
    if (it == obj.end() || it->is_null()) {
        return true;
    }
    const std::string list_path = path + "." + field_name;
    if (!it->is_array()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            list_path,
            std::string("Field '") + field_name + "' must be an array",
            "array<Expr>",
            it->type_name()));
        return false;
    }
    bool ok = true;
    target.reserve(it->size());
    for (size_t i = 0; i < it->size(); ++i) {
        Expr e;
        if (decode_expr_json(
                (*it)[i], list_path + "[" + std::to_string(i) + "]", depth, e, diags)) {
            target.push_back(std::move(e));
        } else {
            ok = false;
        }
    }
    return ok;
}

bool decode_extern_json(const Json& j,
                        const std::string& path,
                        ExternFuncDecl& out,
                        std::vector<RepairDiagnostic>& diags) {
    if (!j.is_object()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            path,
            "ExternFuncDecl must be a JSON object",
            "object",
            j.type_name()));
        return false;
    }
    static constexpr std::array<std::string_view, 9> kKeys = {
        {"id", "c_name", "params", "ret_type", "effects", "requires", "ensures",
         "taint_role", "typestate_op"}};
    bool ok = reject_unknown_keys(j, kKeys, path, diags);
    ok = decode_required_string(j, "id", path, out.id, diags) && ok;
    ok = decode_required_string(j, "c_name", path, out.c_name, diags) && ok;
    ok = decode_params_field(j, path, out.params, diags) && ok;

    auto ret_it = j.find("ret_type");
    if (ret_it == j.end()) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".ret_type",
            "ExternFuncDecl requires 'ret_type'", "TelosType"));
        ok = false;
    } else {
        ok = decode_type_value(*ret_it, path + ".ret_type", out.ret_type, diags) && ok;
    }

    ok = decode_effects_field(j, path, out.effects, diags) && ok;
    ok = decode_taint_role_field(j, path, out.taint_role, diags) && ok;
    ok = decode_typestate_op_field(j, path, out.typestate_op, diags) && ok;

    ok = decode_expr_list_json(j, "requires", path, out.requires_exprs, 1, diags) && ok;
    ok = decode_expr_list_json(j, "ensures", path, out.ensures_exprs, 1, diags) && ok;
    return ok;
}

bool decode_test_json(const Json& j,
                      const std::string& path,
                      TestDecl& out,
                      std::vector<RepairDiagnostic>& diags) {
    if (!j.is_object()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            path,
            "TestDecl must be a JSON object",
            "object",
            j.type_name()));
        return false;
    }
    static constexpr std::array<std::string_view, 5> kKeys = {
        {"id", "target_fn_id", "args", "expected_ret", "synthesized"}};
    bool ok = reject_unknown_keys(j, kKeys, path, diags);
    ok = decode_required_string(j, "id", path, out.id, diags) && ok;
    ok = decode_required_string(j, "target_fn_id", path, out.target_fn_id, diags) && ok;
    ok = check_qualified_name_format(out.target_fn_id, path + ".target_fn_id", diags) && ok;
    ok = decode_expr_list_json(j, "args", path, out.args, 1, diags) && ok;

    auto exp_it = j.find("expected_ret");
    if (exp_it != j.end() && !exp_it->is_null()) {
        Expr expected;
        if (decode_expr_json(*exp_it, path + ".expected_ret", 1, expected, diags)) {
            out.expected_ret = std::move(expected);
        } else {
            ok = false;
        }
    }

    auto syn_it = j.find("synthesized");
    if (syn_it != j.end()) {
        if (!syn_it->is_boolean()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                path + ".synthesized",
                "Field 'synthesized' must be a boolean",
                "bool",
                syn_it->type_name()));
            ok = false;
        } else {
            out.synthesized = syn_it->get<bool>();
        }
    }

    return ok;
}

bool decode_func_json(const Json& j,
                      const std::string& path,
                      FuncDecl& out,
                      std::vector<RepairDiagnostic>& diags) {
    if (!j.is_object()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            path,
            "FuncDecl must be a JSON object",
            "object",
            j.type_name()));
        return false;
    }
    static constexpr std::array<std::string_view, 16> kKeys = {{
        "id", "name", "export_c", "constant_time", "visibility", "type_params", "params", "ret_type",
        "effects", "origin", "requires", "ensures", "decreases", "body",
        "taint_role", "typestate_op",
    }};
    bool ok = reject_unknown_keys(j, kKeys, path, diags);
    ok = decode_required_string(j, "id", path, out.id, diags) && ok;
    ok = decode_required_string(j, "name", path, out.name, diags) && ok;
    ok = decode_visibility_field(j, path, out.visibility, &out.visibility_explicit, diags) && ok;
    ok = decode_type_params_json(j, path, out.type_params, diags) && ok;

    auto exp_it = j.find("export_c");
    if (exp_it != j.end()) {
        if (!exp_it->is_boolean()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                path + ".export_c",
                "Field 'export_c' must be a boolean",
                "bool",
                exp_it->type_name()));
            ok = false;
        } else {
            out.export_c = exp_it->get<bool>();
        }
    }

    auto ct_it = j.find("constant_time");
    if (ct_it != j.end()) {
        if (!ct_it->is_boolean()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                path + ".constant_time",
                "Field 'constant_time' must be a boolean",
                "bool",
                ct_it->type_name()));
            ok = false;
        } else {
            out.constant_time = ct_it->get<bool>();
        }
    }

    ok = decode_params_field(j, path, out.params, diags) && ok;

    auto ret_it = j.find("ret_type");
    if (ret_it == j.end()) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".ret_type",
            "FuncDecl requires 'ret_type'", "TelosType"));
        ok = false;
    } else {
        ok = decode_type_value(*ret_it, path + ".ret_type", out.ret_type, diags) && ok;
    }

    ok = decode_effects_field(j, path, out.effects, diags) && ok;
    ok = decode_taint_role_field(j, path, out.taint_role, diags) && ok;
    ok = decode_typestate_op_field(j, path, out.typestate_op, diags) && ok;

    auto orig_it = j.find("origin");
    if (orig_it != j.end() && !orig_it->is_null()) {
        const std::string orig_path = path + ".origin";
        if (!orig_it->is_object()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                orig_path,
                "Field 'origin' must be an object or null",
                "LegacyOrigin",
                orig_it->type_name()));
            ok = false;
        } else {
            static constexpr std::array<std::string_view, 3> kOrigKeys = {
                {"repo", "usr", "legacy_symbol"}};
            bool o_ok = reject_unknown_keys(*orig_it, kOrigKeys, orig_path, diags);
            LegacyOrigin orig;
            o_ok = decode_required_string(*orig_it, "repo", orig_path, orig.repo, diags) && o_ok;
            o_ok = decode_required_string(*orig_it, "usr", orig_path, orig.usr, diags) && o_ok;
            o_ok = decode_required_string(
                       *orig_it, "legacy_symbol", orig_path, orig.legacy_symbol, diags) &&
                   o_ok;
            if (o_ok) {
                out.origin = std::move(orig);
            } else {
                ok = false;
            }
        }
    }

    ok = decode_expr_list_json(j, "requires", path, out.requires_exprs, 1, diags) && ok;
    ok = decode_expr_list_json(j, "ensures", path, out.ensures_exprs, 1, diags) && ok;
    if (auto dec_it = j.find("decreases"); dec_it != j.end() && !dec_it->is_null()) {
        Expr dec;
        if (decode_expr_json(*dec_it, path + ".decreases", 1, dec, diags)) {
            out.decreases_expr = std::move(dec);
        } else {
            ok = false;
        }
    }

    auto body_it = j.find("body");
    if (body_it == j.end() || !body_it->is_array()) {
        diags.push_back(make_diag(
            body_it == j.end() ? ErrorCode::MissingRequiredAttr : ErrorCode::AttrTypeMismatch,
            body_it == j.end() ? "MissingField" : "TypeMismatch",
            path + ".body",
            "FuncDecl requires array 'body'",
            "array<Stmt>",
            body_it == j.end() ? "missing" : body_it->type_name()));
        ok = false;
    } else {
        out.body.reserve(body_it->size());
        for (size_t i = 0; i < body_it->size(); ++i) {
            Stmt s;
            if (decode_stmt_json(
                    (*body_it)[i], path + ".body[" + std::to_string(i) + "]", 1, s, diags)) {
                out.body.push_back(std::move(s));
            } else {
                ok = false;
            }
        }
    }

    return ok;
}

// ============================================================================
// Direct Lite3 Binary Encoder & Decoder (Zero JSON Roundtrip, Bounded Depth)
// ============================================================================

inline constexpr lite3cpp::HashedKey kL3IrVersion("ir_version");
inline constexpr lite3cpp::HashedKey kL3ModuleName("module_name");
inline constexpr lite3cpp::HashedKey kL3Externs("externs");
inline constexpr lite3cpp::HashedKey kL3Functions("functions");
inline constexpr lite3cpp::HashedKey kL3Id("id");
inline constexpr lite3cpp::HashedKey kL3CName("c_name");
inline constexpr lite3cpp::HashedKey kL3Name("name");
inline constexpr lite3cpp::HashedKey kL3ExportC("export_c");
inline constexpr lite3cpp::HashedKey kL3ConstantTime("constant_time");
inline constexpr lite3cpp::HashedKey kL3Secret("secret");
inline constexpr lite3cpp::HashedKey kL3Params("params");
inline constexpr lite3cpp::HashedKey kL3RetType("ret_type");
inline constexpr lite3cpp::HashedKey kL3Effects("effects");
inline constexpr lite3cpp::HashedKey kL3Origin("origin");
inline constexpr lite3cpp::HashedKey kL3Repo("repo");
inline constexpr lite3cpp::HashedKey kL3Usr("usr");
inline constexpr lite3cpp::HashedKey kL3LegacySymbol("legacy_symbol");
inline constexpr lite3cpp::HashedKey kL3Requires("requires");
inline constexpr lite3cpp::HashedKey kL3Ensures("ensures");
inline constexpr lite3cpp::HashedKey kL3Body("body");
inline constexpr lite3cpp::HashedKey kL3Kind("kind");
inline constexpr lite3cpp::HashedKey kL3Value("value");
inline constexpr lite3cpp::HashedKey kL3Op("op");
inline constexpr lite3cpp::HashedKey kL3Operand("operand");
inline constexpr lite3cpp::HashedKey kL3Lhs("lhs");
inline constexpr lite3cpp::HashedKey kL3Rhs("rhs");
inline constexpr lite3cpp::HashedKey kL3CalleeId("callee_id");
inline constexpr lite3cpp::HashedKey kL3Args("args");
inline constexpr lite3cpp::HashedKey kL3Type("type");
inline constexpr lite3cpp::HashedKey kL3Init("init");
inline constexpr lite3cpp::HashedKey kL3Cond("cond");
inline constexpr lite3cpp::HashedKey kL3ThenBody("then_body");
inline constexpr lite3cpp::HashedKey kL3ElseBody("else_body");
inline constexpr lite3cpp::HashedKey kL3Invariants("invariants");
inline constexpr lite3cpp::HashedKey kL3Decreases("decreases");
inline constexpr lite3cpp::HashedKey kL3Expr("expr");
inline constexpr lite3cpp::HashedKey kL3Tests("tests");
inline constexpr lite3cpp::HashedKey kL3TargetFnId("target_fn_id");
inline constexpr lite3cpp::HashedKey kL3ExpectedRet("expected_ret");
inline constexpr lite3cpp::HashedKey kL3Synthesized("synthesized");
inline constexpr lite3cpp::HashedKey kL3Structs("structs");
inline constexpr lite3cpp::HashedKey kL3Align("align");
inline constexpr lite3cpp::HashedKey kL3Linear("linear");
inline constexpr lite3cpp::HashedKey kL3Enums("enums");
inline constexpr lite3cpp::HashedKey kL3Fields("fields");
inline constexpr lite3cpp::HashedKey kL3Variants("variants");
inline constexpr lite3cpp::HashedKey kL3Payload("payload");
inline constexpr lite3cpp::HashedKey kL3TaintRole("taint_role");
inline constexpr lite3cpp::HashedKey kL3TypestateOp("typestate_op");
inline constexpr lite3cpp::HashedKey kL3Elem("elem");
inline constexpr lite3cpp::HashedKey kL3Ok("ok");
inline constexpr lite3cpp::HashedKey kL3Err("err");
inline constexpr lite3cpp::HashedKey kL3TypeName("type_name");
inline constexpr lite3cpp::HashedKey kL3FieldValues("field_values");
inline constexpr lite3cpp::HashedKey kL3Base("base");
inline constexpr lite3cpp::HashedKey kL3FieldName("field_name");
inline constexpr lite3cpp::HashedKey kL3EnumName("enum_name");
inline constexpr lite3cpp::HashedKey kL3VariantName("variant_name");
inline constexpr lite3cpp::HashedKey kL3OkType("ok_type");
inline constexpr lite3cpp::HashedKey kL3ErrType("err_type");
inline constexpr lite3cpp::HashedKey kL3Slice("slice");
inline constexpr lite3cpp::HashedKey kL3Index("index");
inline constexpr lite3cpp::HashedKey kL3VarName("var_name");
inline constexpr lite3cpp::HashedKey kL3Scrutinee("scrutinee");
inline constexpr lite3cpp::HashedKey kL3Arms("arms");
inline constexpr lite3cpp::HashedKey kL3BindName("bind_name");
inline constexpr lite3cpp::HashedKey kL3Globals("globals");
inline constexpr lite3cpp::HashedKey kL3TargetType("target_type");
inline constexpr lite3cpp::HashedKey kL3ElemType("elem_type");
inline constexpr lite3cpp::HashedKey kL3Len("len");
inline constexpr lite3cpp::HashedKey kL3Buf("buf");
inline constexpr lite3cpp::HashedKey kL3Target("target");
inline constexpr lite3cpp::HashedKey kL3Order("order");
inline constexpr lite3cpp::HashedKey kL3Delta("delta");
inline constexpr lite3cpp::HashedKey kL3Expected("expected");
inline constexpr lite3cpp::HashedKey kL3Desired("desired");
inline constexpr lite3cpp::HashedKey kL3SuccessOrder("success_order");
inline constexpr lite3cpp::HashedKey kL3FailureOrder("failure_order");
inline constexpr lite3cpp::HashedKey kL3HandleVar("handle_var");
inline constexpr lite3cpp::HashedKey kL3Start("start");
inline constexpr lite3cpp::HashedKey kL3Dst("dst");
inline constexpr lite3cpp::HashedKey kL3DstOfs("dst_ofs");
inline constexpr lite3cpp::HashedKey kL3Src("src");
inline constexpr lite3cpp::HashedKey kL3SrcOfs("src_ofs");
inline constexpr lite3cpp::HashedKey kL3MutexExpr("mutex_expr");
inline constexpr lite3cpp::HashedKey kL3GuardName("guard_name");
inline constexpr lite3cpp::HashedKey kL3Imports("imports");
inline constexpr lite3cpp::HashedKey kL3Alias("alias");
inline constexpr lite3cpp::HashedKey kL3Symbols("symbols");
inline constexpr lite3cpp::HashedKey kL3Visibility("visibility");
inline constexpr lite3cpp::HashedKey kL3TypeParams("type_params");
inline constexpr lite3cpp::HashedKey kL3TypeArgs("type_args");
inline constexpr lite3cpp::HashedKey kL3Offset("offset");
inline constexpr lite3cpp::HashedKey kL3ValueType("value_type");
inline constexpr lite3cpp::HashedKey kL3Cap("cap");
inline constexpr lite3cpp::HashedKey kL3Arena("arena");
inline constexpr lite3cpp::HashedKey kL3FnPtrType("fn_ptr_type");
inline constexpr lite3cpp::HashedKey kL3Callee("callee");
inline constexpr lite3cpp::HashedKey kL3CondVar("condvar");
inline constexpr lite3cpp::HashedKey kL3Mutex("mutex");
inline constexpr lite3cpp::HashedKey kL3TimeoutNs("timeout_ns");
inline constexpr lite3cpp::HashedKey kL3Arc("arc");
inline constexpr lite3cpp::HashedKey kL3RwLockExpr("rwlock_expr");
inline constexpr lite3cpp::HashedKey kL3Ret("ret");
inline constexpr lite3cpp::HashedKey kL3Vec("vec");
inline constexpr lite3cpp::HashedKey kL3DropFn("drop_fn");
inline constexpr lite3cpp::HashedKey kL3Tag("tag");
inline constexpr lite3cpp::HashedKey kL3Raw("raw");
inline constexpr lite3cpp::HashedKey kL3Ptr("ptr");
inline constexpr lite3cpp::HashedKey kL3Size("size");
inline constexpr lite3cpp::HashedKey kL3A("a");
inline constexpr lite3cpp::HashedKey kL3B("b");
inline constexpr lite3cpp::HashedKey kL3Needle("needle");
inline constexpr lite3cpp::HashedKey kL3Additional("additional");
inline constexpr lite3cpp::HashedKey kL3NewLen("new_len");
inline constexpr lite3cpp::HashedKey kL3BigEndian("big_endian");
inline constexpr lite3cpp::HashedKey kL3Ns("ns");
inline constexpr lite3cpp::HashedKey kL3ReprC("repr_c");
inline constexpr lite3cpp::HashedKey kL3ByteOffset("byte_offset");

std::string_view l3_type_name(lite3cpp::Type t) noexcept {
    switch (t) {
        case lite3cpp::Type::Null:    return "null";
        case lite3cpp::Type::Bool:    return "boolean";
        case lite3cpp::Type::Int64:   return "integer";
        case lite3cpp::Type::Float64: return "float";
        case lite3cpp::Type::Bytes:   return "bytes";
        case lite3cpp::Type::String:  return "string";
        case lite3cpp::Type::Object:  return "object";
        case lite3cpp::Type::Array:   return "array";
        default:                      return "invalid";
    }
}

bool check_encode_size_l3(const lite3cpp::Buffer& buf,
                          size_t extra_bytes,
                          const std::string& path,
                          std::vector<RepairDiagnostic>& diags) {
    if (extra_bytes > kMaxWireBytes || buf.size() > kMaxWireBytes - extra_bytes) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "InputTooLarge",
            path,
            "Encoded Lite3 output exceeds kMaxWireBytes (" + std::to_string(kMaxWireBytes) + ")",
            "<= " + std::to_string(kMaxWireBytes) + " bytes",
            std::to_string(buf.size() + extra_bytes) + " bytes"));
        return false;
    }
    return true;
}

bool encode_type_l3(lite3cpp::Buffer& buf,
                    size_t obj_ofs,
                    const lite3cpp::HashedKey& key,
                    const TelosType& t,
                    const std::string& path,
                    uint32_t type_depth,
                    std::vector<RepairDiagnostic>& diags);

bool encode_compound_type_l3(lite3cpp::Buffer& buf,
                             size_t t_ofs,
                             const TelosType& t,
                             const std::string& path,
                             uint32_t type_depth,
                             std::vector<RepairDiagnostic>& diags) {
    buf.set_str(t_ofs, kL3Kind,
                (t.kind == TypeKind::Handle && t.is_linear)
                    ? std::string_view("linear_handle")
                    : primitive_type_to_string(t.kind));
    switch (t.kind) {
        case TypeKind::Struct:
        case TypeKind::Enum:
        case TypeKind::Handle:
        case TypeKind::TypeParam:
            if (!check_encode_size_l3(buf, t.name.size(), path + ".name", diags)) {
                return false;
            }
            buf.set_str(t_ofs, kL3Name, t.name);
            return check_encode_size_l3(buf, 0, path, diags);
        case TypeKind::StackBuf: {
            const TelosType default_void{TypeKind::Void};
            if (!encode_type_l3(buf, t_ofs, kL3Elem, t.elem ? *t.elem : default_void,
                                path + ".elem", type_depth + 1, diags)) {
                return false;
            }
            buf.set_i64(t_ofs, kL3Len, static_cast<int64_t>(t.array_len));
            return check_encode_size_l3(buf, 0, path, diags);
        }
        case TypeKind::TypeApp: {
            if (!check_encode_size_l3(buf, t.name.size(), path + ".name", diags)) {
                return false;
            }
            buf.set_str(t_ofs, kL3Name, t.name);
            const size_t arr_ofs = buf.set_arr(t_ofs, kL3TypeArgs);
            for (size_t i = 0; i < t.type_args.size(); ++i) {
                const std::string apath = path + ".type_args[" + std::to_string(i) + "]";
                if (type_depth + 1 > kMaxTypeDepth) {
                    diags.push_back(make_diag(
                        ErrorCode::DepthLimitExceeded, "DepthLimitExceeded", apath,
                        "Type nesting depth exceeds kMaxTypeDepth (" + std::to_string(kMaxTypeDepth) + ")",
                        "<= " + std::to_string(kMaxTypeDepth),
                        std::to_string(type_depth + 1)));
                    return false;
                }
                if (is_primitive_kind(t.type_args[i].kind)) {
                    buf.arr_append_str(arr_ofs, primitive_type_to_string(t.type_args[i].kind));
                } else {
                    const size_t elem_ofs = buf.arr_append_obj(arr_ofs);
                    if (!encode_compound_type_l3(buf, elem_ofs, t.type_args[i], apath, type_depth + 1, diags)) {
                        return false;
                    }
                }
            }
            return check_encode_size_l3(buf, 0, path, diags);
        }
        case TypeKind::Result: {
            const TelosType default_void{TypeKind::Void};
            if (!encode_type_l3(buf, t_ofs, kL3Ok, t.elem ? *t.elem : default_void,
                                path + ".ok", type_depth + 1, diags)) {
                return false;
            }
            return encode_type_l3(buf, t_ofs, kL3Err, t.err_type ? *t.err_type : default_void,
                                  path + ".err", type_depth + 1, diags);
        }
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
        case TypeKind::Vec: {
            const TelosType default_void{TypeKind::Void};
            return encode_type_l3(buf, t_ofs, kL3Elem, t.elem ? *t.elem : default_void,
                                  path + ".elem", type_depth + 1, diags);
        }
        case TypeKind::FnPtr: {
            const size_t p_arr = buf.set_arr(t_ofs, kL3Params);
            for (size_t i = 0; i < t.fn_params.size(); ++i) {
                const auto& pt = t.fn_params[i];
                if (is_primitive_kind(pt.kind)) {
                    buf.arr_append_str(p_arr, primitive_type_to_string(pt.kind));
                } else {
                    const size_t pt_ofs = buf.arr_append_obj(p_arr);
                    if (!encode_type_l3(buf, pt_ofs, kL3Elem, pt, path + ".params[" + std::to_string(i) + "]",
                                        type_depth + 1, diags)) {
                        return false;
                    }
                }
            }
            const TelosType default_void{TypeKind::Void};
            if (!encode_type_l3(buf, t_ofs, kL3Ret, t.elem ? *t.elem : default_void,
                                path + ".ret", type_depth + 1, diags)) {
                return false;
            }
            const size_t e_arr = buf.set_arr(t_ofs, kL3Effects);
            for (const auto& ename : effects_to_names(t.fn_effects)) {
                buf.arr_append_str(e_arr, ename);
            }
            return true;
        }
        default:
            return true;
    }
}

bool encode_type_args_l3(lite3cpp::Buffer& buf,
                         size_t obj_ofs,
                         const std::vector<TelosType>& type_args,
                         const std::string& path,
                         std::vector<RepairDiagnostic>& diags) {
    if (type_args.empty()) {
        return true;
    }
    const size_t arr_ofs = buf.set_arr(obj_ofs, kL3TypeArgs);
    for (size_t i = 0; i < type_args.size(); ++i) {
        const std::string apath = path + ".type_args[" + std::to_string(i) + "]";
        if (is_primitive_kind(type_args[i].kind)) {
            buf.arr_append_str(arr_ofs, primitive_type_to_string(type_args[i].kind));
        } else {
            const size_t elem_ofs = buf.arr_append_obj(arr_ofs);
            if (!encode_compound_type_l3(buf, elem_ofs, type_args[i], apath, 0, diags)) {
                return false;
            }
        }
    }
    return check_encode_size_l3(buf, 0, path + ".type_args", diags);
}

bool encode_type_params_l3(lite3cpp::Buffer& buf,
                           size_t obj_ofs,
                           const std::vector<std::string>& type_params,
                           const std::string& path,
                           std::vector<RepairDiagnostic>& diags) {
    if (type_params.empty()) {
        return true;
    }
    const size_t arr_ofs = buf.set_arr(obj_ofs, kL3TypeParams);
    for (const auto& tp : type_params) {
        if (!check_encode_size_l3(buf, tp.size(), path + ".type_params", diags)) {
            return false;
        }
        buf.arr_append_str(arr_ofs, tp);
    }
    return check_encode_size_l3(buf, 0, path + ".type_params", diags);
}

bool encode_type_l3(lite3cpp::Buffer& buf,
                    size_t obj_ofs,
                    const lite3cpp::HashedKey& key,
                    const TelosType& t,
                    const std::string& path,
                    uint32_t type_depth,
                    std::vector<RepairDiagnostic>& diags) {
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
    if (!check_encode_size_l3(buf, 0, path, diags)) {
        return false;
    }
    if (is_primitive_kind(t.kind)) {
        buf.set_str(obj_ofs, key, primitive_type_to_string(t.kind));
        return true;
    }
    const size_t t_ofs = buf.set_obj(obj_ofs, key);
    return encode_compound_type_l3(buf, t_ofs, t, path, type_depth, diags);
}

bool encode_import_l3(lite3cpp::Buffer& buf,
                      size_t obj_ofs,
                      const ImportDecl& imp,
                      const std::string& path,
                      std::vector<RepairDiagnostic>& diags) {
    if (!check_encode_size_l3(buf, imp.module_name.size() + imp.alias.size(), path, diags)) {
        return false;
    }
    buf.set_str(obj_ofs, kL3ModuleName, imp.module_name);
    if (!imp.alias.empty()) {
        buf.set_str(obj_ofs, kL3Alias, imp.alias);
    }
    if (!imp.symbols.empty()) {
        const size_t syms_ofs = buf.set_arr(obj_ofs, kL3Symbols);
        for (const auto& s : imp.symbols) {
            if (!check_encode_size_l3(buf, s.size(), path + ".symbols", diags)) {
                return false;
            }
            buf.arr_append_str(syms_ofs, s);
        }
    }
    return check_encode_size_l3(buf, 0, path, diags);
}

bool encode_expr_l3(lite3cpp::Buffer& buf,
                    size_t obj_ofs,
                    const Expr& expr,
                    const std::string& path,
                    uint32_t depth,
                    std::vector<RepairDiagnostic>& diags);

bool encode_struct_l3(lite3cpp::Buffer& buf,
                      size_t obj_ofs,
                      const StructDecl& s,
                      const std::string& path,
                      std::vector<RepairDiagnostic>& diags,
                      bool emit_vis = false) {
    if (!check_encode_size_l3(buf, s.name.size(), path + ".name", diags)) {
        return false;
    }
    buf.set_str(obj_ofs, kL3Name, s.name);
    if (emit_vis || s.visibility != Visibility::Private) {
        buf.set_str(obj_ofs, kL3Visibility, visibility_to_string(s.visibility));
    }
    if (!encode_type_params_l3(buf, obj_ofs, s.type_params, path, diags)) {
        return false;
    }
    if (s.align_bytes > 0) {
        buf.set_i64(obj_ofs, kL3Align, static_cast<int64_t>(s.align_bytes));
    }
    if (s.is_linear) {
        buf.set_bool(obj_ofs, kL3Linear, true);
    }
    if (s.repr_c) {
        buf.set_bool(obj_ofs, kL3ReprC, true);
    }
    const size_t arr_ofs = buf.set_arr(obj_ofs, kL3Fields);
    for (size_t i = 0; i < s.fields.size(); ++i) {
        const std::string fpath = path + ".fields[" + std::to_string(i) + "]";
        if (!check_encode_size_l3(buf, s.fields[i].name.size(), fpath + ".name", diags)) {
            return false;
        }
        const size_t f_ofs = buf.arr_append_obj(arr_ofs);
        buf.set_str(f_ofs, kL3Name, s.fields[i].name);
        if (!encode_type_l3(buf, f_ofs, kL3Type, s.fields[i].type, fpath + ".type", 0, diags)) {
            return false;
        }
        if (s.fields[i].align_bytes > 0) {
            buf.set_i64(f_ofs, kL3Align, static_cast<int64_t>(s.fields[i].align_bytes));
        }
    }
    if (!s.invariants.empty()) {
        const size_t inv_ofs = buf.set_arr(obj_ofs, kL3Invariants);
        for (size_t i = 0; i < s.invariants.size(); ++i) {
            const size_t elem_ofs = buf.arr_append_obj(inv_ofs);
            if (!encode_expr_l3(buf, elem_ofs, s.invariants[i],
                                path + ".invariants[" + std::to_string(i) + "]", 0, diags)) {
                return false;
            }
        }
    }
    return check_encode_size_l3(buf, 0, path, diags);
}

bool encode_enum_l3(lite3cpp::Buffer& buf,
                    size_t obj_ofs,
                    const EnumDecl& e,
                    const std::string& path,
                    std::vector<RepairDiagnostic>& diags,
                    bool emit_vis = false) {
    if (!check_encode_size_l3(buf, e.name.size(), path + ".name", diags)) {
        return false;
    }
    buf.set_str(obj_ofs, kL3Name, e.name);
    if (emit_vis || e.visibility != Visibility::Private) {
        buf.set_str(obj_ofs, kL3Visibility, visibility_to_string(e.visibility));
    }
    const size_t arr_ofs = buf.set_arr(obj_ofs, kL3Variants);
    for (size_t i = 0; i < e.variants.size(); ++i) {
        const std::string vpath = path + ".variants[" + std::to_string(i) + "]";
        if (!check_encode_size_l3(buf, e.variants[i].name.size(), vpath + ".name", diags)) {
            return false;
        }
        const size_t v_ofs = buf.arr_append_obj(arr_ofs);
        buf.set_str(v_ofs, kL3Name, e.variants[i].name);
        if (e.variants[i].payload.has_value()) {
            if (!encode_type_l3(buf, v_ofs, kL3Payload, *e.variants[i].payload, vpath + ".payload", 0, diags)) {
                return false;
            }
        }
    }
    return check_encode_size_l3(buf, 0, path, diags);
}

bool encode_expr_l3(lite3cpp::Buffer& buf,
                    size_t obj_ofs,
                    const Expr& expr,
                    const std::string& path,
                    uint32_t depth,
                    std::vector<RepairDiagnostic>& diags) {
    if (!check_encode_size_l3(buf, 0, path, diags)) {
        return false;
    }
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

    return std::visit(
        [&](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool>) {
                buf.set_str(obj_ofs, kL3Kind, "lit_bool");
                buf.set_bool(obj_ofs, kL3Value, node.value);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                buf.set_str(obj_ofs, kL3Kind, "lit_i32");
                buf.set_i64(obj_ofs, kL3Value, static_cast<int64_t>(node.value));
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                buf.set_str(obj_ofs, kL3Kind, "lit_i64");
                buf.set_i64(obj_ofs, kL3Value, node.value);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                if (!check_encode_size_l3(buf, node.value.size(), path + ".value", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "lit_str_z");
                buf.set_str(obj_ofs, kL3Value, node.value);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                if (!check_encode_size_l3(buf, node.name.size(), path + ".name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "var");
                buf.set_str(obj_ofs, kL3Name, node.name);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (!node.operand) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr,
                        "NullOperand",
                        path + ".operand",
                        "Unary expression has null operand"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "unary");
                buf.set_str(obj_ofs, kL3Op, unary_op_to_string(node.op));
                const size_t op_ofs = buf.set_obj(obj_ofs, kL3Operand);
                return encode_expr_l3(buf, op_ofs, *node.operand, path + ".operand", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (!node.lhs || !node.rhs) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr,
                        "NullOperand",
                        path,
                        "Binary expression has null lhs or rhs"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "binary");
                buf.set_str(obj_ofs, kL3Op, binary_op_to_string(node.op));
                const size_t lhs_ofs = buf.set_obj(obj_ofs, kL3Lhs);
                if (!encode_expr_l3(buf, lhs_ofs, *node.lhs, path + ".lhs", depth + 1, diags)) {
                    return false;
                }
                const size_t rhs_ofs = buf.set_obj(obj_ofs, kL3Rhs);
                return encode_expr_l3(buf, rhs_ofs, *node.rhs, path + ".rhs", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                if (!check_encode_size_l3(buf, node.callee_id.size(), path + ".callee_id", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "call");
                buf.set_str(obj_ofs, kL3CalleeId, node.callee_id);
                if (!encode_type_args_l3(buf, obj_ofs, node.type_args, path, diags)) {
                    return false;
                }
                const size_t args_ofs = buf.set_arr(obj_ofs, kL3Args);
                for (size_t i = 0; i < node.args.size(); ++i) {
                    const size_t elem_ofs = buf.arr_append_obj(args_ofs);
                    if (!encode_expr_l3(buf,
                                        elem_ofs,
                                        node.args[i],
                                        path + ".args[" + std::to_string(i) + "]",
                                        depth + 1,
                                        diags)) {
                        return false;
                    }
                }
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                if (!check_encode_size_l3(buf, node.type_name.size(), path + ".type_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "struct_init");
                buf.set_str(obj_ofs, kL3TypeName, node.type_name);
                if (!encode_type_args_l3(buf, obj_ofs, node.type_args, path, diags)) {
                    return false;
                }
                const size_t vals_ofs = buf.set_arr(obj_ofs, kL3FieldValues);
                for (size_t i = 0; i < node.field_values.size(); ++i) {
                    const size_t elem_ofs = buf.arr_append_obj(vals_ofs);
                    if (!encode_expr_l3(buf, elem_ofs, node.field_values[i],
                                        path + ".field_values[" + std::to_string(i) + "]",
                                        depth + 1, diags)) {
                        return false;
                    }
                }
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (!node.base) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".base",
                        "FieldGet expression has null base"));
                    return false;
                }
                if (!check_encode_size_l3(buf, node.field_name.size(), path + ".field_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "field_get");
                const size_t base_ofs = buf.set_obj(obj_ofs, kL3Base);
                if (!encode_expr_l3(buf, base_ofs, *node.base, path + ".base", depth + 1, diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3FieldName, node.field_name);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (!check_encode_size_l3(buf, node.enum_name.size(), path + ".enum_name", diags) ||
                    !check_encode_size_l3(buf, node.variant_name.size(), path + ".variant_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "enum_init");
                buf.set_str(obj_ofs, kL3EnumName, node.enum_name);
                buf.set_str(obj_ofs, kL3VariantName, node.variant_name);
                if (node.payload) {
                    const size_t p_ofs = buf.set_obj(obj_ofs, kL3Payload);
                    if (!encode_expr_l3(buf, p_ofs, *node.payload, path + ".payload", depth + 1, diags)) {
                        return false;
                    }
                }
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr>) {
                if (!node.value) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".value",
                        "OkExpr has null value"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "ok");
                if (!encode_type_l3(buf, obj_ofs, kL3OkType, node.ok_type, path + ".ok_type", 1, diags) ||
                    !encode_type_l3(buf, obj_ofs, kL3ErrType, node.err_type, path + ".err_type", 1, diags)) {
                    return false;
                }
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, v_ofs, *node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::ErrExpr>) {
                if (!node.value) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".value",
                        "ErrExpr has null value"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "err");
                if (!encode_type_l3(buf, obj_ofs, kL3OkType, node.ok_type, path + ".ok_type", 1, diags) ||
                    !encode_type_l3(buf, obj_ofs, kL3ErrType, node.err_type, path + ".err_type", 1, diags)) {
                    return false;
                }
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, v_ofs, *node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (!node.slice) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".slice",
                        "SliceLen has null slice"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "slice_len");
                const size_t s_ofs = buf.set_obj(obj_ofs, kL3Slice);
                return encode_expr_l3(buf, s_ofs, *node.slice, path + ".slice", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (!node.slice || !node.index) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path,
                        "SliceIndex has null slice or index"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "slice_index");
                const size_t s_ofs = buf.set_obj(obj_ofs, kL3Slice);
                if (!encode_expr_l3(buf, s_ofs, *node.slice, path + ".slice", depth + 1, diags)) {
                    return false;
                }
                const size_t i_ofs = buf.set_obj(obj_ofs, kL3Index);
                return encode_expr_l3(buf, i_ofs, *node.index, path + ".index", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (!node.slice || !node.start || !node.len) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path,
                        "SubSlice has null slice, start, or len"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "subslice");
                const size_t s_ofs = buf.set_obj(obj_ofs, kL3Slice);
                if (!encode_expr_l3(buf, s_ofs, *node.slice, path + ".slice", depth + 1, diags)) {
                    return false;
                }
                const size_t st_ofs = buf.set_obj(obj_ofs, kL3Start);
                if (!encode_expr_l3(buf, st_ofs, *node.start, path + ".start", depth + 1, diags)) {
                    return false;
                }
                const size_t ln_ofs = buf.set_obj(obj_ofs, kL3Len);
                return encode_expr_l3(buf, ln_ofs, *node.len, path + ".len", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                if (!node.slice || !node.offset) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path,
                        "SliceLoadLe has null slice or offset"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "slice_load_le");
                if (!encode_type_l3(buf, obj_ofs, kL3TargetType, node.target_type,
                                    path + ".target_type", 0, diags)) {
                    return false;
                }
                const size_t s_ofs = buf.set_obj(obj_ofs, kL3Slice);
                if (!encode_expr_l3(buf, s_ofs, *node.slice, path + ".slice", depth + 1, diags)) {
                    return false;
                }
                const size_t o_ofs = buf.set_obj(obj_ofs, kL3Offset);
                return encode_expr_l3(buf, o_ofs, *node.offset, path + ".offset", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::Borrow>) {
                if (!check_encode_size_l3(buf, node.var_name.size(), path + ".var_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "borrow");
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                if (!check_encode_size_l3(buf, node.var_name.size(), path + ".var_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "borrow_mut");
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                if (!node.operand) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".operand",
                        "Deref has null operand"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "deref");
                const size_t op_ofs = buf.set_obj(obj_ofs, kL3Operand);
                return encode_expr_l3(buf, op_ofs, *node.operand, path + ".operand", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                buf.set_str(obj_ofs, kL3Kind, "lit_u32");
                buf.set_i64(obj_ofs, kL3Value, static_cast<int64_t>(node.value));
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                buf.set_str(obj_ofs, kL3Kind, "lit_u64");
                buf.set_i64(obj_ofs, kL3Value, std::bit_cast<int64_t>(node.value));
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                buf.set_str(obj_ofs, kL3Kind, "lit_f32");
                if (std::isfinite(node.value)) {
                    buf.set_f64(obj_ofs, kL3Value, static_cast<double>(node.value));
                } else {
                    buf.set_str(obj_ofs, kL3Value, format_nonfinite_f32(node.value));
                }
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                buf.set_str(obj_ofs, kL3Kind, "lit_f64");
                if (std::isfinite(node.value)) {
                    buf.set_f64(obj_ofs, kL3Value, node.value);
                } else {
                    buf.set_str(obj_ofs, kL3Value, format_nonfinite_f64(node.value));
                }
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                if (!node.operand) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".operand",
                        "Cast has null operand"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "cast");
                if (!encode_type_l3(buf, obj_ofs, kL3TargetType, node.target_type,
                                    path + ".target_type", 0, diags)) {
                    return false;
                }
                const size_t op_ofs = buf.set_obj(obj_ofs, kL3Operand);
                return encode_expr_l3(buf, op_ofs, *node.operand, path + ".operand", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                if (!node.operand) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".operand",
                        "BitCast has null operand"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "bitcast");
                if (!encode_type_l3(buf, obj_ofs, kL3TargetType, node.target_type,
                                    path + ".target_type", 0, diags)) {
                    return false;
                }
                const size_t op_ofs = buf.set_obj(obj_ofs, kL3Operand);
                return encode_expr_l3(buf, op_ofs, *node.operand, path + ".operand", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                if (!node.value) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".value",
                        "BoxNew has null value"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "box_new");
                if (!encode_type_l3(buf, obj_ofs, kL3ElemType, node.elem_type,
                                    path + ".elem_type", 2, diags)) {
                    return false;
                }
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, v_ofs, *node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                if (!node.len) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".len",
                        "BufAlloc has null len"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "buf_alloc");
                if (!encode_type_l3(buf, obj_ofs, kL3ElemType, node.elem_type,
                                    path + ".elem_type", 2, diags)) {
                    return false;
                }
                if (node.align_bytes > 0) {
                    buf.set_i64(obj_ofs, kL3Align, static_cast<int64_t>(node.align_bytes));
                }
                const size_t l_ofs = buf.set_obj(obj_ofs, kL3Len);
                return encode_expr_l3(buf, l_ofs, *node.len, path + ".len", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                buf.set_str(obj_ofs, kL3Kind, "stack_buf_zero");
                if (!encode_type_l3(buf, obj_ofs, kL3ElemType, node.elem_type,
                                    path + ".elem_type", 2, diags)) {
                    return false;
                }
                buf.set_i64(obj_ofs, kL3Len, static_cast<int64_t>(node.len));
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                if (!node.cap) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".cap",
                        "ArenaCreate has null cap"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "arena_create");
                if (node.align_bytes > 0) {
                    buf.set_i64(obj_ofs, kL3Align, static_cast<int64_t>(node.align_bytes));
                }
                const size_t c_ofs = buf.set_obj(obj_ofs, kL3Cap);
                return encode_expr_l3(buf, c_ofs, *node.cap, path + ".cap", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                if (!node.len) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".len",
                        "ArenaAlloc has null len"));
                    return false;
                }
                if (!check_encode_size_l3(buf, node.var_name.size(), path + ".var_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "arena_alloc");
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                if (!encode_type_l3(buf, obj_ofs, kL3ElemType, node.elem_type,
                                    path + ".elem_type", 2, diags)) {
                    return false;
                }
                if (node.align_bytes > 0) {
                    buf.set_i64(obj_ofs, kL3Align, static_cast<int64_t>(node.align_bytes));
                }
                const size_t l_ofs = buf.set_obj(obj_ofs, kL3Len);
                return encode_expr_l3(buf, l_ofs, *node.len, path + ".len", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                 std::is_same_v<T, Expr::ArenaCap>) {
                if (!node.arena) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".arena",
                        "ArenaUsed/ArenaCap has null arena"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind,
                            std::is_same_v<T, Expr::ArenaUsed> ? "arena_used" : "arena_cap");
                const size_t a_ofs = buf.set_obj(obj_ofs, kL3Arena);
                return encode_expr_l3(buf, a_ofs, *node.arena, path + ".arena", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (!node.buf) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".buf",
                        "BufLen has null buf"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "buf_len");
                const size_t b_ofs = buf.set_obj(obj_ofs, kL3Buf);
                return encode_expr_l3(buf, b_ofs, *node.buf, path + ".buf", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::BufAsSlice>) {
                if (!check_encode_size_l3(buf, node.var_name.size(), path + ".var_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "buf_as_slice");
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::BufAsMutSlice>) {
                if (!check_encode_size_l3(buf, node.var_name.size(), path + ".var_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "buf_as_mut_slice");
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew>) {
                if (!node.init) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".init",
                        "MutexNew has null init"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "mutex_new");
                if (!encode_type_l3(buf, obj_ofs, kL3ElemType, node.elem_type,
                                    path + ".elem_type", 1, diags)) {
                    return false;
                }
                const size_t i_ofs = buf.set_obj(obj_ofs, kL3Init);
                return encode_expr_l3(buf, i_ofs, *node.init, path + ".init", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::AtomicNew>) {
                if (!node.init) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".init",
                        "AtomicNew has null init"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "atomic_new");
                if (!encode_type_l3(buf, obj_ofs, kL3ElemType, node.elem_type,
                                    path + ".elem_type", 1, diags)) {
                    return false;
                }
                const size_t i_ofs = buf.set_obj(obj_ofs, kL3Init);
                return encode_expr_l3(buf, i_ofs, *node.init, path + ".init", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                if (!node.target) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path + ".target",
                        "AtomicLoad has null target"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "atomic_load");
                buf.set_str(obj_ofs, kL3Order, memory_order_to_string(node.order));
                const size_t t_ofs = buf.set_obj(obj_ofs, kL3Target);
                return encode_expr_l3(buf, t_ofs, *node.target, path + ".target", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                if (!node.target || !node.delta) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path,
                        "AtomicFetchAdd has null target or delta"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "atomic_fetch_add");
                buf.set_str(obj_ofs, kL3Order, memory_order_to_string(node.order));
                const size_t t_ofs = buf.set_obj(obj_ofs, kL3Target);
                if (!encode_expr_l3(buf, t_ofs, *node.target, path + ".target", depth + 1, diags)) {
                    return false;
                }
                const size_t d_ofs = buf.set_obj(obj_ofs, kL3Delta);
                return encode_expr_l3(buf, d_ofs, *node.delta, path + ".delta", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                if (!node.target || !node.expected || !node.desired) {
                    diags.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "NullOperand", path,
                        "AtomicCas has null target, expected, or desired"));
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "atomic_cas");
                buf.set_str(obj_ofs, kL3SuccessOrder, memory_order_to_string(node.success_order));
                buf.set_str(obj_ofs, kL3FailureOrder, memory_order_to_string(node.failure_order));
                const size_t t_ofs = buf.set_obj(obj_ofs, kL3Target);
                if (!encode_expr_l3(buf, t_ofs, *node.target, path + ".target", depth + 1, diags)) {
                    return false;
                }
                const size_t e_ofs = buf.set_obj(obj_ofs, kL3Expected);
                if (!encode_expr_l3(buf, e_ofs, *node.expected, path + ".expected", depth + 1, diags)) {
                    return false;
                }
                const size_t d_ofs = buf.set_obj(obj_ofs, kL3Desired);
                return encode_expr_l3(buf, d_ofs, *node.desired, path + ".desired", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                if (!check_encode_size_l3(buf, node.callee_id.size(), path + ".callee_id", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "spawn");
                buf.set_str(obj_ofs, kL3CalleeId, node.callee_id);
                const size_t args_ofs = buf.set_arr(obj_ofs, kL3Args);
                for (size_t i = 0; i < node.args.size(); ++i) {
                    const size_t elem_ofs = buf.arr_append_obj(args_ofs);
                    if (!encode_expr_l3(buf, elem_ofs, node.args[i],
                                        path + ".args[" + std::to_string(i) + "]",
                                        depth + 1, diags)) {
                        return false;
                    }
                }
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::Join>) {
                if (!check_encode_size_l3(buf, node.handle_var.size(), path + ".handle_var", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "join");
                buf.set_str(obj_ofs, kL3HandleVar, node.handle_var);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                buf.set_str(obj_ofs, kL3Kind, "fn_addr");
                buf.set_str(obj_ofs, kL3CalleeId, node.callee_id);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::FnPtrNull>) {
                buf.set_str(obj_ofs, kL3Kind, "fn_ptr_null");
                return encode_type_l3(buf, obj_ofs, kL3FnPtrType, node.fn_ptr_type, path + ".fn_ptr_type", 0, diags);
            } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                if (!node.operand) return false;
                buf.set_str(obj_ofs, kL3Kind, "fn_ptr_is_null");
                const size_t op_ofs = buf.set_obj(obj_ofs, kL3Operand);
                return encode_expr_l3(buf, op_ofs, *node.operand, path + ".operand", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                if (!node.callee) return false;
                buf.set_str(obj_ofs, kL3Kind, "call_indirect");
                const size_t c_ofs = buf.set_obj(obj_ofs, kL3Callee);
                if (!encode_expr_l3(buf, c_ofs, *node.callee, path + ".callee", depth + 1, diags)) return false;
                const size_t a_ofs = buf.set_arr(obj_ofs, kL3Args);
                for (size_t i = 0; i < node.args.size(); ++i) {
                    const size_t item_ofs = buf.arr_append_obj(a_ofs);
                    if (!encode_expr_l3(buf, item_ofs, node.args[i], path + ".args[" + std::to_string(i) + "]", depth + 1, diags)) {
                        return false;
                    }
                }
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::CondVarNew>) {
                buf.set_str(obj_ofs, kL3Kind, "condvar_new");
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                if (!node.condvar || !node.mutex || !node.timeout_ns) return false;
                buf.set_str(obj_ofs, kL3Kind, "condvar_wait_timeout");
                const size_t cv_ofs = buf.set_obj(obj_ofs, kL3CondVar);
                if (!encode_expr_l3(buf, cv_ofs, *node.condvar, path + ".condvar", depth + 1, diags)) return false;
                const size_t m_ofs = buf.set_obj(obj_ofs, kL3Mutex);
                if (!encode_expr_l3(buf, m_ofs, *node.mutex, path + ".mutex", depth + 1, diags)) return false;
                const size_t t_ofs = buf.set_obj(obj_ofs, kL3TimeoutNs);
                return encode_expr_l3(buf, t_ofs, *node.timeout_ns, path + ".timeout_ns", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                if (!node.init) return false;
                buf.set_str(obj_ofs, kL3Kind, "rwlock_new");
                if (!encode_type_l3(buf, obj_ofs, kL3ElemType, node.elem_type, path + ".elem_type", 0, diags)) return false;
                const size_t i_ofs = buf.set_obj(obj_ofs, kL3Init);
                return encode_expr_l3(buf, i_ofs, *node.init, path + ".init", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                if (!node.value) return false;
                buf.set_str(obj_ofs, kL3Kind, "arc_new");
                if (!encode_type_l3(buf, obj_ofs, kL3ElemType, node.elem_type, path + ".elem_type", 0, diags)) return false;
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, v_ofs, *node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::ArcClone>) {
                if (!node.arc) return false;
                buf.set_str(obj_ofs, kL3Kind, "arc_clone");
                const size_t a_ofs = buf.set_obj(obj_ofs, kL3Arc);
                return encode_expr_l3(buf, a_ofs, *node.arc, path + ".arc", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                if (!node.arc) return false;
                buf.set_str(obj_ofs, kL3Kind, "arc_deref");
                const size_t a_ofs = buf.set_obj(obj_ofs, kL3Arc);
                return encode_expr_l3(buf, a_ofs, *node.arc, path + ".arc", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::ArcStrongCount>) {
                if (!node.arc) return false;
                buf.set_str(obj_ofs, kL3Kind, "arc_strong_count");
                const size_t a_ofs = buf.set_obj(obj_ofs, kL3Arc);
                return encode_expr_l3(buf, a_ofs, *node.arc, path + ".arc", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::ClockMonotonicNs>) {
                buf.set_str(obj_ofs, kL3Kind, "clock_monotonic_ns");
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::ClockRealtimeNs>) {
                buf.set_str(obj_ofs, kL3Kind, "clock_realtime_ns");
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                buf.set_str(obj_ofs, kL3Kind, "vec_new");
                return encode_type_l3(buf, obj_ofs, kL3ElemType, node.elem_type, path + ".elem_type", 0, diags);
            } else if constexpr (std::is_same_v<T, Expr::VecLen> || std::is_same_v<T, Expr::VecCap> ||
                                 std::is_same_v<T, Expr::VecPop> || std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice>) {
                if (!node.vec) return false;
                const char* kstr = std::is_same_v<T, Expr::VecLen> ? "vec_len"
                                 : std::is_same_v<T, Expr::VecCap> ? "vec_cap"
                                 : std::is_same_v<T, Expr::VecPop> ? "vec_pop"
                                 : std::is_same_v<T, Expr::VecAsSlice> ? "vec_as_slice"
                                                                       : "vec_as_mut_slice";
                buf.set_str(obj_ofs, kL3Kind, kstr);
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Vec);
                return encode_expr_l3(buf, v_ofs, *node.vec, path + ".vec", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                if (!node.vec || !node.value) return false;
                buf.set_str(obj_ofs, kL3Kind, "vec_push");
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Vec);
                if (!encode_expr_l3(buf, v_ofs, *node.vec, path + ".vec", depth + 1, diags)) return false;
                const size_t x_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, x_ofs, *node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::VecGet> || std::is_same_v<T, Expr::VecBorrow> ||
                                 std::is_same_v<T, Expr::VecBorrowMut> || std::is_same_v<T, Expr::VecRemove>) {
                if (!node.vec || !node.index) return false;
                const char* kstr = std::is_same_v<T, Expr::VecGet> ? "vec_get"
                                 : std::is_same_v<T, Expr::VecBorrow> ? "vec_borrow"
                                 : std::is_same_v<T, Expr::VecBorrowMut> ? "vec_borrow_mut"
                                                                         : "vec_remove";
                buf.set_str(obj_ofs, kL3Kind, kstr);
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Vec);
                if (!encode_expr_l3(buf, v_ofs, *node.vec, path + ".vec", depth + 1, diags)) return false;
                const size_t i_ofs = buf.set_obj(obj_ofs, kL3Index);
                return encode_expr_l3(buf, i_ofs, *node.index, path + ".index", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                if (!node.value || !node.drop_fn) return false;
                buf.set_str(obj_ofs, kL3Kind, "arc_new_with_drop");
                if (!encode_type_l3(buf, obj_ofs, kL3ElemType, node.elem_type, path + ".elem_type", 0, diags)) return false;
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Value);
                if (!encode_expr_l3(buf, v_ofs, *node.value, path + ".value", depth + 1, diags)) return false;
                const size_t d_ofs = buf.set_obj(obj_ofs, kL3DropFn);
                return encode_expr_l3(buf, d_ofs, *node.drop_fn, path + ".drop_fn", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                if (!node.arc) return false;
                buf.set_str(obj_ofs, kL3Kind, "arc_into_raw");
                buf.set_str(obj_ofs, kL3Tag, node.tag);
                const size_t a_ofs = buf.set_obj(obj_ofs, kL3Arc);
                return encode_expr_l3(buf, a_ofs, *node.arc, path + ".arc", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> || std::is_same_v<T, Expr::ArcBorrowRaw> ||
                                 std::is_same_v<T, Expr::ArcCloneRaw>) {
                if (!node.raw) return false;
                const char* kstr = std::is_same_v<T, Expr::ArcFromRaw> ? "arc_from_raw"
                                 : std::is_same_v<T, Expr::ArcBorrowRaw> ? "arc_borrow_raw"
                                                                         : "arc_clone_raw";
                buf.set_str(obj_ofs, kL3Kind, kstr);
                if (!encode_type_l3(buf, obj_ofs, kL3ElemType, node.elem_type, path + ".elem_type", 0, diags)) return false;
                const size_t r_ofs = buf.set_obj(obj_ofs, kL3Raw);
                return encode_expr_l3(buf, r_ofs, *node.raw, path + ".raw", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                if (!node.target || !node.delta) return false;
                buf.set_str(obj_ofs, kL3Kind, "atomic_fetch_sub");
                buf.set_str(obj_ofs, kL3Order, memory_order_to_string(node.order));
                const size_t t_ofs = buf.set_obj(obj_ofs, kL3Target);
                if (!encode_expr_l3(buf, t_ofs, *node.target, path + ".target", depth + 1, diags)) return false;
                const size_t d_ofs = buf.set_obj(obj_ofs, kL3Delta);
                return encode_expr_l3(buf, d_ofs, *node.delta, path + ".delta", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                if (!node.target || !node.value) return false;
                buf.set_str(obj_ofs, kL3Kind, "atomic_swap");
                buf.set_str(obj_ofs, kL3Order, memory_order_to_string(node.order));
                const size_t t_ofs = buf.set_obj(obj_ofs, kL3Target);
                if (!encode_expr_l3(buf, t_ofs, *node.target, path + ".target", depth + 1, diags)) return false;
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, v_ofs, *node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::HandleNull>) {
                buf.set_str(obj_ofs, kL3Kind, "handle_null");
                buf.set_str(obj_ofs, kL3Tag, node.tag);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                if (!node.operand) return false;
                buf.set_str(obj_ofs, kL3Kind, "handle_is_null");
                const size_t o_ofs = buf.set_obj(obj_ofs, kL3Operand);
                return encode_expr_l3(buf, o_ofs, *node.operand, path + ".operand", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> || std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                if (!node.ptr || !node.len) return false;
                buf.set_str(obj_ofs, kL3Kind, std::is_same_v<T, Expr::RawPtrAsSlice> ? "raw_ptr_as_slice" : "raw_ptr_as_mut_slice");
                const size_t p_ofs = buf.set_obj(obj_ofs, kL3Ptr);
                if (!encode_expr_l3(buf, p_ofs, *node.ptr, path + ".ptr", depth + 1, diags)) return false;
                const size_t l_ofs = buf.set_obj(obj_ofs, kL3Len);
                return encode_expr_l3(buf, l_ofs, *node.len, path + ".len", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                if (!node.slice) return false;
                buf.set_str(obj_ofs, kL3Kind, "slice_as_raw_ptr");
                const size_t s_ofs = buf.set_obj(obj_ofs, kL3Slice);
                return encode_expr_l3(buf, s_ofs, *node.slice, path + ".slice", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::OsErrnoGet>) {
                buf.set_str(obj_ofs, kL3Kind, "os_errno_get");
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::CpuCount>) {
                buf.set_str(obj_ofs, kL3Kind, "cpu_count");
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                if (!node.align || !node.size) return false;
                buf.set_str(obj_ofs, kL3Kind, "aligned_alloc_bytes");
                const size_t a_ofs = buf.set_obj(obj_ofs, kL3Align);
                if (!encode_expr_l3(buf, a_ofs, *node.align, path + ".align", depth + 1, diags)) return false;
                const size_t s_ofs = buf.set_obj(obj_ofs, kL3Size);
                return encode_expr_l3(buf, s_ofs, *node.size, path + ".size", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                if (!node.operand) return false;
                buf.set_str(obj_ofs, kL3Kind, "strz_as_slice");
                const size_t o_ofs = buf.set_obj(obj_ofs, kL3Operand);
                return encode_expr_l3(buf, o_ofs, *node.operand, path + ".operand", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp>) {
                if (!node.a || !node.b) return false;
                buf.set_str(obj_ofs, kL3Kind, "slice_cmp");
                const size_t a_ofs = buf.set_obj(obj_ofs, kL3A);
                if (!encode_expr_l3(buf, a_ofs, *node.a, path + ".a", depth + 1, diags)) return false;
                const size_t b_ofs = buf.set_obj(obj_ofs, kL3B);
                return encode_expr_l3(buf, b_ofs, *node.b, path + ".b", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::SliceEq>) {
                if (!node.a || !node.b) return false;
                buf.set_str(obj_ofs, kL3Kind, "slice_eq");
                const size_t a_ofs = buf.set_obj(obj_ofs, kL3A);
                if (!encode_expr_l3(buf, a_ofs, *node.a, path + ".a", depth + 1, diags)) return false;
                const size_t b_ofs = buf.set_obj(obj_ofs, kL3B);
                return encode_expr_l3(buf, b_ofs, *node.b, path + ".b", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                if (!node.slice || !node.needle) return false;
                buf.set_str(obj_ofs, kL3Kind, "slice_find_byte");
                const size_t s_ofs = buf.set_obj(obj_ofs, kL3Slice);
                if (!encode_expr_l3(buf, s_ofs, *node.slice, path + ".slice", depth + 1, diags)) return false;
                const size_t n_ofs = buf.set_obj(obj_ofs, kL3Needle);
                return encode_expr_l3(buf, n_ofs, *node.needle, path + ".needle", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                if (!node.vec || !node.additional) return false;
                buf.set_str(obj_ofs, kL3Kind, "vec_reserve");
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Vec);
                if (!encode_expr_l3(buf, v_ofs, *node.vec, path + ".vec", depth + 1, diags)) return false;
                const size_t a_ofs = buf.set_obj(obj_ofs, kL3Additional);
                return encode_expr_l3(buf, a_ofs, *node.additional, path + ".additional", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                if (!node.vec || !node.src) return false;
                buf.set_str(obj_ofs, kL3Kind, "vec_extend_slice");
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Vec);
                if (!encode_expr_l3(buf, v_ofs, *node.vec, path + ".vec", depth + 1, diags)) return false;
                const size_t s_ofs = buf.set_obj(obj_ofs, kL3Src);
                return encode_expr_l3(buf, s_ofs, *node.src, path + ".src", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe>) {
                if (!node.slice || !node.offset) return false;
                buf.set_str(obj_ofs, kL3Kind, "slice_load_be");
                if (!encode_type_l3(buf, obj_ofs, kL3TargetType, node.target_type, path + ".target_type", 0, diags)) return false;
                const size_t s_ofs = buf.set_obj(obj_ofs, kL3Slice);
                if (!encode_expr_l3(buf, s_ofs, *node.slice, path + ".slice", depth + 1, diags)) return false;
                const size_t o_ofs = buf.set_obj(obj_ofs, kL3Offset);
                return encode_expr_l3(buf, o_ofs, *node.offset, path + ".offset", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadU16>) {
                if (!node.slice || !node.offset) return false;
                buf.set_str(obj_ofs, kL3Kind, "slice_load_u16");
                buf.set_bool(obj_ofs, kL3BigEndian, node.big_endian);
                const size_t s_ofs = buf.set_obj(obj_ofs, kL3Slice);
                if (!encode_expr_l3(buf, s_ofs, *node.slice, path + ".slice", depth + 1, diags)) return false;
                const size_t o_ofs = buf.set_obj(obj_ofs, kL3Offset);
                return encode_expr_l3(buf, o_ofs, *node.offset, path + ".offset", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::VarAddrMut>) {
                buf.set_str(obj_ofs, kL3Kind, "var_addr_mut");
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                return check_encode_size_l3(buf, node.var_name.size(), path, diags);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                if (!node.ptr || !node.byte_offset) return false;
                buf.set_str(obj_ofs, kL3Kind, "raw_ptr_offset");
                const size_t p_ofs = buf.set_obj(obj_ofs, kL3Ptr);
                if (!encode_expr_l3(buf, p_ofs, *node.ptr, path + ".ptr", depth + 1, diags)) return false;
                const size_t o_ofs = buf.set_obj(obj_ofs, kL3ByteOffset);
                return encode_expr_l3(buf, o_ofs, *node.byte_offset, path + ".byte_offset", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                if (!node.ptr) return false;
                buf.set_str(obj_ofs, kL3Kind, "raw_ptr_load_ptr");
                const size_t p_ofs = buf.set_obj(obj_ofs, kL3Ptr);
                return encode_expr_l3(buf, p_ofs, *node.ptr, path + ".ptr", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                if (!node.ptr) return false;
                buf.set_str(obj_ofs, kL3Kind, "raw_ptr_load_scalar");
                if (!encode_type_l3(buf, obj_ofs, kL3ValueType, node.value_type, path + ".value_type", 0, diags)) return false;
                const size_t p_ofs = buf.set_obj(obj_ofs, kL3Ptr);
                return encode_expr_l3(buf, p_ofs, *node.ptr, path + ".ptr", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                buf.set_str(obj_ofs, kL3Kind, "sizeof_type");
                return encode_type_l3(buf, obj_ofs, kL3TargetType, node.target_type, path + ".target_type", 0, diags);
            }
        },
        expr.node);
}

bool encode_stmt_l3(lite3cpp::Buffer& buf,
                    size_t obj_ofs,
                    const Stmt& stmt,
                    const std::string& path,
                    uint32_t depth,
                    std::vector<RepairDiagnostic>& diags) {
    if (!check_encode_size_l3(buf, 0, path, diags)) {
        return false;
    }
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

    return std::visit(
        [&](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Stmt::Let>) {
                buf.set_str(obj_ofs, kL3Kind, "let");
                buf.set_str(obj_ofs, kL3Name, node.name);
                if (!encode_type_l3(buf, obj_ofs, kL3Type, node.type, path + ".type", 0, diags)) {
                    return false;
                }
                if (node.init.has_value()) {
                    const size_t init_ofs = buf.set_obj(obj_ofs, kL3Init);
                    return encode_expr_l3(buf, init_ofs, *node.init, path + ".init", depth + 1, diags);
                }
                return true;
            } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                buf.set_str(obj_ofs, kL3Kind, "assign");
                buf.set_str(obj_ofs, kL3Name, node.name);
                const size_t val_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, val_ofs, node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::If>) {
                buf.set_str(obj_ofs, kL3Kind, "if");
                const size_t cond_ofs = buf.set_obj(obj_ofs, kL3Cond);
                if (!encode_expr_l3(buf, cond_ofs, node.cond, path + ".cond", depth + 1, diags)) {
                    return false;
                }
                const size_t then_ofs = buf.set_arr(obj_ofs, kL3ThenBody);
                for (size_t i = 0; i < node.then_body.size(); ++i) {
                    const size_t elem_ofs = buf.arr_append_obj(then_ofs);
                    if (!encode_stmt_l3(buf,
                                        elem_ofs,
                                        node.then_body[i],
                                        path + ".then_body[" + std::to_string(i) + "]",
                                        depth + 1,
                                        diags)) {
                        return false;
                    }
                }
                const size_t else_ofs = buf.set_arr(obj_ofs, kL3ElseBody);
                for (size_t i = 0; i < node.else_body.size(); ++i) {
                    const size_t elem_ofs = buf.arr_append_obj(else_ofs);
                    if (!encode_stmt_l3(buf,
                                        elem_ofs,
                                        node.else_body[i],
                                        path + ".else_body[" + std::to_string(i) + "]",
                                        depth + 1,
                                        diags)) {
                        return false;
                    }
                }
                return true;
            } else if constexpr (std::is_same_v<T, Stmt::While>) {
                buf.set_str(obj_ofs, kL3Kind, "while");
                const size_t cond_ofs = buf.set_obj(obj_ofs, kL3Cond);
                if (!encode_expr_l3(buf, cond_ofs, node.cond, path + ".cond", depth + 1, diags)) {
                    return false;
                }
                const size_t inv_ofs = buf.set_arr(obj_ofs, kL3Invariants);
                for (size_t i = 0; i < node.invariants.size(); ++i) {
                    const size_t elem_ofs = buf.arr_append_obj(inv_ofs);
                    if (!encode_expr_l3(buf,
                                        elem_ofs,
                                        node.invariants[i],
                                        path + ".invariants[" + std::to_string(i) + "]",
                                        depth + 1,
                                        diags)) {
                        return false;
                    }
                }
                if (node.decreases.has_value()) {
                    const size_t dec_ofs = buf.set_obj(obj_ofs, kL3Decreases);
                    if (!encode_expr_l3(buf, dec_ofs, *node.decreases, path + ".decreases", depth + 1, diags)) {
                        return false;
                    }
                }
                const size_t body_ofs = buf.set_arr(obj_ofs, kL3Body);
                for (size_t i = 0; i < node.body.size(); ++i) {
                    const size_t elem_ofs = buf.arr_append_obj(body_ofs);
                    if (!encode_stmt_l3(buf,
                                        elem_ofs,
                                        node.body[i],
                                        path + ".body[" + std::to_string(i) + "]",
                                        depth + 1,
                                        diags)) {
                        return false;
                    }
                }
                return true;
            } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                buf.set_str(obj_ofs, kL3Kind, "return");
                if (node.value.has_value()) {
                    const size_t val_ofs = buf.set_obj(obj_ofs, kL3Value);
                    return encode_expr_l3(buf, val_ofs, *node.value, path + ".value", depth + 1, diags);
                }
                return true;
            } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                buf.set_str(obj_ofs, kL3Kind, "expr");
                const size_t expr_ofs = buf.set_obj(obj_ofs, kL3Expr);
                return encode_expr_l3(buf, expr_ofs, node.expr, path + ".expr", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                if (!check_encode_size_l3(buf, node.var_name.size(), path + ".var_name", diags) ||
                    !check_encode_size_l3(buf, node.field_name.size(), path + ".field_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "field_set");
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                buf.set_str(obj_ofs, kL3FieldName, node.field_name);
                const size_t val_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, val_ofs, node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                if (!check_encode_size_l3(buf, node.var_name.size(), path + ".var_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "deref_assign");
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                const size_t val_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, val_ofs, node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                buf.set_str(obj_ofs, kL3Kind, "match");
                const size_t sc_ofs = buf.set_obj(obj_ofs, kL3Scrutinee);
                if (!encode_expr_l3(buf, sc_ofs, node.scrutinee, path + ".scrutinee", depth + 1, diags)) {
                    return false;
                }
                const size_t arms_ofs = buf.set_arr(obj_ofs, kL3Arms);
                for (size_t i = 0; i < node.arms.size(); ++i) {
                    const std::string apath = path + ".arms[" + std::to_string(i) + "]";
                    if (!check_encode_size_l3(buf, node.arms[i].variant_name.size(), apath + ".variant_name", diags)) {
                        return false;
                    }
                    if (node.arms[i].bind_name.has_value() &&
                        !check_encode_size_l3(buf, node.arms[i].bind_name->size(), apath + ".bind_name", diags)) {
                        return false;
                    }
                    const size_t a_ofs = buf.arr_append_obj(arms_ofs);
                    buf.set_str(a_ofs, kL3VariantName, node.arms[i].variant_name);
                    if (node.arms[i].bind_name.has_value()) {
                        buf.set_str(a_ofs, kL3BindName, *node.arms[i].bind_name);
                    }
                    const size_t b_ofs = buf.set_arr(a_ofs, kL3Body);
                    for (size_t k = 0; k < node.arms[i].body.size(); ++k) {
                        const size_t s_ofs = buf.arr_append_obj(b_ofs);
                        if (!encode_stmt_l3(buf, s_ofs, node.arms[i].body[k],
                                            apath + ".body[" + std::to_string(k) + "]",
                                            depth + 1, diags)) {
                            return false;
                        }
                    }
                }
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                if (!check_encode_size_l3(buf, node.var_name.size(), path + ".var_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "slice_set");
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                const size_t idx_ofs = buf.set_obj(obj_ofs, kL3Index);
                if (!encode_expr_l3(buf, idx_ofs, node.index, path + ".index", depth + 1, diags)) {
                    return false;
                }
                const size_t val_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, val_ofs, node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                if (!check_encode_size_l3(buf, node.var_name.size(), path + ".var_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "slice_store_le");
                if (!encode_type_l3(buf, obj_ofs, kL3ValueType, node.value_type,
                                    path + ".value_type", 0, diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                const size_t ofs_ofs = buf.set_obj(obj_ofs, kL3Offset);
                if (!encode_expr_l3(buf, ofs_ofs, node.offset, path + ".offset", depth + 1, diags)) {
                    return false;
                }
                const size_t val_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, val_ofs, node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                buf.set_str(obj_ofs, kL3Kind, "slice_copy");
                const size_t dst_o = buf.set_obj(obj_ofs, kL3Dst);
                if (!encode_expr_l3(buf, dst_o, node.dst, path + ".dst", depth + 1, diags)) {
                    return false;
                }
                const size_t dofs_o = buf.set_obj(obj_ofs, kL3DstOfs);
                if (!encode_expr_l3(buf, dofs_o, node.dst_ofs, path + ".dst_ofs", depth + 1, diags)) {
                    return false;
                }
                const size_t src_o = buf.set_obj(obj_ofs, kL3Src);
                if (!encode_expr_l3(buf, src_o, node.src, path + ".src", depth + 1, diags)) {
                    return false;
                }
                const size_t sofs_o = buf.set_obj(obj_ofs, kL3SrcOfs);
                if (!encode_expr_l3(buf, sofs_o, node.src_ofs, path + ".src_ofs", depth + 1, diags)) {
                    return false;
                }
                const size_t len_o = buf.set_obj(obj_ofs, kL3Len);
                return encode_expr_l3(buf, len_o, node.len, path + ".len", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                buf.set_str(obj_ofs, kL3Kind, "atomic_store");
                buf.set_str(obj_ofs, kL3Order, memory_order_to_string(node.order));
                const size_t tgt_ofs = buf.set_obj(obj_ofs, kL3Target);
                if (!encode_expr_l3(buf, tgt_ofs, node.target, path + ".target", depth + 1, diags)) {
                    return false;
                }
                const size_t val_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, val_ofs, node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                if (!check_encode_size_l3(buf, node.guard_name.size(), path + ".guard_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "with_lock");
                const size_t mtx_ofs = buf.set_obj(obj_ofs, kL3MutexExpr);
                if (!encode_expr_l3(buf, mtx_ofs, node.mutex_expr, path + ".mutex_expr", depth + 1, diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3GuardName, node.guard_name);
                const size_t body_ofs = buf.set_arr(obj_ofs, kL3Body);
                for (size_t i = 0; i < node.body.size(); ++i) {
                    const size_t s_ofs = buf.arr_append_obj(body_ofs);
                    if (!encode_stmt_l3(buf, s_ofs, node.body[i],
                                        path + ".body[" + std::to_string(i) + "]",
                                        depth + 1, diags)) {
                        return false;
                    }
                }
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Stmt::ArenaReset>) {
                if (!check_encode_size_l3(buf, node.var_name.size(), path + ".var_name", diags)) {
                    return false;
                }
                buf.set_str(obj_ofs, kL3Kind, "arena_reset");
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                buf.set_str(obj_ofs, kL3Kind, "condvar_wait");
                const size_t cv_ofs = buf.set_obj(obj_ofs, kL3CondVar);
                if (!encode_expr_l3(buf, cv_ofs, node.condvar, path + ".condvar", depth + 1, diags)) return false;
                const size_t m_ofs = buf.set_obj(obj_ofs, kL3Mutex);
                return encode_expr_l3(buf, m_ofs, node.mutex, path + ".mutex", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                buf.set_str(obj_ofs, kL3Kind, node.all ? "condvar_notify_all" : "condvar_notify_one");
                const size_t cv_ofs = buf.set_obj(obj_ofs, kL3CondVar);
                return encode_expr_l3(buf, cv_ofs, node.condvar, path + ".condvar", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::WithReadLock>) {
                buf.set_str(obj_ofs, kL3Kind, "with_read_lock");
                const size_t rw_ofs = buf.set_obj(obj_ofs, kL3RwLockExpr);
                if (!encode_expr_l3(buf, rw_ofs, node.rwlock_expr, path + ".rwlock_expr", depth + 1, diags)) return false;
                buf.set_str(obj_ofs, kL3GuardName, node.guard_name);
                const size_t body_ofs = buf.set_arr(obj_ofs, kL3Body);
                for (size_t i = 0; i < node.body.size(); ++i) {
                    const size_t s_ofs = buf.arr_append_obj(body_ofs);
                    if (!encode_stmt_l3(buf, s_ofs, node.body[i], path + ".body[" + std::to_string(i) + "]", depth + 1, diags)) {
                        return false;
                    }
                }
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Stmt::WithWriteLock>) {
                buf.set_str(obj_ofs, kL3Kind, "with_write_lock");
                const size_t rw_ofs = buf.set_obj(obj_ofs, kL3RwLockExpr);
                if (!encode_expr_l3(buf, rw_ofs, node.rwlock_expr, path + ".rwlock_expr", depth + 1, diags)) return false;
                buf.set_str(obj_ofs, kL3GuardName, node.guard_name);
                const size_t body_ofs = buf.set_arr(obj_ofs, kL3Body);
                for (size_t i = 0; i < node.body.size(); ++i) {
                    const size_t s_ofs = buf.arr_append_obj(body_ofs);
                    if (!encode_stmt_l3(buf, s_ofs, node.body[i], path + ".body[" + std::to_string(i) + "]", depth + 1, diags)) {
                        return false;
                    }
                }
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                buf.set_str(obj_ofs, kL3Kind, "vec_set");
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Vec);
                if (!encode_expr_l3(buf, v_ofs, node.vec, path + ".vec", depth + 1, diags)) return false;
                const size_t i_ofs = buf.set_obj(obj_ofs, kL3Index);
                if (!encode_expr_l3(buf, i_ofs, node.index, path + ".index", depth + 1, diags)) return false;
                const size_t x_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, x_ofs, node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                buf.set_str(obj_ofs, kL3Kind, "vec_clear");
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Vec);
                return encode_expr_l3(buf, v_ofs, node.vec, path + ".vec", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                buf.set_str(obj_ofs, kL3Kind, "os_errno_set");
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, v_ofs, node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::ThreadYield>) {
                buf.set_str(obj_ofs, kL3Kind, "thread_yield");
                return check_encode_size_l3(buf, 0, path, diags);
            } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                buf.set_str(obj_ofs, kL3Kind, "aligned_free_bytes");
                const size_t p_ofs = buf.set_obj(obj_ofs, kL3Ptr);
                return encode_expr_l3(buf, p_ofs, node.ptr, path + ".ptr", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                buf.set_str(obj_ofs, kL3Kind, "slice_fill");
                const size_t d_ofs = buf.set_obj(obj_ofs, kL3Dst);
                if (!encode_expr_l3(buf, d_ofs, node.dst, path + ".dst", depth + 1, diags)) return false;
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, v_ofs, node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                buf.set_str(obj_ofs, kL3Kind, "vec_truncate");
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Vec);
                if (!encode_expr_l3(buf, v_ofs, node.vec, path + ".vec", depth + 1, diags)) return false;
                const size_t n_ofs = buf.set_obj(obj_ofs, kL3NewLen);
                return encode_expr_l3(buf, n_ofs, node.new_len, path + ".new_len", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe>) {
                buf.set_str(obj_ofs, kL3Kind, "slice_store_be");
                if (!encode_type_l3(buf, obj_ofs, kL3ValueType, node.value_type, path + ".value_type", 0, diags)) return false;
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                const size_t o_ofs = buf.set_obj(obj_ofs, kL3Offset);
                if (!encode_expr_l3(buf, o_ofs, node.offset, path + ".offset", depth + 1, diags)) return false;
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, v_ofs, node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreU16>) {
                buf.set_str(obj_ofs, kL3Kind, "slice_store_u16");
                buf.set_bool(obj_ofs, kL3BigEndian, node.big_endian);
                buf.set_str(obj_ofs, kL3VarName, node.var_name);
                const size_t o_ofs = buf.set_obj(obj_ofs, kL3Offset);
                if (!encode_expr_l3(buf, o_ofs, node.offset, path + ".offset", depth + 1, diags)) return false;
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, v_ofs, node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                buf.set_str(obj_ofs, kL3Kind, "thread_sleep_ns");
                const size_t n_ofs = buf.set_obj(obj_ofs, kL3Ns);
                return encode_expr_l3(buf, n_ofs, node.ns, path + ".ns", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr>) {
                buf.set_str(obj_ofs, kL3Kind, "raw_ptr_store_ptr");
                const size_t p_ofs = buf.set_obj(obj_ofs, kL3Ptr);
                if (!encode_expr_l3(buf, p_ofs, node.ptr, path + ".ptr", depth + 1, diags)) return false;
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, v_ofs, node.value, path + ".value", depth + 1, diags);
            } else if constexpr (std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                buf.set_str(obj_ofs, kL3Kind, "raw_ptr_store_scalar");
                if (!encode_type_l3(buf, obj_ofs, kL3ValueType, node.value_type, path + ".value_type", 0, diags)) return false;
                const size_t p_ofs = buf.set_obj(obj_ofs, kL3Ptr);
                if (!encode_expr_l3(buf, p_ofs, node.ptr, path + ".ptr", depth + 1, diags)) return false;
                const size_t v_ofs = buf.set_obj(obj_ofs, kL3Value);
                return encode_expr_l3(buf, v_ofs, node.value, path + ".value", depth + 1, diags);
            }
        },
        stmt.node);
}

bool encode_global_l3(lite3cpp::Buffer& buf,
                      size_t obj_ofs,
                      const GlobalDecl& g,
                      const std::string& path,
                      std::vector<RepairDiagnostic>& diags,
                      bool emit_vis = false) {
    if (!check_encode_size_l3(buf, g.id.size() + g.name.size(), path, diags)) {
        return false;
    }
    buf.set_str(obj_ofs, kL3Id, g.id);
    buf.set_str(obj_ofs, kL3Name, g.name);
    if (emit_vis || g.visibility != Visibility::Private) {
        buf.set_str(obj_ofs, kL3Visibility, visibility_to_string(g.visibility));
    }
    if (!encode_type_l3(buf, obj_ofs, kL3Type, g.type, path + ".type", 0, diags)) {
        return false;
    }
    const size_t init_ofs = buf.set_obj(obj_ofs, kL3Init);
    return encode_expr_l3(buf, init_ofs, g.init, path + ".init", 1, diags);
}

bool encode_params_l3(lite3cpp::Buffer& buf,
                      size_t obj_ofs,
                      const std::vector<ParamDecl>& params,
                      const std::string& path,
                      std::vector<RepairDiagnostic>& diags) {
    const size_t arr_ofs = buf.set_arr(obj_ofs, kL3Params);
    for (size_t i = 0; i < params.size(); ++i) {
        const size_t p_ofs = buf.arr_append_obj(arr_ofs);
        buf.set_str(p_ofs, kL3Name, params[i].name);
        if (!encode_type_l3(buf, p_ofs, kL3Type, params[i].type,
                            path + ".params[" + std::to_string(i) + "].type", 0, diags)) {
            return false;
        }
        if (params[i].secret) {
            buf.set_bool(p_ofs, kL3Secret, true);
        }
    }
    return true;
}

void encode_effects_l3(lite3cpp::Buffer& buf, size_t obj_ofs, uint32_t effects) {
    const size_t arr_ofs = buf.set_arr(obj_ofs, kL3Effects);
    for (const auto& name : effects_to_names(effects)) {
        buf.arr_append_str(arr_ofs, name);
    }
}

bool encode_extern_l3(lite3cpp::Buffer& buf,
                      size_t obj_ofs,
                      const ExternFuncDecl& ext,
                      const std::string& path,
                      std::vector<RepairDiagnostic>& diags) {
    if (!check_encode_size_l3(buf, ext.id.size() + ext.c_name.size(), path, diags)) {
        return false;
    }
    buf.set_str(obj_ofs, kL3Id, ext.id);
    buf.set_str(obj_ofs, kL3CName, ext.c_name);
    if (!encode_params_l3(buf, obj_ofs, ext.params, path, diags)) {
        return false;
    }
    if (!encode_type_l3(buf, obj_ofs, kL3RetType, ext.ret_type, path + ".ret_type", 0, diags)) {
        return false;
    }
    encode_effects_l3(buf, obj_ofs, ext.effects);
    if (ext.taint_role != TaintRole::None) {
        buf.set_str(obj_ofs, kL3TaintRole, taint_role_to_string(ext.taint_role));
    }
    if (ext.typestate_op != TypestateOp::None) {
        buf.set_str(obj_ofs, kL3TypestateOp, typestate_op_to_string(ext.typestate_op));
    }
    if (!ext.requires_exprs.empty()) {
        const size_t req_ofs = buf.set_arr(obj_ofs, kL3Requires);
        for (size_t i = 0; i < ext.requires_exprs.size(); ++i) {
            const size_t e_ofs = buf.arr_append_obj(req_ofs);
            if (!encode_expr_l3(buf,
                                e_ofs,
                                ext.requires_exprs[i],
                                path + ".requires[" + std::to_string(i) + "]",
                                1,
                                diags)) {
                return false;
            }
        }
    }
    if (!ext.ensures_exprs.empty()) {
        const size_t ens_ofs = buf.set_arr(obj_ofs, kL3Ensures);
        for (size_t i = 0; i < ext.ensures_exprs.size(); ++i) {
            const size_t e_ofs = buf.arr_append_obj(ens_ofs);
            if (!encode_expr_l3(buf,
                                e_ofs,
                                ext.ensures_exprs[i],
                                path + ".ensures[" + std::to_string(i) + "]",
                                1,
                                diags)) {
                return false;
            }
        }
    }
    return check_encode_size_l3(buf, 0, path, diags);
}

bool encode_test_l3(lite3cpp::Buffer& buf,
                    size_t obj_ofs,
                    const TestDecl& test,
                    const std::string& path,
                    std::vector<RepairDiagnostic>& diags) {
    if (!check_encode_size_l3(buf, test.id.size() + test.target_fn_id.size(), path, diags)) {
        return false;
    }
    buf.set_str(obj_ofs, kL3Id, test.id);
    buf.set_str(obj_ofs, kL3TargetFnId, test.target_fn_id);
    const size_t args_ofs = buf.set_arr(obj_ofs, kL3Args);
    for (size_t i = 0; i < test.args.size(); ++i) {
        const size_t e_ofs = buf.arr_append_obj(args_ofs);
        if (!encode_expr_l3(buf,
                            e_ofs,
                            test.args[i],
                            path + ".args[" + std::to_string(i) + "]",
                            1,
                            diags)) {
            return false;
        }
    }
    if (test.expected_ret.has_value()) {
        const size_t exp_ofs = buf.set_obj(obj_ofs, kL3ExpectedRet);
        if (!encode_expr_l3(buf, exp_ofs, *test.expected_ret, path + ".expected_ret", 1, diags)) {
            return false;
        }
    }
    buf.set_bool(obj_ofs, kL3Synthesized, test.synthesized);
    return check_encode_size_l3(buf, 0, path, diags);
}

bool encode_func_l3(lite3cpp::Buffer& buf,
                    size_t obj_ofs,
                    const FuncDecl& fn,
                    const std::string& path,
                    std::vector<RepairDiagnostic>& diags,
                    bool emit_vis = false) {
    buf.set_str(obj_ofs, kL3Id, fn.id);
    buf.set_str(obj_ofs, kL3Name, fn.name);
    buf.set_bool(obj_ofs, kL3ExportC, fn.export_c);
    if (fn.constant_time) {
        buf.set_bool(obj_ofs, kL3ConstantTime, true);
    }
    if (emit_vis || fn.visibility != Visibility::Private ||
        (fn.export_c && fn.visibility_explicit)) {
        buf.set_str(obj_ofs, kL3Visibility, visibility_to_string(fn.visibility));
    }
    if (!encode_type_params_l3(buf, obj_ofs, fn.type_params, path, diags)) {
        return false;
    }
    if (!encode_params_l3(buf, obj_ofs, fn.params, path, diags)) {
        return false;
    }
    if (!encode_type_l3(buf, obj_ofs, kL3RetType, fn.ret_type, path + ".ret_type", 0, diags)) {
        return false;
    }
    encode_effects_l3(buf, obj_ofs, fn.effects);
    if (fn.taint_role != TaintRole::None) {
        buf.set_str(obj_ofs, kL3TaintRole, taint_role_to_string(fn.taint_role));
    }
    if (fn.typestate_op != TypestateOp::None) {
        buf.set_str(obj_ofs, kL3TypestateOp, typestate_op_to_string(fn.typestate_op));
    }
    if (fn.origin.has_value()) {
        const size_t orig_ofs = buf.set_obj(obj_ofs, kL3Origin);
        buf.set_str(orig_ofs, kL3Repo, fn.origin->repo);
        buf.set_str(orig_ofs, kL3Usr, fn.origin->usr);
        buf.set_str(orig_ofs, kL3LegacySymbol, fn.origin->legacy_symbol);
    }
    const size_t req_ofs = buf.set_arr(obj_ofs, kL3Requires);
    for (size_t i = 0; i < fn.requires_exprs.size(); ++i) {
        const size_t e_ofs = buf.arr_append_obj(req_ofs);
        if (!encode_expr_l3(buf,
                            e_ofs,
                            fn.requires_exprs[i],
                            path + ".requires[" + std::to_string(i) + "]",
                            1,
                            diags)) {
            return false;
        }
    }
    const size_t ens_ofs = buf.set_arr(obj_ofs, kL3Ensures);
    for (size_t i = 0; i < fn.ensures_exprs.size(); ++i) {
        const size_t e_ofs = buf.arr_append_obj(ens_ofs);
        if (!encode_expr_l3(buf,
                            e_ofs,
                            fn.ensures_exprs[i],
                            path + ".ensures[" + std::to_string(i) + "]",
                            1,
                            diags)) {
            return false;
        }
    }
    if (fn.decreases_expr.has_value()) {
        const size_t dec_ofs = buf.set_obj(obj_ofs, kL3Decreases);
        if (!encode_expr_l3(buf, dec_ofs, *fn.decreases_expr, path + ".decreases", 1, diags)) {
            return false;
        }
    }
    const size_t body_ofs = buf.set_arr(obj_ofs, kL3Body);
    for (size_t i = 0; i < fn.body.size(); ++i) {
        const size_t s_ofs = buf.arr_append_obj(body_ofs);
        if (!encode_stmt_l3(buf,
                            s_ofs,
                            fn.body[i],
                            path + ".body[" + std::to_string(i) + "]",
                            1,
                            diags)) {
            return false;
        }
    }
    return true;
}

struct Lite3DecodeCtx {
    const lite3cpp::BufferView& view;
    size_t remaining_nodes = 0;
    size_t max_obj_array_elems = 0;
    static constexpr size_t kMaxDiagnostics = 32;
    std::vector<RepairDiagnostic>& diags;

    bool consume_node(const std::string& path) {
        if (remaining_nodes == 0) {
            if (!diag_limit_reached()) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError,
                    "MalformedLite3",
                    path,
                    "Lite3 decoded node count exceeds buffer node capacity (possible DAG/cycle)"));
            }
            return false;
        }
        --remaining_nodes;
        return true;
    }

    bool diag_limit_reached() const noexcept {
        return diags.size() >= kMaxDiagnostics;
    }
};

bool reject_unknown_keys_l3(const lite3cpp::BufferView& view,
                            size_t obj_ofs,
                            std::span<const std::string_view> allowed,
                            const std::string& path,
                            std::vector<RepairDiagnostic>& diags) {
    bool ok = true;
    size_t count = 0;
    constexpr size_t kMaxObjKeys = 256;
    for (auto it = view.begin(obj_ofs), end = view.end(obj_ofs); it != end; ++it) {
        if (++count > kMaxObjKeys) {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError,
                "MalformedLite3",
                path,
                "Corrupted Lite3 object exceeded maximum key iteration bound"));
            return false;
        }
        const std::string_view k = it.key();
        const bool found = std::any_of(
            allowed.begin(), allowed.end(), [&](std::string_view a) { return a == k; });
        if (!found) {
            diags.push_back(make_diag(
                ErrorCode::UnknownAttr,
                "UnknownField",
                path + "." + std::string(k),
                "Unknown field '" + std::string(k) + "'",
                "known object field",
                std::string(k),
                allowed));
            ok = false;
        }
    }
    return ok;
}

bool decode_required_string_l3(const lite3cpp::BufferView& view,
                               size_t obj_ofs,
                               const lite3cpp::HashedKey& key,
                               const std::string& path,
                               std::string& out,
                               std::vector<RepairDiagnostic>& diags) {
    const std::string field_path = path + "." + std::string(key.key);
    const lite3cpp::Type t = view.get_type_noexcept(obj_ofs, key);
    if (t == lite3cpp::Type::Invalid) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr,
            "MissingField",
            field_path,
            "Missing required string field '" + std::string(key.key) + "'",
            "string"));
        return false;
    }
    if (t != lite3cpp::Type::String) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            field_path,
            "Field '" + std::string(key.key) + "' must be a string",
            "string",
            std::string(l3_type_name(t))));
        return false;
    }
    const auto sv = view.try_get_str(obj_ofs, key);
    if (!sv.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "MalformedLite3",
            field_path,
            "Corrupted string field '" + std::string(key.key) + "'"));
        return false;
    }
    out.assign(sv->data(), sv->size());
    return true;
}

bool decode_type_field_l3(Lite3DecodeCtx& ctx,
                          size_t obj_ofs,
                          const lite3cpp::HashedKey& key,
                          const std::string& path,
                          TelosType& out,
                          uint32_t type_depth = 0);

bool decode_compound_type_l3(Lite3DecodeCtx& ctx,
                             size_t t_ofs,
                             const std::string& field_path,
                             TelosType& out,
                             uint32_t type_depth) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    std::string kind;
    if (!decode_required_string_l3(view, t_ofs, kL3Kind, field_path, kind, diags)) {
        return false;
    }
    if (kind == "struct" || kind == "enum" || kind == "handle" || kind == "linear_handle" ||
        kind == "type_param") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "name"}};
        bool ok = reject_unknown_keys_l3(view, t_ofs, kKeys, field_path, diags);
        std::string name;
        ok = decode_required_string_l3(view, t_ofs, kL3Name, field_path, name, diags) && ok;
        if (ok && (kind == "struct" || kind == "enum")) {
            ok = check_qualified_name_format(name, field_path + ".name", diags) && ok;
        }
        if (!ok) return false;
        if (kind == "struct") {
            out = TelosType::make_struct(std::move(name));
        } else if (kind == "enum") {
            out = TelosType::make_enum(std::move(name));
        } else if (kind == "handle") {
            out = TelosType::make_handle(std::move(name));
        } else if (kind == "linear_handle") {
            out = TelosType::make_linear_handle(std::move(name));
        } else {
            out = TelosType::make_type_param(std::move(name));
        }
        return true;
    }
    if (kind == "stack_buf") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem", "len"}};
        bool ok = reject_unknown_keys_l3(view, t_ofs, kKeys, field_path, diags);
        TelosType elem;
        ok = decode_type_field_l3(ctx, t_ofs, kL3Elem, field_path, elem, type_depth + 1) && ok;
        const auto len_v = view.try_get_i64(t_ofs, kL3Len);
        if (!len_v.has_value() || *len_v < 0) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", field_path + ".len",
                "stack_buf requires non-negative integer 'len'", "u64"));
            ok = false;
        }
        if (!ok) return false;
        out = TelosType::make_stack_buf(std::move(elem), static_cast<uint64_t>(*len_v));
        return true;
    }
    if (kind == "type_app") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "name", "type_args"}};
        bool ok = reject_unknown_keys_l3(view, t_ofs, kKeys, field_path, diags);
        std::string name;
        ok = decode_required_string_l3(view, t_ofs, kL3Name, field_path, name, diags) && ok;
        if (ok) {
            ok = check_qualified_name_format(name, field_path + ".name", diags) && ok;
        }
        const auto ta_ofs = view.try_get_arr(t_ofs, kL3TypeArgs);
        std::vector<TelosType> targs;
        if (!ta_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", field_path + ".type_args",
                "type_app requires non-empty array 'type_args'", "array<TelosType>"));
            ok = false;
        } else {
            const uint32_t count = view.arr_size(*ta_ofs);
            if (count == 0) {
                diags.push_back(make_diag(
                    ErrorCode::ArityMismatch, "EmptyTypeArgs", field_path + ".type_args",
                    "type_app 'type_args' must contain at least one type argument", ">= 1", "0"));
                ok = false;
            } else if (count > ctx.max_obj_array_elems) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", field_path + ".type_args",
                    "Corrupted Lite3 'type_args' array length"));
                ok = false;
            } else {
                targs.reserve(std::min<size_t>(count, 16));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) return false;
                    const std::string apath = field_path + ".type_args[" + std::to_string(i) + "]";
                    if (type_depth + 1 > kMaxTypeDepth) {
                        diags.push_back(make_diag(
                            ErrorCode::DepthLimitExceeded, "DepthLimitExceeded", apath,
                            "Type nesting depth exceeds kMaxTypeDepth (" + std::to_string(kMaxTypeDepth) + ")",
                            "<= " + std::to_string(kMaxTypeDepth),
                            std::to_string(type_depth + 1)));
                        return false;
                    }
                    TelosType ta;
                    if (const auto sv = view.arr_try_get_str(*ta_ofs, i); sv.has_value()) {
                        const auto parsed = string_to_type(*sv);
                        if (!parsed.has_value() || !is_primitive_kind(parsed->kind)) {
                            diags.push_back(make_diag(
                                ErrorCode::EnumConstraintViolation, "UnknownType", apath,
                                "Unknown or non-primitive TelosType '" + std::string(*sv) + "'",
                                "valid TelosType", std::string(*sv), kTypeVocab));
                            ok = false;
                        } else {
                            targs.push_back(*parsed);
                        }
                    } else if (const auto elem_ofs = view.arr_try_get_obj(*ta_ofs, i); elem_ofs.has_value()) {
                        if (!ctx.consume_node(apath)) return false;
                        if (decode_compound_type_l3(ctx, *elem_ofs, apath, ta, type_depth + 1)) {
                            targs.push_back(std::move(ta));
                        } else {
                            ok = false;
                        }
                    } else {
                        diags.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", apath,
                            "TelosType must be a string or compound type object", "string | object"));
                        ok = false;
                    }
                }
            }
        }
        if (!ok) return false;
        out = TelosType::make_type_app(std::move(name), std::move(targs));
        return true;
    }
    if (kind == "slice" || kind == "own" || kind == "ref" || kind == "mut_ref" ||
        kind == "mut_slice" || kind == "box" || kind == "buf" || kind == "mutex" ||
        kind == "atomic" || kind == "thread_handle" || kind == "rwlock" || kind == "arc" ||
        kind == "vec") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "elem"}};
        bool ok = reject_unknown_keys_l3(view, t_ofs, kKeys, field_path, diags);
        TelosType elem;
        ok = decode_type_field_l3(ctx, t_ofs, kL3Elem, field_path, elem, type_depth + 1) && ok;
        if (!ok) return false;
        if (kind == "slice") {
            out = TelosType::make_slice(std::move(elem));
        } else if (kind == "own") {
            out = TelosType::make_own(std::move(elem));
        } else if (kind == "ref") {
            out = TelosType::make_ref(std::move(elem));
        } else if (kind == "mut_ref") {
            out = TelosType::make_mut_ref(std::move(elem));
        } else if (kind == "mut_slice") {
            out = TelosType::make_mut_slice(std::move(elem));
        } else if (kind == "box") {
            out = TelosType::make_box(std::move(elem));
        } else if (kind == "buf") {
            out = TelosType::make_buf(std::move(elem));
        } else if (kind == "mutex") {
            out = TelosType::make_mutex(std::move(elem));
        } else if (kind == "atomic") {
            out = TelosType::make_atomic(std::move(elem));
        } else if (kind == "rwlock") {
            out = TelosType::make_rwlock(std::move(elem));
        } else if (kind == "arc") {
            out = TelosType::make_arc(std::move(elem));
        } else if (kind == "vec") {
            out = TelosType::make_vec(std::move(elem));
        } else {
            out = TelosType::make_thread_handle(std::move(elem));
        }
        return true;
    }
    if (kind == "fn_ptr") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "params", "ret", "effects"}};
        bool ok = reject_unknown_keys_l3(view, t_ofs, kKeys, field_path, diags);
        std::vector<TelosType> fparams;
        if (const auto p_arr = view.try_get_arr(t_ofs, kL3Params); p_arr.has_value()) {
            const uint32_t plen = view.arr_size(*p_arr);
            for (uint32_t i = 0; i < plen; ++i) {
                if (const auto sv = view.arr_try_get_str(*p_arr, i); sv.has_value()) {
                    const auto parsed = string_to_type(*sv);
                    if (!parsed.has_value()) {
                        ok = false;
                    } else {
                        fparams.push_back(*parsed);
                    }
                } else if (const auto po = view.arr_try_get_obj(*p_arr, i); po.has_value()) {
                    TelosType pt;
                    if (decode_type_field_l3(ctx, *po, kL3Elem, field_path + ".params[" + std::to_string(i) + "]",
                                             pt, type_depth + 1)) {
                        fparams.push_back(std::move(pt));
                    } else {
                        ok = false;
                    }
                } else {
                    ok = false;
                }
            }
        }
        TelosType fret{TypeKind::Void};
        if (view.get_type_noexcept(t_ofs, kL3Ret) != lite3cpp::Type::Invalid) {
            ok = decode_type_field_l3(ctx, t_ofs, kL3Ret, field_path, fret, type_depth + 1) && ok;
        }
        uint32_t feffects = EffectBits::Pure;
        if (const auto e_arr = view.try_get_arr(t_ofs, kL3Effects); e_arr.has_value()) {
            const uint32_t elen = view.arr_size(*e_arr);
            for (uint32_t i = 0; i < elen; ++i) {
                const auto sv = view.arr_try_get_str(*e_arr, i);
                const auto bit = sv.has_value() ? name_to_effect_bit(*sv) : std::nullopt;
                if (!bit.has_value()) {
                    ok = false;
                } else {
                    feffects |= *bit;
                }
            }
        }
        if (!ok) return false;
        out = TelosType::make_fn_ptr(std::move(fparams), std::move(fret), feffects);
        return true;
    }
    if (kind == "result") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "ok", "err"}};
        bool ok = reject_unknown_keys_l3(view, t_ofs, kKeys, field_path, diags);
        TelosType ok_t;
        TelosType err_t;
        ok = decode_type_field_l3(ctx, t_ofs, kL3Ok, field_path, ok_t, type_depth + 1) && ok;
        ok = decode_type_field_l3(ctx, t_ofs, kL3Err, field_path, err_t, type_depth + 1) && ok;
        if (!ok) return false;
        out = TelosType::make_result(std::move(ok_t), std::move(err_t));
        return true;
    }
    diags.push_back(make_diag(
        ErrorCode::EnumConstraintViolation,
        "UnknownType",
        field_path + ".kind",
        "Unknown compound TelosType kind '" + kind + "'",
        "struct | enum | result | slice | own | ref | mut_ref | handle | mut_slice | box | buf | mutex | atomic | thread_handle | type_param | type_app",
        kind,
        kCompoundTypeVocab));
    return false;
}

bool decode_type_field_l3(Lite3DecodeCtx& ctx,
                          size_t obj_ofs,
                          const lite3cpp::HashedKey& key,
                          const std::string& path,
                          TelosType& out,
                          uint32_t type_depth) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    const std::string field_path = path + "." + std::string(key.key);
    if (type_depth > kMaxTypeDepth) {
        diags.push_back(make_diag(
            ErrorCode::DepthLimitExceeded,
            "DepthLimitExceeded",
            field_path,
            "Type nesting depth exceeds kMaxTypeDepth (" + std::to_string(kMaxTypeDepth) + ")",
            "<= " + std::to_string(kMaxTypeDepth),
            std::to_string(type_depth)));
        return false;
    }
    const lite3cpp::Type t = view.get_type_noexcept(obj_ofs, key);
    if (t == lite3cpp::Type::Invalid) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr,
            "MissingField",
            field_path,
            "Missing required type field '" + std::string(key.key) + "'",
            "TelosType"));
        return false;
    }
    if (t == lite3cpp::Type::String) {
        std::string s;
        if (!decode_required_string_l3(view, obj_ofs, key, path, s, diags)) {
            return false;
        }
        const auto parsed = string_to_type(s);
        if (!parsed.has_value() || !is_primitive_kind(parsed->kind)) {
            diags.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "UnknownType",
                field_path,
                "Unknown or non-primitive TelosType '" + s + "'",
                "valid TelosType",
                s,
                kTypeVocab));
            return false;
        }
        out = *parsed;
        return true;
    }
    if (t != lite3cpp::Type::Object) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            field_path,
            "TelosType must be a string or compound type object",
            "string | object",
            std::string(l3_type_name(t))));
        return false;
    }
    if (!ctx.consume_node(field_path)) {
        return false;
    }
    const auto t_ofs = view.try_get_obj(obj_ofs, key);
    if (!t_ofs.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError, "MalformedLite3", field_path,
            "Corrupted Lite3 compound TelosType object"));
        return false;
    }
    return decode_compound_type_l3(ctx, *t_ofs, field_path, out, type_depth);
}

bool decode_type_params_l3(Lite3DecodeCtx& ctx,
                           size_t obj_ofs,
                           const std::string& path,
                           std::vector<std::string>& out) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    const lite3cpp::Type tp_t = view.get_type_noexcept(obj_ofs, kL3TypeParams);
    if (tp_t == lite3cpp::Type::Invalid || tp_t == lite3cpp::Type::Null) {
        return true;
    }
    const std::string tp_path = path + ".type_params";
    const auto arr_ofs = view.try_get_arr(obj_ofs, kL3TypeParams);
    if (!arr_ofs.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", tp_path,
            "Field 'type_params' must be an array of strings", "array<string>",
            std::string(l3_type_name(tp_t))));
        return false;
    }
    const uint32_t count = view.arr_size(*arr_ofs);
    if (count > view.size() / 4) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError, "MalformedLite3", tp_path,
            "Corrupted Lite3 'type_params' array length"));
        return false;
    }
    bool ok = true;
    out.reserve(std::min<size_t>(count, 16));
    for (uint32_t i = 0; i < count; ++i) {
        if (ctx.diag_limit_reached()) return false;
        const auto sv = view.arr_try_get_str(*arr_ofs, i);
        if (!sv.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch",
                tp_path + "[" + std::to_string(i) + "]",
                "Type parameter name must be a string", "string"));
            ok = false;
        } else {
            out.emplace_back(*sv);
        }
    }
    return ok;
}

bool decode_type_args_l3(Lite3DecodeCtx& ctx,
                         size_t obj_ofs,
                         const std::string& path,
                         std::vector<TelosType>& out) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    const lite3cpp::Type ta_t = view.get_type_noexcept(obj_ofs, kL3TypeArgs);
    if (ta_t == lite3cpp::Type::Invalid || ta_t == lite3cpp::Type::Null) {
        return true;
    }
    const std::string ta_path = path + ".type_args";
    const auto arr_ofs = view.try_get_arr(obj_ofs, kL3TypeArgs);
    if (!arr_ofs.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", ta_path,
            "Field 'type_args' must be an array of TelosType", "array<TelosType>",
            std::string(l3_type_name(ta_t))));
        return false;
    }
    const uint32_t count = view.arr_size(*arr_ofs);
    if (count > ctx.max_obj_array_elems) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError, "MalformedLite3", ta_path,
            "Corrupted Lite3 'type_args' array length"));
        return false;
    }
    bool ok = true;
    out.reserve(std::min<size_t>(count, 16));
    for (uint32_t i = 0; i < count; ++i) {
        if (ctx.diag_limit_reached()) return false;
        const std::string apath = ta_path + "[" + std::to_string(i) + "]";
        if (const auto sv = view.arr_try_get_str(*arr_ofs, i); sv.has_value()) {
            const auto parsed = string_to_type(*sv);
            if (!parsed.has_value() || !is_primitive_kind(parsed->kind)) {
                diags.push_back(make_diag(
                    ErrorCode::EnumConstraintViolation, "UnknownType", apath,
                    "Unknown or non-primitive TelosType '" + std::string(*sv) + "'",
                    "valid TelosType", std::string(*sv), kTypeVocab));
                ok = false;
            } else {
                out.push_back(*parsed);
            }
        } else if (const auto elem_ofs = view.arr_try_get_obj(*arr_ofs, i); elem_ofs.has_value()) {
            if (!ctx.consume_node(apath)) return false;
            TelosType ta;
            if (decode_compound_type_l3(ctx, *elem_ofs, apath, ta, 0)) {
                out.push_back(std::move(ta));
            } else {
                ok = false;
            }
        } else {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", apath,
                "TelosType must be a string or compound type object", "string | object"));
            ok = false;
        }
    }
    return ok;
}

bool decode_memory_order_l3(const lite3cpp::BufferView& view,
                            size_t obj_ofs,
                            const lite3cpp::HashedKey& key,
                            const std::string& path,
                            MemoryOrder& out,
                            std::vector<RepairDiagnostic>& diags) {
    std::string s;
    if (!decode_required_string_l3(view, obj_ofs, key, path, s, diags)) {
        return false;
    }
    const auto parsed = string_to_memory_order(s);
    if (!parsed.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::EnumConstraintViolation,
            "InvalidMemoryOrder",
            path + "." + std::string(key.key),
            "Unknown memory order '" + s + "'",
            "relaxed | acquire | release | acq_rel | seq_cst",
            s,
            kMemoryOrderVocab));
        return false;
    }
    out = *parsed;
    return true;
}

bool decode_taint_role_l3(Lite3DecodeCtx& ctx,
                          size_t obj_ofs,
                          const std::string& path,
                          TaintRole& out) {
    out = TaintRole::None;
    const lite3cpp::Type t = ctx.view.get_type_noexcept(obj_ofs, kL3TaintRole);
    if (t == lite3cpp::Type::Invalid || t == lite3cpp::Type::Null) {
        return true;
    }
    std::string s;
    if (!decode_required_string_l3(ctx.view, obj_ofs, kL3TaintRole, path, s, ctx.diags)) {
        return false;
    }
    const auto parsed = string_to_taint_role(s);
    if (!parsed.has_value()) {
        ctx.diags.push_back(make_diag(
            ErrorCode::EnumConstraintViolation, "UnknownTaintRole", path + ".taint_role",
            "Unknown taint_role '" + s + "'", "none | source | sink | sanitizer", s, kTaintRoleVocab));
        return false;
    }
    out = *parsed;
    return true;
}

bool decode_typestate_op_l3(Lite3DecodeCtx& ctx,
                            size_t obj_ofs,
                            const std::string& path,
                            TypestateOp& out) {
    out = TypestateOp::None;
    const lite3cpp::Type t = ctx.view.get_type_noexcept(obj_ofs, kL3TypestateOp);
    if (t == lite3cpp::Type::Invalid || t == lite3cpp::Type::Null) {
        return true;
    }
    std::string s;
    if (!decode_required_string_l3(ctx.view, obj_ofs, kL3TypestateOp, path, s, ctx.diags)) {
        return false;
    }
    const auto parsed = string_to_typestate_op(s);
    if (!parsed.has_value()) {
        ctx.diags.push_back(make_diag(
            ErrorCode::EnumConstraintViolation, "UnknownTypestateOp", path + ".typestate_op",
            "Unknown typestate_op '" + s + "'", "none | open | use | close", s, kTypestateOpVocab));
        return false;
    }
    out = *parsed;
    return true;
}

bool decode_visibility_l3(Lite3DecodeCtx& ctx,
                          size_t obj_ofs,
                          const std::string& path,
                          Visibility& out,
                          bool* out_explicit = nullptr) {
    out = Visibility::Private;
    if (out_explicit != nullptr) {
        *out_explicit = false;
    }
    const lite3cpp::Type t = ctx.view.get_type_noexcept(obj_ofs, kL3Visibility);
    if (t == lite3cpp::Type::Invalid || t == lite3cpp::Type::Null) {
        return true;
    }
    std::string s;
    if (!decode_required_string_l3(ctx.view, obj_ofs, kL3Visibility, path, s, ctx.diags)) {
        return false;
    }
    const auto parsed = string_to_visibility(s);
    if (!parsed.has_value()) {
        ctx.diags.push_back(make_diag(
            ErrorCode::EnumConstraintViolation, "UnknownVisibility", path + ".visibility",
            "Unknown visibility '" + s + "'", "private | public", s, kVisibilityVocab));
        return false;
    }
    out = *parsed;
    if (out_explicit != nullptr) {
        *out_explicit = true;
    }
    return true;
}

bool decode_import_l3(Lite3DecodeCtx& ctx,
                      size_t obj_ofs,
                      const std::string& path,
                      ImportDecl& out) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    if (!ctx.consume_node(path)) return false;
    static constexpr std::array<std::string_view, 3> kKeys = {{"module_name", "alias", "symbols"}};
    bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
    ok = decode_required_string_l3(view, obj_ofs, kL3ModuleName, path, out.module_name, diags) && ok;
    const lite3cpp::Type at = view.get_type_noexcept(obj_ofs, kL3Alias);
    if (at != lite3cpp::Type::Invalid && at != lite3cpp::Type::Null) {
        ok = decode_required_string_l3(view, obj_ofs, kL3Alias, path, out.alias, diags) && ok;
    }
    const lite3cpp::Type st = view.get_type_noexcept(obj_ofs, kL3Symbols);
    if (st != lite3cpp::Type::Invalid && st != lite3cpp::Type::Null) {
        const auto syms_ofs = view.try_get_arr(obj_ofs, kL3Symbols);
        if (!syms_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".symbols",
                "Field 'symbols' must be an array of strings", "array<string>",
                std::string(l3_type_name(st))));
            ok = false;
        } else {
            const uint32_t count = view.arr_size(*syms_ofs);
            if (count > view.size() / 4) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", path + ".symbols",
                    "Corrupted Lite3 'symbols' array length"));
                ok = false;
            } else {
                out.symbols.reserve(std::min<size_t>(count, 64));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) return false;
                    const auto sv = view.arr_try_get_str(*syms_ofs, i);
                    if (!sv.has_value()) {
                        diags.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch",
                            path + ".symbols[" + std::to_string(i) + "]",
                            "Imported symbol entry must be a string", "string"));
                        ok = false;
                    } else {
                        out.symbols.emplace_back(*sv);
                    }
                }
            }
        }
    }
    return ok;
}

bool decode_expr_l3(Lite3DecodeCtx& ctx,
                    size_t obj_ofs,
                    const std::string& path,
                    uint32_t depth,
                    Expr& out);

bool decode_struct_l3(Lite3DecodeCtx& ctx,
                      size_t obj_ofs,
                      const std::string& path,
                      StructDecl& out) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    if (!ctx.consume_node(path)) return false;
    static constexpr std::array<std::string_view, 8> kKeys = {
        {"name", "fields", "visibility", "type_params", "align", "linear", "repr_c", "invariants"}};
    bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
    ok = decode_required_string_l3(view, obj_ofs, kL3Name, path, out.name, diags) && ok;
    ok = decode_visibility_l3(ctx, obj_ofs, path, out.visibility) && ok;
    ok = decode_type_params_l3(ctx, obj_ofs, path, out.type_params) && ok;
    if (view.get_type_noexcept(obj_ofs, kL3Align) != lite3cpp::Type::Invalid) {
        const auto av = view.try_get_i64(obj_ofs, kL3Align);
        if (!av.has_value() || *av < 0 || *av > static_cast<int64_t>(UINT32_MAX)) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".align",
                "StructDecl 'align' must be a u32 integer", "u32"));
            ok = false;
        } else {
            out.align_bytes = static_cast<uint32_t>(*av);
        }
    }
    if (view.get_type_noexcept(obj_ofs, kL3Linear) != lite3cpp::Type::Invalid) {
        const auto lv = view.try_get_bool(obj_ofs, kL3Linear);
        if (!lv.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".linear",
                "StructDecl 'linear' must be a boolean", "bool"));
            ok = false;
        } else {
            out.is_linear = *lv;
        }
    }
    if (view.get_type_noexcept(obj_ofs, kL3ReprC) != lite3cpp::Type::Invalid) {
        const auto rv = view.try_get_bool(obj_ofs, kL3ReprC);
        if (!rv.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".repr_c",
                "StructDecl 'repr_c' must be a boolean", "bool"));
            ok = false;
        } else {
            out.repr_c = *rv;
        }
    }
    const auto arr_ofs = view.try_get_arr(obj_ofs, kL3Fields);
    if (!arr_ofs.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".fields",
            "StructDecl requires array 'fields'", "array<FieldDecl>"));
        return false;
    }
    const uint32_t count = view.arr_size(*arr_ofs);
    if (count > ctx.max_obj_array_elems) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError, "MalformedLite3", path + ".fields",
            "Corrupted Lite3 'fields' array length"));
        return false;
    }
    static constexpr std::array<std::string_view, 3> kFieldKeys = {{"name", "type", "align"}};
    out.fields.reserve(std::min<size_t>(count, 64));
    for (uint32_t i = 0; i < count; ++i) {
        if (ctx.diag_limit_reached()) return false;
        const std::string fpath = path + ".fields[" + std::to_string(i) + "]";
        if (!ctx.consume_node(fpath)) return false;
        const auto f_ofs = view.arr_try_get_obj(*arr_ofs, i);
        if (!f_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", fpath,
                "FieldDecl must be an object", "object"));
            ok = false;
            continue;
        }
        bool f_ok = reject_unknown_keys_l3(view, *f_ofs, kFieldKeys, fpath, diags);
        FieldDecl fd;
        f_ok = decode_required_string_l3(view, *f_ofs, kL3Name, fpath, fd.name, diags) && f_ok;
        f_ok = decode_type_field_l3(ctx, *f_ofs, kL3Type, fpath, fd.type) && f_ok;
        if (view.get_type_noexcept(*f_ofs, kL3Align) != lite3cpp::Type::Invalid) {
            const auto fav = view.try_get_i64(*f_ofs, kL3Align);
            if (!fav.has_value() || *fav < 0 || *fav > static_cast<int64_t>(UINT32_MAX)) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", fpath + ".align",
                    "FieldDecl 'align' must be a u32 integer", "u32"));
                f_ok = false;
            } else {
                fd.align_bytes = static_cast<uint32_t>(*fav);
            }
        }
        if (f_ok) {
            out.fields.push_back(std::move(fd));
        } else {
            ok = false;
        }
    }
    const lite3cpp::Type inv_t = view.get_type_noexcept(obj_ofs, kL3Invariants);
    if (inv_t != lite3cpp::Type::Invalid) {
        const auto inv_ofs = view.try_get_arr(obj_ofs, kL3Invariants);
        if (!inv_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".invariants",
                "StructDecl 'invariants' must be an array", "array<Expr>"));
            ok = false;
        } else {
            const uint32_t inv_count = view.arr_size(*inv_ofs);
            if (inv_count > ctx.max_obj_array_elems) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", path + ".invariants",
                    "Corrupted Lite3 'invariants' array length"));
                return false;
            }
            out.invariants.reserve(std::min<size_t>(inv_count, 64));
            for (uint32_t i = 0; i < inv_count; ++i) {
                if (ctx.diag_limit_reached()) return false;
                const std::string ipath = path + ".invariants[" + std::to_string(i) + "]";
                const auto elem_ofs = view.arr_try_get_obj(*inv_ofs, i);
                if (!elem_ofs.has_value()) {
                    diags.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch, "TypeMismatch", ipath,
                        "StructDecl invariant must be an Expr object", "object"));
                    ok = false;
                    continue;
                }
                Expr inv;
                if (decode_expr_l3(ctx, *elem_ofs, ipath, 0, inv)) {
                    out.invariants.push_back(std::move(inv));
                } else {
                    ok = false;
                }
            }
        }
    }
    return ok;
}

bool decode_enum_l3(Lite3DecodeCtx& ctx,
                    size_t obj_ofs,
                    const std::string& path,
                    EnumDecl& out) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    if (!ctx.consume_node(path)) return false;
    static constexpr std::array<std::string_view, 3> kKeys = {{"name", "variants", "visibility"}};
    bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
    ok = decode_required_string_l3(view, obj_ofs, kL3Name, path, out.name, diags) && ok;
    ok = decode_visibility_l3(ctx, obj_ofs, path, out.visibility) && ok;
    const auto arr_ofs = view.try_get_arr(obj_ofs, kL3Variants);
    if (!arr_ofs.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".variants",
            "EnumDecl requires array 'variants'", "array<VariantDecl>"));
        return false;
    }
    const uint32_t count = view.arr_size(*arr_ofs);
    if (count > ctx.max_obj_array_elems) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError, "MalformedLite3", path + ".variants",
            "Corrupted Lite3 'variants' array length"));
        return false;
    }
    static constexpr std::array<std::string_view, 2> kVarKeys = {{"name", "payload"}};
    out.variants.reserve(std::min<size_t>(count, 64));
    for (uint32_t i = 0; i < count; ++i) {
        if (ctx.diag_limit_reached()) return false;
        const std::string vpath = path + ".variants[" + std::to_string(i) + "]";
        if (!ctx.consume_node(vpath)) return false;
        const auto v_ofs = view.arr_try_get_obj(*arr_ofs, i);
        if (!v_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", vpath,
                "VariantDecl must be an object", "object"));
            ok = false;
            continue;
        }
        bool v_ok = reject_unknown_keys_l3(view, *v_ofs, kVarKeys, vpath, diags);
        VariantDecl vd;
        v_ok = decode_required_string_l3(view, *v_ofs, kL3Name, vpath, vd.name, diags) && v_ok;
        const lite3cpp::Type pt = view.get_type_noexcept(*v_ofs, kL3Payload);
        if (pt != lite3cpp::Type::Invalid && pt != lite3cpp::Type::Null) {
            TelosType payload_t;
            if (decode_type_field_l3(ctx, *v_ofs, kL3Payload, vpath, payload_t)) {
                vd.payload = std::move(payload_t);
            } else {
                v_ok = false;
            }
        }
        if (v_ok) {
            out.variants.push_back(std::move(vd));
        } else {
            ok = false;
        }
    }
    return ok;
}

bool decode_effects_l3(Lite3DecodeCtx& ctx,
                       size_t obj_ofs,
                       const std::string& path,
                       uint32_t& out_effects) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    out_effects = EffectBits::Pure;
    const lite3cpp::Type t = view.get_type_noexcept(obj_ofs, kL3Effects);
    if (t == lite3cpp::Type::Invalid) {
        return true;
    }
    const std::string eff_path = path + ".effects";
    if (t != lite3cpp::Type::Array) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            eff_path,
            "Field 'effects' must be an array of effect names",
            "array<string>",
            std::string(l3_type_name(t))));
        return false;
    }
    const auto arr_ofs = view.try_get_arr(obj_ofs, kL3Effects);
    if (!arr_ofs.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError, "MalformedLite3", eff_path,
            "Corrupted Lite3 'effects' array"));
        return false;
    }
    const uint32_t count = view.arr_size(*arr_ofs);
    if (count > view.size() / 4) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError, "MalformedLite3", eff_path,
            "Corrupted Lite3 'effects' array length"));
        return false;
    }
    bool ok = true;
    for (uint32_t i = 0; i < count; ++i) {
        if (ctx.diag_limit_reached()) {
            return false;
        }
        const std::string elem_path = eff_path + "[" + std::to_string(i) + "]";
        const auto name_sv = view.arr_try_get_str(*arr_ofs, i);
        if (!name_sv.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                elem_path,
                "Effect entry must be a string",
                "effect name string"));
            ok = false;
            continue;
        }
        const auto bit = name_to_effect_bit(*name_sv);
        if (!bit.has_value()) {
            const std::string name(*name_sv);
            diags.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "UnknownEffect",
                elem_path,
                "Unknown effect name '" + name + "'",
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

bool decode_params_l3(Lite3DecodeCtx& ctx,
                      size_t obj_ofs,
                      const std::string& path,
                      std::vector<ParamDecl>& out) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    const lite3cpp::Type t = view.get_type_noexcept(obj_ofs, kL3Params);
    if (t == lite3cpp::Type::Invalid) {
        return true;
    }
    const std::string params_path = path + ".params";
    if (t != lite3cpp::Type::Array) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            params_path,
            "Field 'params' must be an array",
            "array<ParamDecl>",
            std::string(l3_type_name(t))));
        return false;
    }
    const auto arr_ofs = view.try_get_arr(obj_ofs, kL3Params);
    if (!arr_ofs.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError, "MalformedLite3", params_path,
            "Corrupted Lite3 'params' array"));
        return false;
    }
    const uint32_t count = view.arr_size(*arr_ofs);
    if (count > ctx.max_obj_array_elems) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError, "MalformedLite3", params_path,
            "Corrupted Lite3 'params' array length"));
        return false;
    }
    static constexpr std::array<std::string_view, 3> kParamKeys = {{"name", "type", "secret"}};
    bool ok = true;
    out.reserve(std::min<size_t>(count, 64));
    for (uint32_t i = 0; i < count; ++i) {
        if (ctx.diag_limit_reached()) {
            return false;
        }
        const std::string p_path = params_path + "[" + std::to_string(i) + "]";
        if (!ctx.consume_node(p_path)) {
            return false;
        }
        const auto p_ofs = view.arr_try_get_obj(*arr_ofs, i);
        if (!p_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", p_path,
                "Parameter declaration must be an object", "object"));
            ok = false;
            continue;
        }
        bool p_ok = reject_unknown_keys_l3(view, *p_ofs, kParamKeys, p_path, diags);
        ParamDecl decl;
        p_ok = decode_required_string_l3(view, *p_ofs, kL3Name, p_path, decl.name, diags) && p_ok;
        p_ok = decode_type_field_l3(ctx, *p_ofs, kL3Type, p_path, decl.type) && p_ok;
        const lite3cpp::Type sec_t = view.get_type_noexcept(*p_ofs, kL3Secret);
        if (sec_t != lite3cpp::Type::Invalid) {
            const auto sec_v = view.try_get_bool(*p_ofs, kL3Secret);
            if (!sec_v.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", p_path + ".secret",
                    "Field 'secret' must be a boolean", "bool",
                    std::string(l3_type_name(sec_t))));
                p_ok = false;
            } else {
                decl.secret = *sec_v;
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

bool decode_expr_l3(Lite3DecodeCtx& ctx,
                    size_t obj_ofs,
                    const std::string& path,
                    uint32_t depth,
                    Expr& out) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    if (!ctx.consume_node(path)) {
        return false;
    }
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

    std::string kind;
    if (!decode_required_string_l3(view, obj_ofs, kL3Kind, path, kind, diags)) {
        return false;
    }

    if (kind == "lit_bool") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto val = view.try_get_bool(obj_ofs, kL3Value);
        if (!val.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".value",
                "lit_bool requires boolean 'value'", "bool",
                std::string(l3_type_name(view.get_type_noexcept(obj_ofs, kL3Value)))));
            return false;
        }
        out = Expr::make_bool(*val);
        return keys_ok;
    }

    if (kind == "lit_i32") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto val = view.try_get_i64(obj_ofs, kL3Value);
        if (!val.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".value",
                "lit_i32 requires integer 'value'", "i32",
                std::string(l3_type_name(view.get_type_noexcept(obj_ofs, kL3Value)))));
            return false;
        }
        if (*val < std::numeric_limits<int32_t>::min() ||
            *val > std::numeric_limits<int32_t>::max()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "IntegerOutOfRange", path + ".value",
                "Integer value out of i32 range", "i32 [-2147483648..2147483647]",
                std::to_string(*val)));
            return false;
        }
        out = Expr::make_i32(static_cast<int32_t>(*val));
        return keys_ok;
    }

    if (kind == "lit_i64") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto val = view.try_get_i64(obj_ofs, kL3Value);
        if (!val.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".value",
                "lit_i64 requires integer 'value'", "i64",
                std::string(l3_type_name(view.get_type_noexcept(obj_ofs, kL3Value)))));
            return false;
        }
        out = Expr::make_i64(*val);
        return keys_ok;
    }

    if (kind == "lit_str_z") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string val;
        if (!decode_required_string_l3(view, obj_ofs, kL3Value, path, val, diags)) {
            return false;
        }
        out = Expr::make_str_z(std::move(val));
        return keys_ok;
    }

    if (kind == "var") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "name"}};
        bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string name;
        if (!decode_required_string_l3(view, obj_ofs, kL3Name, path, name, diags)) {
            return false;
        }
        keys_ok = check_qualified_name_format(name, path + ".name", diags) && keys_ok;
        out = Expr::make_var(std::move(name));
        return keys_ok;
    }

    if (kind == "unary") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "op", "operand"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string op_str;
        if (!decode_required_string_l3(view, obj_ofs, kL3Op, path, op_str, diags)) {
            return false;
        }
        const auto op = string_to_unary_op(op_str);
        if (!op.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::UnknownOp, "UnknownUnaryOp", path + ".op",
                "Unknown unary operator '" + op_str + "'", "neg | not | bit_not", op_str, kUnaryOpVocab));
            return false;
        }
        const auto op_ofs = view.try_get_obj(obj_ofs, kL3Operand);
        if (!op_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".operand",
                "unary expression requires object 'operand'", "Expr"));
            return false;
        }
        Expr operand;
        if (!decode_expr_l3(ctx, *op_ofs, path + ".operand", depth + 1, operand)) {
            return false;
        }
        out = Expr::make_unary(*op, std::move(operand));
        return ok;
    }

    if (kind == "binary") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "op", "lhs", "rhs"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string op_str;
        if (!decode_required_string_l3(view, obj_ofs, kL3Op, path, op_str, diags)) {
            return false;
        }
        const auto op = string_to_binary_op(op_str);
        if (!op.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::UnknownOp, "UnknownBinaryOp", path + ".op",
                "Unknown binary operator '" + op_str + "'", "valid binary op", op_str,
                kBinaryOpVocab));
            return false;
        }
        const auto lhs_ofs = view.try_get_obj(obj_ofs, kL3Lhs);
        const auto rhs_ofs = view.try_get_obj(obj_ofs, kL3Rhs);
        Expr lhs;
        Expr rhs;
        if (!lhs_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".lhs",
                "binary expression requires object 'lhs'", "Expr"));
            ok = false;
        } else if (!decode_expr_l3(ctx, *lhs_ofs, path + ".lhs", depth + 1, lhs)) {
            ok = false;
        }
        if (!rhs_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".rhs",
                "binary expression requires object 'rhs'", "Expr"));
            ok = false;
        } else if (!decode_expr_l3(ctx, *rhs_ofs, path + ".rhs", depth + 1, rhs)) {
            ok = false;
        }
        if (!ok) {
            return false;
        }
        out = Expr::make_binary(*op, std::move(lhs), std::move(rhs));
        return true;
    }

    if (kind == "call") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "callee_id", "args", "type_args"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string callee_id;
        if (!decode_required_string_l3(view, obj_ofs, kL3CalleeId, path, callee_id, diags)) {
            return false;
        }
        ok = check_qualified_name_format(callee_id, path + ".callee_id", diags) && ok;
        std::vector<TelosType> type_args;
        ok = decode_type_args_l3(ctx, obj_ofs, path, type_args) && ok;
        std::vector<Expr> args;
        const lite3cpp::Type args_t = view.get_type_noexcept(obj_ofs, kL3Args);
        if (args_t != lite3cpp::Type::Invalid) {
            if (args_t != lite3cpp::Type::Array) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".args",
                    "call 'args' must be an array", "array<Expr>",
                    std::string(l3_type_name(args_t))));
                return false;
            }
            const auto args_ofs = view.try_get_arr(obj_ofs, kL3Args);
            if (!args_ofs.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", path + ".args",
                    "Corrupted Lite3 'args' array"));
                return false;
            }
            const uint32_t count = view.arr_size(*args_ofs);
            if (count > ctx.max_obj_array_elems) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", path + ".args",
                    "Corrupted Lite3 'args' array length"));
                return false;
            }
            args.reserve(std::min<size_t>(count, 64));
            for (uint32_t i = 0; i < count; ++i) {
                if (ctx.diag_limit_reached()) {
                    return false;
                }
                const std::string arg_path = path + ".args[" + std::to_string(i) + "]";
                const auto elem_ofs = view.arr_try_get_obj(*args_ofs, i);
                if (!elem_ofs.has_value()) {
                    diags.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch, "TypeMismatch", arg_path,
                        "Call argument must be an Expr object", "object"));
                    ok = false;
                    continue;
                }
                Expr arg;
                if (decode_expr_l3(ctx, *elem_ofs, arg_path, depth + 1, arg)) {
                    args.push_back(std::move(arg));
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) {
            return false;
        }
        out = Expr::make_call(std::move(callee_id), std::move(args), std::move(type_args));
        return true;
    }

    if (kind == "struct_init") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "type_name", "field_values", "type_args"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string type_name;
        ok = decode_required_string_l3(view, obj_ofs, kL3TypeName, path, type_name, diags) && ok;
        ok = check_qualified_name_format(type_name, path + ".type_name", diags) && ok;
        std::vector<TelosType> type_args;
        ok = decode_type_args_l3(ctx, obj_ofs, path, type_args) && ok;
        std::vector<Expr> vals;
        const lite3cpp::Type fv_t = view.get_type_noexcept(obj_ofs, kL3FieldValues);
        if (fv_t != lite3cpp::Type::Invalid) {
            const auto fv_ofs = view.try_get_arr(obj_ofs, kL3FieldValues);
            if (!fv_ofs.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".field_values",
                    "struct_init 'field_values' must be an array", "array<Expr>",
                    std::string(l3_type_name(fv_t))));
                return false;
            }
            const uint32_t count = view.arr_size(*fv_ofs);
            if (count > ctx.max_obj_array_elems) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", path + ".field_values",
                    "Corrupted Lite3 'field_values' array length"));
                return false;
            }
            vals.reserve(std::min<size_t>(count, 64));
            for (uint32_t i = 0; i < count; ++i) {
                if (ctx.diag_limit_reached()) return false;
                const std::string fpath = path + ".field_values[" + std::to_string(i) + "]";
                const auto elem_ofs = view.arr_try_get_obj(*fv_ofs, i);
                if (!elem_ofs.has_value()) {
                    diags.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch, "TypeMismatch", fpath,
                        "Field value must be an Expr object", "object"));
                    ok = false;
                    continue;
                }
                Expr fv;
                if (decode_expr_l3(ctx, *elem_ofs, fpath, depth + 1, fv)) {
                    vals.push_back(std::move(fv));
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) return false;
        out = Expr::make_struct_init(std::move(type_name), std::move(vals), std::move(type_args));
        return true;
    }

    if (kind == "field_get") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "base", "field_name"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string field_name;
        ok = decode_required_string_l3(view, obj_ofs, kL3FieldName, path, field_name, diags) && ok;
        const auto base_ofs = view.try_get_obj(obj_ofs, kL3Base);
        Expr base;
        if (!base_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".base",
                "field_get expression requires object 'base'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *base_ofs, path + ".base", depth + 1, base) && ok;
        }
        if (!ok) return false;
        out = Expr::make_field_get(std::move(base), std::move(field_name));
        return true;
    }

    if (kind == "enum_init") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "enum_name", "variant_name", "payload"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string enum_name;
        std::string variant_name;
        ok = decode_required_string_l3(view, obj_ofs, kL3EnumName, path, enum_name, diags) && ok;
        ok = check_qualified_name_format(enum_name, path + ".enum_name", diags) && ok;
        ok = decode_required_string_l3(view, obj_ofs, kL3VariantName, path, variant_name, diags) && ok;
        std::optional<Expr> payload;
        const lite3cpp::Type pt = view.get_type_noexcept(obj_ofs, kL3Payload);
        if (pt != lite3cpp::Type::Invalid && pt != lite3cpp::Type::Null) {
            const auto p_ofs = view.try_get_obj(obj_ofs, kL3Payload);
            if (!p_ofs.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".payload",
                    "enum_init 'payload' must be an Expr object", "object",
                    std::string(l3_type_name(pt))));
                ok = false;
            } else {
                Expr p;
                if (decode_expr_l3(ctx, *p_ofs, path + ".payload", depth + 1, p)) {
                    payload = std::move(p);
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) return false;
        out = Expr::make_enum_init(std::move(enum_name), std::move(variant_name), std::move(payload));
        return true;
    }

    if (kind == "ok" || kind == "err") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "ok_type", "err_type", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType ok_t;
        TelosType err_t;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3OkType, path, ok_t, /*type_depth=*/1) && ok;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ErrType, path, err_t, /*type_depth=*/1) && ok;
        const auto val_ofs = view.try_get_obj(obj_ofs, kL3Value);
        Expr val;
        if (!val_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                kind + " expression requires object 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *val_ofs, path + ".value", depth + 1, val) && ok;
        }
        if (!ok) return false;
        out = (kind == "ok") ? Expr::make_ok(std::move(ok_t), std::move(err_t), std::move(val))
                             : Expr::make_err(std::move(ok_t), std::move(err_t), std::move(val));
        return true;
    }

    if (kind == "slice_len") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "slice"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto s_ofs = view.try_get_obj(obj_ofs, kL3Slice);
        Expr s;
        if (!s_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".slice",
                "slice_len expression requires object 'slice'", "Expr"));
            return false;
        }
        ok = decode_expr_l3(ctx, *s_ofs, path + ".slice", depth + 1, s) && ok;
        if (!ok) return false;
        out = Expr::make_slice_len(std::move(s));
        return true;
    }

    if (kind == "slice_index") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "slice", "index"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto s_ofs = view.try_get_obj(obj_ofs, kL3Slice);
        const auto i_ofs = view.try_get_obj(obj_ofs, kL3Index);
        Expr s;
        Expr idx;
        if (!s_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".slice",
                "slice_index expression requires object 'slice'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *s_ofs, path + ".slice", depth + 1, s) && ok;
        }
        if (!i_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".index",
                "slice_index expression requires object 'index'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *i_ofs, path + ".index", depth + 1, idx) && ok;
        }
        if (!ok) return false;
        out = Expr::make_slice_index(std::move(s), std::move(idx));
        return true;
    }

    if (kind == "slice_load_le") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "target_type", "slice", "offset"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType target_t;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3TargetType, path, target_t) && ok;
        const auto s_ofs = view.try_get_obj(obj_ofs, kL3Slice);
        const auto o_ofs = view.try_get_obj(obj_ofs, kL3Offset);
        Expr s;
        Expr ofs;
        if (!s_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".slice",
                "slice_load_le expression requires object 'slice'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *s_ofs, path + ".slice", depth + 1, s) && ok;
        }
        if (!o_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".offset",
                "slice_load_le expression requires object 'offset'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *o_ofs, path + ".offset", depth + 1, ofs) && ok;
        }
        if (!ok) return false;
        out = Expr::make_slice_load_le(std::move(target_t), std::move(s), std::move(ofs));
        return true;
    }

    if (kind == "subslice") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "slice", "start", "len"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto s_ofs = view.try_get_obj(obj_ofs, kL3Slice);
        const auto st_ofs = view.try_get_obj(obj_ofs, kL3Start);
        const auto ln_ofs = view.try_get_obj(obj_ofs, kL3Len);
        Expr s, st, ln;
        if (!s_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".slice",
                "subslice expression requires object 'slice'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *s_ofs, path + ".slice", depth + 1, s) && ok;
        }
        if (!st_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".start",
                "subslice expression requires object 'start'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *st_ofs, path + ".start", depth + 1, st) && ok;
        }
        if (!ln_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".len",
                "subslice expression requires object 'len'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *ln_ofs, path + ".len", depth + 1, ln) && ok;
        }
        if (!ok) return false;
        out = Expr::make_subslice(std::move(s), std::move(st), std::move(ln));
        return true;
    }

    if (kind == "borrow" || kind == "borrow_mut") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "var_name"}};
        bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string var_name;
        if (!decode_required_string_l3(view, obj_ofs, kL3VarName, path, var_name, diags)) {
            return false;
        }
        keys_ok = check_qualified_name_format(var_name, path + ".var_name", diags) && keys_ok;
        out = (kind == "borrow") ? Expr::make_borrow(std::move(var_name))
                                 : Expr::make_borrow_mut(std::move(var_name));
        return keys_ok;
    }

    if (kind == "deref") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "operand"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto op_ofs = view.try_get_obj(obj_ofs, kL3Operand);
        Expr op;
        if (!op_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".operand",
                "deref expression requires object 'operand'", "Expr"));
            return false;
        }
        ok = decode_expr_l3(ctx, *op_ofs, path + ".operand", depth + 1, op) && ok;
        if (!ok) return false;
        out = Expr::make_deref(std::move(op));
        return true;
    }

    if (kind == "lit_u32") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto val = view.try_get_i64(obj_ofs, kL3Value);
        if (!val.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".value",
                "lit_u32 requires integer 'value'", "u32",
                std::string(l3_type_name(view.get_type_noexcept(obj_ofs, kL3Value)))));
            return false;
        }
        if (*val < 0 || *val > static_cast<int64_t>(std::numeric_limits<uint32_t>::max())) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "IntegerOutOfRange", path + ".value",
                "Integer value out of u32 range", "u32 [0..4294967295]", std::to_string(*val)));
            return false;
        }
        out = Expr::make_u32(static_cast<uint32_t>(*val));
        return keys_ok;
    }

    if (kind == "lit_u64") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto val = view.try_get_i64(obj_ofs, kL3Value);
        if (!val.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".value",
                "lit_u64 requires integer 'value'", "u64",
                std::string(l3_type_name(view.get_type_noexcept(obj_ofs, kL3Value)))));
            return false;
        }
        out = Expr::make_u64(std::bit_cast<uint64_t>(*val));
        return keys_ok;
    }

    if (kind == "lit_f32") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const lite3cpp::Type vt = view.get_type_noexcept(obj_ofs, kL3Value);
        if (vt == lite3cpp::Type::String) {
            std::string s;
            if (!decode_required_string_l3(view, obj_ofs, kL3Value, path, s, diags)) return false;
            const auto nf = parse_nonfinite_f32(s);
            if (!nf.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "InvalidFloat", path + ".value",
                    "Invalid non-finite f32 literal '" + s + "'", "f32 | Inf | -Inf | NaN", s));
                return false;
            }
            out = Expr::make_f32(*nf);
            return keys_ok;
        }
        const auto dval = view.try_get_f64(obj_ofs, kL3Value);
        if (!dval.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".value",
                "lit_f32 requires float or non-finite string 'value'", "f32",
                std::string(l3_type_name(vt))));
            return false;
        }
        const float f = static_cast<float>(*dval);
        if (!std::isfinite(f)) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "FloatOutOfRange", path + ".value",
                "Float literal overflows f32 finite range", "finite f32"));
            return false;
        }
        out = Expr::make_f32(f);
        return keys_ok;
    }

    if (kind == "lit_f64") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        const bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const lite3cpp::Type vt = view.get_type_noexcept(obj_ofs, kL3Value);
        if (vt == lite3cpp::Type::String) {
            std::string s;
            if (!decode_required_string_l3(view, obj_ofs, kL3Value, path, s, diags)) return false;
            const auto nf = parse_nonfinite_f64(s);
            if (!nf.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "InvalidFloat", path + ".value",
                    "Invalid non-finite f64 literal '" + s + "'", "f64 | Inf | -Inf | NaN", s));
                return false;
            }
            out = Expr::make_f64(*nf);
            return keys_ok;
        }
        const auto dval = view.try_get_f64(obj_ofs, kL3Value);
        if (!dval.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".value",
                "lit_f64 requires float or non-finite string 'value'", "f64",
                std::string(l3_type_name(vt))));
            return false;
        }
        if (!std::isfinite(*dval)) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "InvalidFloat", path + ".value",
                "lit_f64 non-finite values must be encoded as canonical strings ('Inf', '-Inf', 'NaN', or 'nan:0x...')",
                "finite f64 or canonical non-finite string", "non-finite f64"));
            return false;
        }
        out = Expr::make_f64(*dval);
        return keys_ok;
    }

    if (kind == "cast") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "target_type", "operand"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType target_t;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3TargetType, path, target_t) && ok;
        const auto op_ofs = view.try_get_obj(obj_ofs, kL3Operand);
        Expr op;
        if (!op_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".operand",
                "cast requires object 'operand'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *op_ofs, path + ".operand", depth + 1, op) && ok;
        }
        if (!ok) return false;
        out = Expr::make_cast(std::move(target_t), std::move(op));
        return true;
    }

    if (kind == "bitcast") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "target_type", "operand"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType target_t;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3TargetType, path, target_t) && ok;
        const auto op_ofs = view.try_get_obj(obj_ofs, kL3Operand);
        Expr op;
        if (!op_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".operand",
                "bitcast requires object 'operand'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *op_ofs, path + ".operand", depth + 1, op) && ok;
        }
        if (!ok) return false;
        out = Expr::make_bitcast(std::move(target_t), std::move(op));
        return true;
    }

    if (kind == "box_new") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem_type", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType elem_t;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ElemType, path, elem_t, /*type_depth=*/2) && ok;
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        Expr val;
        if (!v_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "box_new requires object 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, val) && ok;
        }
        if (!ok) return false;
        out = Expr::make_box_new(std::move(elem_t), std::move(val));
        return true;
    }

    if (kind == "buf_alloc") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "elem_type", "len", "align"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType elem_t;
        uint32_t align_bytes = 0;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ElemType, path, elem_t, /*type_depth=*/2) && ok;
        const auto l_ofs = view.try_get_obj(obj_ofs, kL3Len);
        Expr len;
        if (!l_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".len",
                "buf_alloc requires object 'len'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *l_ofs, path + ".len", depth + 1, len) && ok;
        }
        if (view.get_type_noexcept(obj_ofs, kL3Align) != lite3cpp::Type::Invalid) {
            const auto av = view.try_get_i64(obj_ofs, kL3Align);
            if (!av.has_value() || *av < 0 || *av > static_cast<int64_t>(UINT32_MAX)) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".align",
                    "buf_alloc 'align' must be a u32 integer", "u32"));
                ok = false;
            } else {
                align_bytes = static_cast<uint32_t>(*av);
            }
        }
        if (!ok) return false;
        out = Expr::make_buf_alloc(std::move(elem_t), std::move(len), align_bytes);
        return true;
    }

    if (kind == "stack_buf_zero") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem_type", "len"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType elem_t;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ElemType, path, elem_t, /*type_depth=*/2) && ok;
        const auto len_v = view.try_get_i64(obj_ofs, kL3Len);
        if (!len_v.has_value() || *len_v < 0) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".len",
                "stack_buf_zero requires non-negative integer 'len'", "u64"));
            ok = false;
        }
        if (!ok) return false;
        out = Expr::make_stack_buf_zero(std::move(elem_t), static_cast<uint64_t>(*len_v));
        return true;
    }

    if (kind == "arena_create") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "cap", "align"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto c_ofs = view.try_get_obj(obj_ofs, kL3Cap);
        Expr cap;
        if (!c_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".cap",
                "arena_create requires object 'cap'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *c_ofs, path + ".cap", depth + 1, cap) && ok;
        }
        uint32_t align_bytes = 0;
        if (view.get_type_noexcept(obj_ofs, kL3Align) != lite3cpp::Type::Invalid) {
            const auto av = view.try_get_i64(obj_ofs, kL3Align);
            if (!av.has_value() || *av < 0) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".align",
                    "arena_create 'align' must be a non-negative integer", "u32"));
                ok = false;
            } else {
                align_bytes = static_cast<uint32_t>(*av);
            }
        }
        if (!ok) return false;
        out = Expr::make_arena_create(std::move(cap), align_bytes);
        return true;
    }

    if (kind == "arena_alloc") {
        static constexpr std::array<std::string_view, 5> kKeys = {
            {"kind", "var_name", "elem_type", "len", "align"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string var_name;
        ok = decode_required_string_l3(view, obj_ofs, kL3VarName, path, var_name, diags) && ok;
        TelosType elem_t;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ElemType, path, elem_t, /*type_depth=*/2) && ok;
        const auto l_ofs = view.try_get_obj(obj_ofs, kL3Len);
        Expr len;
        if (!l_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".len",
                "arena_alloc requires object 'len'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *l_ofs, path + ".len", depth + 1, len) && ok;
        }
        uint32_t align_bytes = 0;
        if (view.get_type_noexcept(obj_ofs, kL3Align) != lite3cpp::Type::Invalid) {
            const auto av = view.try_get_i64(obj_ofs, kL3Align);
            if (!av.has_value() || *av < 0) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".align",
                    "arena_alloc 'align' must be a non-negative integer", "u32"));
                ok = false;
            } else {
                align_bytes = static_cast<uint32_t>(*av);
            }
        }
        if (!ok) return false;
        out = Expr::make_arena_alloc(std::move(var_name), std::move(elem_t), std::move(len), align_bytes);
        return true;
    }

    if (kind == "arena_used" || kind == "arena_cap") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "arena"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto a_ofs = view.try_get_obj(obj_ofs, kL3Arena);
        Expr a;
        if (!a_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".arena",
                kind + " requires object 'arena'", "Expr"));
            return false;
        }
        ok = decode_expr_l3(ctx, *a_ofs, path + ".arena", depth + 1, a) && ok;
        if (!ok) return false;
        out = (kind == "arena_used") ? Expr::make_arena_used(std::move(a))
                                     : Expr::make_arena_cap(std::move(a));
        return true;
    }

    if (kind == "buf_len") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "buf"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto b_ofs = view.try_get_obj(obj_ofs, kL3Buf);
        Expr b;
        if (!b_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".buf",
                "buf_len requires object 'buf'", "Expr"));
            return false;
        }
        ok = decode_expr_l3(ctx, *b_ofs, path + ".buf", depth + 1, b) && ok;
        if (!ok) return false;
        out = Expr::make_buf_len(std::move(b));
        return true;
    }

    if (kind == "buf_as_slice" || kind == "buf_as_mut_slice") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "var_name"}};
        const bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string var_name;
        if (!decode_required_string_l3(view, obj_ofs, kL3VarName, path, var_name, diags)) return false;
        out = (kind == "buf_as_slice") ? Expr::make_buf_as_slice(std::move(var_name))
                                       : Expr::make_buf_as_mut_slice(std::move(var_name));
        return keys_ok;
    }

    if (kind == "mutex_new" || kind == "atomic_new") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem_type", "init"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType elem_t;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ElemType, path, elem_t, /*type_depth=*/1) && ok;
        const auto i_ofs = view.try_get_obj(obj_ofs, kL3Init);
        Expr init_e;
        if (!i_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".init",
                kind + " requires object 'init'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *i_ofs, path + ".init", depth + 1, init_e) && ok;
        }
        if (!ok) return false;
        out = (kind == "mutex_new") ? Expr::make_mutex_new(std::move(elem_t), std::move(init_e))
                                    : Expr::make_atomic_new(std::move(elem_t), std::move(init_e));
        return true;
    }

    if (kind == "atomic_load") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "target", "order"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        MemoryOrder ord = MemoryOrder::SeqCst;
        ok = decode_memory_order_l3(view, obj_ofs, kL3Order, path, ord, diags) && ok;
        const auto t_ofs = view.try_get_obj(obj_ofs, kL3Target);
        Expr tgt;
        if (!t_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".target",
                "atomic_load requires object 'target'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *t_ofs, path + ".target", depth + 1, tgt) && ok;
        }
        if (!ok) return false;
        out = Expr::make_atomic_load(std::move(tgt), ord);
        return true;
    }

    if (kind == "atomic_fetch_add") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "target", "delta", "order"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        MemoryOrder ord = MemoryOrder::SeqCst;
        ok = decode_memory_order_l3(view, obj_ofs, kL3Order, path, ord, diags) && ok;
        const auto t_ofs = view.try_get_obj(obj_ofs, kL3Target);
        const auto d_ofs = view.try_get_obj(obj_ofs, kL3Delta);
        Expr tgt;
        Expr delta;
        if (!t_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".target",
                "atomic_fetch_add requires object 'target'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *t_ofs, path + ".target", depth + 1, tgt) && ok;
        }
        if (!d_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".delta",
                "atomic_fetch_add requires object 'delta'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *d_ofs, path + ".delta", depth + 1, delta) && ok;
        }
        if (!ok) return false;
        out = Expr::make_atomic_fetch_add(std::move(tgt), std::move(delta), ord);
        return true;
    }

    if (kind == "atomic_cas") {
        static constexpr std::array<std::string_view, 6> kKeys = {
            {"kind", "target", "expected", "desired", "success_order", "failure_order"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        MemoryOrder succ = MemoryOrder::SeqCst;
        MemoryOrder fail = MemoryOrder::Acquire;
        ok = decode_memory_order_l3(view, obj_ofs, kL3SuccessOrder, path, succ, diags) && ok;
        ok = decode_memory_order_l3(view, obj_ofs, kL3FailureOrder, path, fail, diags) && ok;
        const auto t_ofs = view.try_get_obj(obj_ofs, kL3Target);
        const auto e_ofs = view.try_get_obj(obj_ofs, kL3Expected);
        const auto d_ofs = view.try_get_obj(obj_ofs, kL3Desired);
        Expr tgt;
        Expr exp_e;
        Expr des_e;
        if (!t_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".target",
                "atomic_cas requires object 'target'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *t_ofs, path + ".target", depth + 1, tgt) && ok;
        }
        if (!e_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".expected",
                "atomic_cas requires object 'expected'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *e_ofs, path + ".expected", depth + 1, exp_e) && ok;
        }
        if (!d_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".desired",
                "atomic_cas requires object 'desired'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *d_ofs, path + ".desired", depth + 1, des_e) && ok;
        }
        if (!ok) return false;
        out = Expr::make_atomic_cas(std::move(tgt), std::move(exp_e), std::move(des_e), succ, fail);
        return true;
    }

    if (kind == "spawn") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "callee_id", "args"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string callee_id;
        if (!decode_required_string_l3(view, obj_ofs, kL3CalleeId, path, callee_id, diags)) {
            return false;
        }
        ok = check_qualified_name_format(callee_id, path + ".callee_id", diags) && ok;
        std::vector<Expr> args;
        const lite3cpp::Type args_t = view.get_type_noexcept(obj_ofs, kL3Args);
        if (args_t != lite3cpp::Type::Invalid) {
            const auto args_ofs = view.try_get_arr(obj_ofs, kL3Args);
            if (!args_ofs.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".args",
                    "spawn 'args' must be an array", "array<Expr>",
                    std::string(l3_type_name(args_t))));
                return false;
            }
            const uint32_t count = view.arr_size(*args_ofs);
            if (count > ctx.max_obj_array_elems) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", path + ".args",
                    "Corrupted Lite3 'args' array length"));
                return false;
            }
            args.reserve(std::min<size_t>(count, 64));
            for (uint32_t i = 0; i < count; ++i) {
                if (ctx.diag_limit_reached()) return false;
                const std::string arg_path = path + ".args[" + std::to_string(i) + "]";
                const auto elem_ofs = view.arr_try_get_obj(*args_ofs, i);
                if (!elem_ofs.has_value()) {
                    diags.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch, "TypeMismatch", arg_path,
                        "Spawn argument must be an Expr object", "object"));
                    ok = false;
                    continue;
                }
                Expr arg;
                if (decode_expr_l3(ctx, *elem_ofs, arg_path, depth + 1, arg)) {
                    args.push_back(std::move(arg));
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) return false;
        out = Expr::make_spawn(std::move(callee_id), std::move(args));
        return true;
    }

    if (kind == "join") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "handle_var"}};
        const bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string handle_var;
        if (!decode_required_string_l3(view, obj_ofs, kL3HandleVar, path, handle_var, diags)) {
            return false;
        }
        out = Expr::make_join(std::move(handle_var));
        return keys_ok;
    }

    if (kind == "fn_addr") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "callee_id"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string callee_id;
        ok = decode_required_string_l3(view, obj_ofs, kL3CalleeId, path, callee_id, diags) && ok;
        if (!ok) return false;
        out = Expr::make_fn_addr(std::move(callee_id));
        return true;
    }

    if (kind == "fn_ptr_null") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "fn_ptr_type"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType fp_t;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3FnPtrType, path, fp_t) && ok;
        if (!ok) return false;
        out = Expr::make_fn_ptr_null(std::move(fp_t));
        return true;
    }

    if (kind == "fn_ptr_is_null") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "operand"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto op_ofs = view.try_get_obj(obj_ofs, kL3Operand);
        if (!op_ofs.has_value()) return false;
        Expr op;
        ok = decode_expr_l3(ctx, *op_ofs, path + ".operand", depth + 1, op) && ok;
        if (!ok) return false;
        out = Expr::make_fn_ptr_is_null(std::move(op));
        return true;
    }

    if (kind == "call_indirect") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "callee", "args"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto c_ofs = view.try_get_obj(obj_ofs, kL3Callee);
        if (!c_ofs.has_value()) return false;
        Expr callee;
        ok = decode_expr_l3(ctx, *c_ofs, path + ".callee", depth + 1, callee) && ok;
        std::vector<Expr> args;
        if (const auto a_ofs = view.try_get_arr(obj_ofs, kL3Args); a_ofs.has_value()) {
            const uint32_t alen = view.arr_size(*a_ofs);
            for (uint32_t i = 0; i < alen; ++i) {
                const auto item_ofs = view.arr_try_get_obj(*a_ofs, i);
                Expr a;
                if (item_ofs.has_value() &&
                    decode_expr_l3(ctx, *item_ofs, path + ".args[" + std::to_string(i) + "]", depth + 1, a)) {
                    args.push_back(std::move(a));
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) return false;
        out = Expr::make_call_indirect(std::move(callee), std::move(args));
        return true;
    }

    if (kind == "condvar_new") {
        static constexpr std::array<std::string_view, 1> kKeys = {{"kind"}};
        if (!reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags)) return false;
        out = Expr::make_condvar_new();
        return true;
    }

    if (kind == "condvar_wait_timeout") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "condvar", "mutex", "timeout_ns"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto cv_ofs = view.try_get_obj(obj_ofs, kL3CondVar);
        const auto m_ofs = view.try_get_obj(obj_ofs, kL3Mutex);
        const auto t_ofs = view.try_get_obj(obj_ofs, kL3TimeoutNs);
        if (!cv_ofs.has_value() || !m_ofs.has_value() || !t_ofs.has_value()) return false;
        Expr cv, mtx, tns;
        ok = decode_expr_l3(ctx, *cv_ofs, path + ".condvar", depth + 1, cv) && ok;
        ok = decode_expr_l3(ctx, *m_ofs, path + ".mutex", depth + 1, mtx) && ok;
        ok = decode_expr_l3(ctx, *t_ofs, path + ".timeout_ns", depth + 1, tns) && ok;
        if (!ok) return false;
        out = Expr::make_condvar_wait_timeout(std::move(cv), std::move(mtx), std::move(tns));
        return true;
    }

    if (kind == "rwlock_new") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem_type", "init"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType et;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ElemType, path, et) && ok;
        const auto i_ofs = view.try_get_obj(obj_ofs, kL3Init);
        if (!i_ofs.has_value()) return false;
        Expr init_e;
        ok = decode_expr_l3(ctx, *i_ofs, path + ".init", depth + 1, init_e) && ok;
        if (!ok) return false;
        out = Expr::make_rwlock_new(std::move(et), std::move(init_e));
        return true;
    }

    if (kind == "arc_new") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem_type", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType et;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ElemType, path, et) && ok;
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        if (!v_ofs.has_value()) return false;
        Expr val_e;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, val_e) && ok;
        if (!ok) return false;
        out = Expr::make_arc_new(std::move(et), std::move(val_e));
        return true;
    }

    if (kind == "arc_clone" || kind == "arc_deref" || kind == "arc_strong_count") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "arc"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto a_ofs = view.try_get_obj(obj_ofs, kL3Arc);
        if (!a_ofs.has_value()) return false;
        Expr a;
        ok = decode_expr_l3(ctx, *a_ofs, path + ".arc", depth + 1, a) && ok;
        if (!ok) return false;
        if (kind == "arc_clone") out = Expr::make_arc_clone(std::move(a));
        else if (kind == "arc_deref") out = Expr::make_arc_deref(std::move(a));
        else out = Expr::make_arc_strong_count(std::move(a));
        return true;
    }

    if (kind == "clock_monotonic_ns") {
        static constexpr std::array<std::string_view, 1> kKeys = {{"kind"}};
        if (!reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags)) return false;
        out = Expr::make_clock_monotonic_ns();
        return true;
    }

    if (kind == "clock_realtime_ns") {
        static constexpr std::array<std::string_view, 1> kKeys = {{"kind"}};
        if (!reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags)) return false;
        out = Expr::make_clock_realtime_ns();
        return true;
    }

    if (kind == "vec_new") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "elem_type"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType et;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ElemType, path, et) && ok;
        if (!ok) return false;
        out = Expr::make_vec_new(std::move(et));
        return true;
    }

    if (kind == "vec_len" || kind == "vec_cap" || kind == "vec_pop" ||
        kind == "vec_as_slice" || kind == "vec_as_mut_slice") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "vec"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Vec);
        if (!v_ofs.has_value()) return false;
        Expr v;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".vec", depth + 1, v) && ok;
        if (!ok) return false;
        if (kind == "vec_len") out = Expr::make_vec_len(std::move(v));
        else if (kind == "vec_cap") out = Expr::make_vec_cap(std::move(v));
        else if (kind == "vec_pop") out = Expr::make_vec_pop(std::move(v));
        else if (kind == "vec_as_slice") out = Expr::make_vec_as_slice(std::move(v));
        else out = Expr::make_vec_as_mut_slice(std::move(v));
        return true;
    }

    if (kind == "vec_push") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "vec", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Vec);
        const auto x_ofs = view.try_get_obj(obj_ofs, kL3Value);
        if (!v_ofs.has_value() || !x_ofs.has_value()) return false;
        Expr v, val;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".vec", depth + 1, v) && ok;
        ok = decode_expr_l3(ctx, *x_ofs, path + ".value", depth + 1, val) && ok;
        if (!ok) return false;
        out = Expr::make_vec_push(std::move(v), std::move(val));
        return true;
    }

    if (kind == "vec_get" || kind == "vec_borrow" || kind == "vec_borrow_mut" || kind == "vec_remove") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "vec", "index"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Vec);
        const auto i_ofs = view.try_get_obj(obj_ofs, kL3Index);
        if (!v_ofs.has_value() || !i_ofs.has_value()) return false;
        Expr v, idx;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".vec", depth + 1, v) && ok;
        ok = decode_expr_l3(ctx, *i_ofs, path + ".index", depth + 1, idx) && ok;
        if (!ok) return false;
        if (kind == "vec_get") out = Expr::make_vec_get(std::move(v), std::move(idx));
        else if (kind == "vec_borrow") out = Expr::make_vec_borrow(std::move(v), std::move(idx));
        else if (kind == "vec_borrow_mut") out = Expr::make_vec_borrow_mut(std::move(v), std::move(idx));
        else out = Expr::make_vec_remove(std::move(v), std::move(idx));
        return true;
    }

    if (kind == "arc_new_with_drop") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "elem_type", "value", "drop_fn"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType et;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ElemType, path, et) && ok;
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        const auto d_ofs = view.try_get_obj(obj_ofs, kL3DropFn);
        if (!v_ofs.has_value() || !d_ofs.has_value()) return false;
        Expr val, dfn;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, val) && ok;
        ok = decode_expr_l3(ctx, *d_ofs, path + ".drop_fn", depth + 1, dfn) && ok;
        if (!ok) return false;
        out = Expr::make_arc_new_with_drop(std::move(et), std::move(val), std::move(dfn));
        return true;
    }

    if (kind == "arc_into_raw") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "arc", "tag"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string tag_s;
        ok = decode_required_string_l3(view, obj_ofs, kL3Tag, path, tag_s, diags) && ok;
        const auto a_ofs = view.try_get_obj(obj_ofs, kL3Arc);
        if (!a_ofs.has_value()) return false;
        Expr a;
        ok = decode_expr_l3(ctx, *a_ofs, path + ".arc", depth + 1, a) && ok;
        if (!ok) return false;
        out = Expr::make_arc_into_raw(std::move(a), std::move(tag_s));
        return true;
    }

    if (kind == "arc_from_raw" || kind == "arc_borrow_raw" || kind == "arc_clone_raw") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "elem_type", "raw"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType et;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ElemType, path, et) && ok;
        const auto r_ofs = view.try_get_obj(obj_ofs, kL3Raw);
        if (!r_ofs.has_value()) return false;
        Expr raw;
        ok = decode_expr_l3(ctx, *r_ofs, path + ".raw", depth + 1, raw) && ok;
        if (!ok) return false;
        if (kind == "arc_from_raw") out = Expr::make_arc_from_raw(std::move(et), std::move(raw));
        else if (kind == "arc_borrow_raw") out = Expr::make_arc_borrow_raw(std::move(et), std::move(raw));
        else out = Expr::make_arc_clone_raw(std::move(et), std::move(raw));
        return true;
    }

    if (kind == "atomic_fetch_sub") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "order", "target", "delta"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string ord_s;
        ok = decode_required_string_l3(view, obj_ofs, kL3Order, path, ord_s, diags) && ok;
        auto ord = string_to_memory_order(ord_s);
        const auto t_ofs = view.try_get_obj(obj_ofs, kL3Target);
        const auto d_ofs = view.try_get_obj(obj_ofs, kL3Delta);
        if (!ord.has_value() || !t_ofs.has_value() || !d_ofs.has_value()) return false;
        Expr tgt, delta;
        ok = decode_expr_l3(ctx, *t_ofs, path + ".target", depth + 1, tgt) && ok;
        ok = decode_expr_l3(ctx, *d_ofs, path + ".delta", depth + 1, delta) && ok;
        if (!ok) return false;
        out = Expr::make_atomic_fetch_sub(std::move(tgt), std::move(delta), *ord);
        return true;
    }

    if (kind == "atomic_swap") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "order", "target", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string ord_s;
        ok = decode_required_string_l3(view, obj_ofs, kL3Order, path, ord_s, diags) && ok;
        auto ord = string_to_memory_order(ord_s);
        const auto t_ofs = view.try_get_obj(obj_ofs, kL3Target);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        if (!ord.has_value() || !t_ofs.has_value() || !v_ofs.has_value()) return false;
        Expr tgt, val;
        ok = decode_expr_l3(ctx, *t_ofs, path + ".target", depth + 1, tgt) && ok;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, val) && ok;
        if (!ok) return false;
        out = Expr::make_atomic_swap(std::move(tgt), std::move(val), *ord);
        return true;
    }

    if (kind == "handle_null") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "tag"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string tag_s;
        ok = decode_required_string_l3(view, obj_ofs, kL3Tag, path, tag_s, diags) && ok;
        if (!ok) return false;
        out = Expr::make_handle_null(std::move(tag_s));
        return true;
    }

    if (kind == "handle_is_null") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "operand"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto o_ofs = view.try_get_obj(obj_ofs, kL3Operand);
        if (!o_ofs.has_value()) return false;
        Expr op;
        ok = decode_expr_l3(ctx, *o_ofs, path + ".operand", depth + 1, op) && ok;
        if (!ok) return false;
        out = Expr::make_handle_is_null(std::move(op));
        return true;
    }

    if (kind == "raw_ptr_as_slice" || kind == "raw_ptr_as_mut_slice") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "ptr", "len"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto p_ofs = view.try_get_obj(obj_ofs, kL3Ptr);
        const auto l_ofs = view.try_get_obj(obj_ofs, kL3Len);
        if (!p_ofs.has_value() || !l_ofs.has_value()) return false;
        Expr p, l;
        ok = decode_expr_l3(ctx, *p_ofs, path + ".ptr", depth + 1, p) && ok;
        ok = decode_expr_l3(ctx, *l_ofs, path + ".len", depth + 1, l) && ok;
        if (!ok) return false;
        out = (kind == "raw_ptr_as_slice")
                  ? Expr::make_raw_ptr_as_slice(std::move(p), std::move(l))
                  : Expr::make_raw_ptr_as_mut_slice(std::move(p), std::move(l));
        return true;
    }

    if (kind == "slice_as_raw_ptr") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "slice"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto s_ofs = view.try_get_obj(obj_ofs, kL3Slice);
        if (!s_ofs.has_value()) return false;
        Expr s;
        ok = decode_expr_l3(ctx, *s_ofs, path + ".slice", depth + 1, s) && ok;
        if (!ok) return false;
        out = Expr::make_slice_as_raw_ptr(std::move(s));
        return true;
    }

    if (kind == "os_errno_get" || kind == "cpu_count") {
        static constexpr std::array<std::string_view, 1> kKeys = {{"kind"}};
        if (!reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags)) return false;
        out = (kind == "os_errno_get") ? Expr::make_os_errno_get() : Expr::make_cpu_count();
        return true;
    }

    if (kind == "aligned_alloc_bytes") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "align", "size"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto a_ofs = view.try_get_obj(obj_ofs, kL3Align);
        const auto s_ofs = view.try_get_obj(obj_ofs, kL3Size);
        if (!a_ofs.has_value() || !s_ofs.has_value()) return false;
        Expr al, sz;
        ok = decode_expr_l3(ctx, *a_ofs, path + ".align", depth + 1, al) && ok;
        ok = decode_expr_l3(ctx, *s_ofs, path + ".size", depth + 1, sz) && ok;
        if (!ok) return false;
        out = Expr::make_aligned_alloc_bytes(std::move(al), std::move(sz));
        return true;
    }

    if (kind == "strz_as_slice") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "operand"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto o_ofs = view.try_get_obj(obj_ofs, kL3Operand);
        if (!o_ofs.has_value()) return false;
        Expr op;
        ok = decode_expr_l3(ctx, *o_ofs, path + ".operand", depth + 1, op) && ok;
        if (!ok) return false;
        out = Expr::make_strz_as_slice(std::move(op));
        return true;
    }

    if (kind == "slice_cmp" || kind == "slice_eq") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "a", "b"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto a_ofs = view.try_get_obj(obj_ofs, kL3A);
        const auto b_ofs = view.try_get_obj(obj_ofs, kL3B);
        if (!a_ofs.has_value() || !b_ofs.has_value()) return false;
        Expr a, b;
        ok = decode_expr_l3(ctx, *a_ofs, path + ".a", depth + 1, a) && ok;
        ok = decode_expr_l3(ctx, *b_ofs, path + ".b", depth + 1, b) && ok;
        if (!ok) return false;
        out = (kind == "slice_cmp") ? Expr::make_slice_cmp(std::move(a), std::move(b))
                                    : Expr::make_slice_eq(std::move(a), std::move(b));
        return true;
    }

    if (kind == "slice_find_byte") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "slice", "needle"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto s_ofs = view.try_get_obj(obj_ofs, kL3Slice);
        const auto n_ofs = view.try_get_obj(obj_ofs, kL3Needle);
        if (!s_ofs.has_value() || !n_ofs.has_value()) return false;
        Expr s, n;
        ok = decode_expr_l3(ctx, *s_ofs, path + ".slice", depth + 1, s) && ok;
        ok = decode_expr_l3(ctx, *n_ofs, path + ".needle", depth + 1, n) && ok;
        if (!ok) return false;
        out = Expr::make_slice_find_byte(std::move(s), std::move(n));
        return true;
    }

    if (kind == "vec_reserve") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "vec", "additional"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Vec);
        const auto a_ofs = view.try_get_obj(obj_ofs, kL3Additional);
        if (!v_ofs.has_value() || !a_ofs.has_value()) return false;
        Expr v, a;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".vec", depth + 1, v) && ok;
        ok = decode_expr_l3(ctx, *a_ofs, path + ".additional", depth + 1, a) && ok;
        if (!ok) return false;
        out = Expr::make_vec_reserve(std::move(v), std::move(a));
        return true;
    }

    if (kind == "vec_extend_slice") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "vec", "src"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Vec);
        const auto s_ofs = view.try_get_obj(obj_ofs, kL3Src);
        if (!v_ofs.has_value() || !s_ofs.has_value()) return false;
        Expr v, s;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".vec", depth + 1, v) && ok;
        ok = decode_expr_l3(ctx, *s_ofs, path + ".src", depth + 1, s) && ok;
        if (!ok) return false;
        out = Expr::make_vec_extend_slice(std::move(v), std::move(s));
        return true;
    }

    if (kind == "slice_load_be") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "target_type", "slice", "offset"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType tt;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3TargetType, path, tt) && ok;
        const auto s_ofs = view.try_get_obj(obj_ofs, kL3Slice);
        const auto o_ofs = view.try_get_obj(obj_ofs, kL3Offset);
        if (!s_ofs.has_value() || !o_ofs.has_value()) return false;
        Expr s, ofs;
        ok = decode_expr_l3(ctx, *s_ofs, path + ".slice", depth + 1, s) && ok;
        ok = decode_expr_l3(ctx, *o_ofs, path + ".offset", depth + 1, ofs) && ok;
        if (!ok) return false;
        out = Expr::make_slice_load_be(std::move(tt), std::move(s), std::move(ofs));
        return true;
    }

    if (kind == "slice_load_u16") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "big_endian", "slice", "offset"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto be = view.try_get_bool(obj_ofs, kL3BigEndian);
        const auto s_ofs = view.try_get_obj(obj_ofs, kL3Slice);
        const auto o_ofs = view.try_get_obj(obj_ofs, kL3Offset);
        if (!be.has_value() || !s_ofs.has_value() || !o_ofs.has_value()) return false;
        Expr s, ofs;
        ok = decode_expr_l3(ctx, *s_ofs, path + ".slice", depth + 1, s) && ok;
        ok = decode_expr_l3(ctx, *o_ofs, path + ".offset", depth + 1, ofs) && ok;
        if (!ok) return false;
        out = Expr::make_slice_load_u16(*be, std::move(s), std::move(ofs));
        return true;
    }

    if (kind == "var_addr_mut") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "var_name"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string vname;
        ok = decode_required_string_l3(view, obj_ofs, kL3VarName, path, vname, diags) && ok;
        if (!ok) return false;
        out = Expr::make_var_addr_mut(std::move(vname));
        return true;
    }

    if (kind == "raw_ptr_offset") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "ptr", "byte_offset"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto p_ofs = view.try_get_obj(obj_ofs, kL3Ptr);
        const auto o_ofs = view.try_get_obj(obj_ofs, kL3ByteOffset);
        if (!p_ofs.has_value() || !o_ofs.has_value()) return false;
        Expr p, ofs;
        ok = decode_expr_l3(ctx, *p_ofs, path + ".ptr", depth + 1, p) && ok;
        ok = decode_expr_l3(ctx, *o_ofs, path + ".byte_offset", depth + 1, ofs) && ok;
        if (!ok) return false;
        out = Expr::make_raw_ptr_offset(std::move(p), std::move(ofs));
        return true;
    }

    if (kind == "raw_ptr_load_ptr") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "ptr"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto p_ofs = view.try_get_obj(obj_ofs, kL3Ptr);
        if (!p_ofs.has_value()) return false;
        Expr p;
        ok = decode_expr_l3(ctx, *p_ofs, path + ".ptr", depth + 1, p) && ok;
        if (!ok) return false;
        out = Expr::make_raw_ptr_load_ptr(std::move(p));
        return true;
    }

    if (kind == "raw_ptr_load_scalar") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "value_type", "ptr"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto p_ofs = view.try_get_obj(obj_ofs, kL3Ptr);
        if (!p_ofs.has_value()) return false;
        TelosType vt;
        Expr p;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ValueType, path, vt) && ok;
        ok = decode_expr_l3(ctx, *p_ofs, path + ".ptr", depth + 1, p) && ok;
        if (!ok) return false;
        out = Expr::make_raw_ptr_load_scalar(std::move(vt), std::move(p));
        return true;
    }

    if (kind == "sizeof_type") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "target_type"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType tt;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3TargetType, path, tt) && ok;
        if (!ok) return false;
        out = Expr::make_sizeof_type(std::move(tt));
        return true;
    }

    diags.push_back(make_diag(
        ErrorCode::UnknownOp, "UnknownExprKind", path + ".kind",
        "Unknown expression kind '" + kind + "'", "valid Expr kind", kind, kExprKindVocab));
    return false;
}

bool decode_stmt_l3(Lite3DecodeCtx& ctx,
                    size_t obj_ofs,
                    const std::string& path,
                    uint32_t depth,
                    Stmt& out) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    if (!ctx.consume_node(path)) {
        return false;
    }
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

    std::string kind;
    if (!decode_required_string_l3(view, obj_ofs, kL3Kind, path, kind, diags)) {
        return false;
    }

    if (kind == "let") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "name", "type", "init"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        Stmt::Let stmt;
        ok = decode_required_string_l3(view, obj_ofs, kL3Name, path, stmt.name, diags) && ok;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3Type, path, stmt.type) && ok;
        const lite3cpp::Type init_t = view.get_type_noexcept(obj_ofs, kL3Init);
        if (init_t != lite3cpp::Type::Invalid && init_t != lite3cpp::Type::Null) {
            const auto init_ofs = view.try_get_obj(obj_ofs, kL3Init);
            if (!init_ofs.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".init",
                    "let 'init' must be an Expr object", "object",
                    std::string(l3_type_name(init_t))));
                ok = false;
            } else {
                Expr init_expr;
                if (decode_expr_l3(ctx, *init_ofs, path + ".init", depth + 1, init_expr)) {
                    stmt.init = std::move(init_expr);
                } else {
                    ok = false;
                }
            }
        }
        if (!ok) {
            return false;
        }
        out = Stmt(std::move(stmt));
        return true;
    }

    if (kind == "assign") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "name", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string name;
        ok = decode_required_string_l3(view, obj_ofs, kL3Name, path, name, diags) && ok;
        const auto val_ofs = view.try_get_obj(obj_ofs, kL3Value);
        Expr val;
        if (!val_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "assign statement requires object 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *val_ofs, path + ".value", depth + 1, val) && ok;
        }
        if (!ok) {
            return false;
        }
        out = Stmt(Stmt::Assign{std::move(name), std::move(val)});
        return true;
    }

    if (kind == "if") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "cond", "then_body", "else_body"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        Stmt::If stmt;
        const auto cond_ofs = view.try_get_obj(obj_ofs, kL3Cond);
        if (!cond_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".cond",
                "if statement requires object 'cond'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *cond_ofs, path + ".cond", depth + 1, stmt.cond) && ok;
        }

        const auto then_ofs = view.try_get_arr(obj_ofs, kL3ThenBody);
        if (!then_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".then_body",
                "if statement requires array 'then_body'", "array<Stmt>"));
            ok = false;
        } else {
            const uint32_t count = view.arr_size(*then_ofs);
            if (count > ctx.max_obj_array_elems) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", path + ".then_body",
                    "Corrupted Lite3 'then_body' array length"));
                ok = false;
            } else {
                stmt.then_body.reserve(std::min<size_t>(count, 64));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) {
                        return false;
                    }
                    const std::string spath = path + ".then_body[" + std::to_string(i) + "]";
                    const auto elem_ofs = view.arr_try_get_obj(*then_ofs, i);
                    if (!elem_ofs.has_value()) {
                        diags.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", spath,
                            "Statement must be an object", "object"));
                        ok = false;
                        continue;
                    }
                    Stmt s;
                    if (decode_stmt_l3(ctx, *elem_ofs, spath, depth + 1, s)) {
                        stmt.then_body.push_back(std::move(s));
                    } else {
                        ok = false;
                    }
                }
            }
        }

        const lite3cpp::Type else_t = view.get_type_noexcept(obj_ofs, kL3ElseBody);
        if (else_t != lite3cpp::Type::Invalid && else_t != lite3cpp::Type::Null) {
            const auto else_ofs = view.try_get_arr(obj_ofs, kL3ElseBody);
            if (!else_ofs.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".else_body",
                    "if 'else_body' must be an array", "array<Stmt>",
                    std::string(l3_type_name(else_t))));
                ok = false;
            } else {
                const uint32_t count = view.arr_size(*else_ofs);
                if (count > ctx.max_obj_array_elems) {
                    diags.push_back(make_diag(
                        ErrorCode::WireDecodeError, "MalformedLite3", path + ".else_body",
                        "Corrupted Lite3 'else_body' array length"));
                    ok = false;
                } else {
                    stmt.else_body.reserve(std::min<size_t>(count, 64));
                    for (uint32_t i = 0; i < count; ++i) {
                        if (ctx.diag_limit_reached()) {
                            return false;
                        }
                        const std::string spath = path + ".else_body[" + std::to_string(i) + "]";
                        const auto elem_ofs = view.arr_try_get_obj(*else_ofs, i);
                        if (!elem_ofs.has_value()) {
                            diags.push_back(make_diag(
                                ErrorCode::AttrTypeMismatch, "TypeMismatch", spath,
                                "Statement must be an object", "object"));
                            ok = false;
                            continue;
                        }
                        Stmt s;
                        if (decode_stmt_l3(ctx, *elem_ofs, spath, depth + 1, s)) {
                            stmt.else_body.push_back(std::move(s));
                        } else {
                            ok = false;
                        }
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

    if (kind == "while") {
        static constexpr std::array<std::string_view, 5> kKeys = {
            {"kind", "cond", "invariants", "decreases", "body"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        Stmt::While stmt;

        const auto cond_ofs = view.try_get_obj(obj_ofs, kL3Cond);
        if (!cond_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".cond",
                "while statement requires object 'cond'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *cond_ofs, path + ".cond", depth + 1, stmt.cond) && ok;
        }

        const lite3cpp::Type inv_t = view.get_type_noexcept(obj_ofs, kL3Invariants);
        if (inv_t != lite3cpp::Type::Invalid && inv_t != lite3cpp::Type::Null) {
            const auto inv_ofs = view.try_get_arr(obj_ofs, kL3Invariants);
            if (!inv_ofs.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".invariants",
                    "while 'invariants' must be an array", "array<Expr>",
                    std::string(l3_type_name(inv_t))));
                ok = false;
            } else {
                const uint32_t count = view.arr_size(*inv_ofs);
                if (count > ctx.max_obj_array_elems) {
                    diags.push_back(make_diag(
                        ErrorCode::WireDecodeError, "MalformedLite3", path + ".invariants",
                        "Corrupted Lite3 'invariants' array length"));
                    ok = false;
                } else {
                    stmt.invariants.reserve(std::min<size_t>(count, 64));
                    for (uint32_t i = 0; i < count; ++i) {
                        if (ctx.diag_limit_reached()) {
                            return false;
                        }
                        const std::string ipath = path + ".invariants[" + std::to_string(i) + "]";
                        const auto elem_ofs = view.arr_try_get_obj(*inv_ofs, i);
                        if (!elem_ofs.has_value()) {
                            diags.push_back(make_diag(
                                ErrorCode::AttrTypeMismatch, "TypeMismatch", ipath,
                                "Expression must be an object", "object"));
                            ok = false;
                            continue;
                        }
                        Expr inv;
                        if (decode_expr_l3(ctx, *elem_ofs, ipath, depth + 1, inv)) {
                            stmt.invariants.push_back(std::move(inv));
                        } else {
                            ok = false;
                        }
                    }
                }
            }
        }

        const lite3cpp::Type dec_t = view.get_type_noexcept(obj_ofs, kL3Decreases);
        if (dec_t != lite3cpp::Type::Invalid && dec_t != lite3cpp::Type::Null) {
            const auto dec_ofs = view.try_get_obj(obj_ofs, kL3Decreases);
            if (!dec_ofs.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".decreases",
                    "while 'decreases' must be an Expr object", "object",
                    std::string(l3_type_name(dec_t))));
                ok = false;
            } else {
                Expr dec;
                if (decode_expr_l3(ctx, *dec_ofs, path + ".decreases", depth + 1, dec)) {
                    stmt.decreases = std::move(dec);
                } else {
                    ok = false;
                }
            }
        }

        const auto body_ofs = view.try_get_arr(obj_ofs, kL3Body);
        if (!body_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".body",
                "while statement requires array 'body'", "array<Stmt>"));
            ok = false;
        } else {
            const uint32_t count = view.arr_size(*body_ofs);
            if (count > ctx.max_obj_array_elems) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", path + ".body",
                    "Corrupted Lite3 'body' array length"));
                ok = false;
            } else {
                stmt.body.reserve(std::min<size_t>(count, 64));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) {
                        return false;
                    }
                    const std::string spath = path + ".body[" + std::to_string(i) + "]";
                    const auto elem_ofs = view.arr_try_get_obj(*body_ofs, i);
                    if (!elem_ofs.has_value()) {
                        diags.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", spath,
                            "Statement must be an object", "object"));
                        ok = false;
                        continue;
                    }
                    Stmt s;
                    if (decode_stmt_l3(ctx, *elem_ofs, spath, depth + 1, s)) {
                        stmt.body.push_back(std::move(s));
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

    if (kind == "return") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        Stmt::Return stmt;
        const lite3cpp::Type val_t = view.get_type_noexcept(obj_ofs, kL3Value);
        if (val_t != lite3cpp::Type::Invalid && val_t != lite3cpp::Type::Null) {
            const auto val_ofs = view.try_get_obj(obj_ofs, kL3Value);
            if (!val_ofs.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".value",
                    "return 'value' must be an Expr object", "object",
                    std::string(l3_type_name(val_t))));
                return false;
            }
            Expr val;
            if (!decode_expr_l3(ctx, *val_ofs, path + ".value", depth + 1, val)) {
                return false;
            }
            stmt.value = std::move(val);
        }
        out = Stmt(std::move(stmt));
        return ok;
    }

    if (kind == "expr") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "expr"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto expr_ofs = view.try_get_obj(obj_ofs, kL3Expr);
        if (!expr_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".expr",
                "expr statement requires object 'expr'", "Expr"));
            return false;
        }
        Expr expr;
        if (!decode_expr_l3(ctx, *expr_ofs, path + ".expr", depth + 1, expr)) {
            return false;
        }
        out = Stmt(Stmt::ExprStmt{std::move(expr)});
        return ok;
    }

    if (kind == "field_set") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "var_name", "field_name", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string var_name;
        std::string field_name;
        ok = decode_required_string_l3(view, obj_ofs, kL3VarName, path, var_name, diags) && ok;
        ok = decode_required_string_l3(view, obj_ofs, kL3FieldName, path, field_name, diags) && ok;
        const auto val_ofs = view.try_get_obj(obj_ofs, kL3Value);
        Expr val;
        if (!val_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "field_set statement requires object 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *val_ofs, path + ".value", depth + 1, val) && ok;
        }
        if (!ok) return false;
        out = Stmt::make_field_set(std::move(var_name), std::move(field_name), std::move(val));
        return true;
    }

    if (kind == "deref_assign") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "var_name", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string var_name;
        ok = decode_required_string_l3(view, obj_ofs, kL3VarName, path, var_name, diags) && ok;
        const auto val_ofs = view.try_get_obj(obj_ofs, kL3Value);
        Expr val;
        if (!val_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "deref_assign statement requires object 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *val_ofs, path + ".value", depth + 1, val) && ok;
        }
        if (!ok) return false;
        out = Stmt::make_deref_assign(std::move(var_name), std::move(val));
        return true;
    }

    if (kind == "match") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "scrutinee", "arms"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        Stmt::Match stmt;
        const auto sc_ofs = view.try_get_obj(obj_ofs, kL3Scrutinee);
        if (!sc_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".scrutinee",
                "match statement requires object 'scrutinee'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *sc_ofs, path + ".scrutinee", depth + 1, stmt.scrutinee) && ok;
        }
        const auto arms_ofs = view.try_get_arr(obj_ofs, kL3Arms);
        if (!arms_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".arms",
                "match statement requires array 'arms'", "array<MatchArm>"));
            ok = false;
        } else {
            const uint32_t count = view.arr_size(*arms_ofs);
            if (count > ctx.max_obj_array_elems) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", path + ".arms",
                    "Corrupted Lite3 'arms' array length"));
                ok = false;
            } else {
                static constexpr std::array<std::string_view, 3> kArmKeys = {
                    {"variant_name", "bind_name", "body"}};
                stmt.arms.reserve(std::min<size_t>(count, 64));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) return false;
                    const std::string apath = path + ".arms[" + std::to_string(i) + "]";
                    if (!ctx.consume_node(apath)) return false;
                    const auto a_ofs = view.arr_try_get_obj(*arms_ofs, i);
                    if (!a_ofs.has_value()) {
                        diags.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", apath,
                            "MatchArm must be an object", "object"));
                        ok = false;
                        continue;
                    }
                    bool a_ok = reject_unknown_keys_l3(view, *a_ofs, kArmKeys, apath, diags);
                    MatchArm arm;
                    a_ok = decode_required_string_l3(view, *a_ofs, kL3VariantName, apath, arm.variant_name, diags) && a_ok;
                    const lite3cpp::Type bt = view.get_type_noexcept(*a_ofs, kL3BindName);
                    if (bt != lite3cpp::Type::Invalid && bt != lite3cpp::Type::Null) {
                        std::string bname;
                        if (decode_required_string_l3(view, *a_ofs, kL3BindName, apath, bname, diags)) {
                            arm.bind_name = std::move(bname);
                        } else {
                            a_ok = false;
                        }
                    }
                    const auto b_ofs = view.try_get_arr(*a_ofs, kL3Body);
                    if (!b_ofs.has_value()) {
                        diags.push_back(make_diag(
                            ErrorCode::MissingRequiredAttr, "MissingField", apath + ".body",
                            "MatchArm requires array 'body'", "array<Stmt>"));
                        a_ok = false;
                    } else {
                        const uint32_t bcount = view.arr_size(*b_ofs);
                        if (bcount > ctx.max_obj_array_elems) {
                            diags.push_back(make_diag(
                                ErrorCode::WireDecodeError, "MalformedLite3", apath + ".body",
                                "Corrupted Lite3 arm 'body' array length"));
                            a_ok = false;
                        } else {
                            arm.body.reserve(std::min<size_t>(bcount, 64));
                            for (uint32_t k = 0; k < bcount; ++k) {
                                if (ctx.diag_limit_reached()) return false;
                                const std::string spath = apath + ".body[" + std::to_string(k) + "]";
                                const auto s_ofs = view.arr_try_get_obj(*b_ofs, k);
                                if (!s_ofs.has_value()) {
                                    diags.push_back(make_diag(
                                        ErrorCode::AttrTypeMismatch, "TypeMismatch", spath,
                                        "Statement must be an object", "object"));
                                    a_ok = false;
                                    continue;
                                }
                                Stmt s;
                                if (decode_stmt_l3(ctx, *s_ofs, spath, depth + 1, s)) {
                                    arm.body.push_back(std::move(s));
                                } else {
                                    a_ok = false;
                                }
                            }
                        }
                    }
                    if (a_ok) {
                        stmt.arms.push_back(std::move(arm));
                    } else {
                        ok = false;
                    }
                }
            }
        }
        if (!ok) return false;
        out = Stmt(std::move(stmt));
        return true;
    }

    if (kind == "slice_set") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "var_name", "index", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string var_name;
        ok = decode_required_string_l3(view, obj_ofs, kL3VarName, path, var_name, diags) && ok;
        const auto i_ofs = view.try_get_obj(obj_ofs, kL3Index);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        Expr idx;
        Expr val;
        if (!i_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".index",
                "slice_set requires object 'index'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *i_ofs, path + ".index", depth + 1, idx) && ok;
        }
        if (!v_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "slice_set requires object 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, val) && ok;
        }
        if (!ok) return false;
        out = Stmt::make_slice_set(std::move(var_name), std::move(idx), std::move(val));
        return true;
    }

    if (kind == "slice_store_le") {
        static constexpr std::array<std::string_view, 5> kKeys = {
            {"kind", "value_type", "var_name", "offset", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType val_t;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ValueType, path, val_t) && ok;
        std::string var_name;
        ok = decode_required_string_l3(view, obj_ofs, kL3VarName, path, var_name, diags) && ok;
        const auto o_ofs = view.try_get_obj(obj_ofs, kL3Offset);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        Expr ofs;
        Expr val;
        if (!o_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".offset",
                "slice_store_le requires object 'offset'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *o_ofs, path + ".offset", depth + 1, ofs) && ok;
        }
        if (!v_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "slice_store_le requires object 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, val) && ok;
        }
        if (!ok) return false;
        out = Stmt::make_slice_store_le(
            std::move(val_t), std::move(var_name), std::move(ofs), std::move(val));
        return true;
    }

    if (kind == "slice_copy") {
        static constexpr std::array<std::string_view, 6> kKeys = {
            {"kind", "dst", "dst_ofs", "src", "src_ofs", "len"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        Expr dst, dst_ofs, src, src_ofs, len;
        auto decode_req_l3 = [&](lite3cpp::HashedKey hk, const char* field, Expr& target) {
            const auto o = view.try_get_obj(obj_ofs, hk);
            if (!o.has_value()) {
                diags.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr, "MissingField", path + "." + field,
                    std::string("slice_copy requires object '") + field + "'", "Expr"));
                ok = false;
            } else {
                ok = decode_expr_l3(ctx, *o, path + "." + field, depth + 1, target) && ok;
            }
        };
        decode_req_l3(kL3Dst, "dst", dst);
        decode_req_l3(kL3DstOfs, "dst_ofs", dst_ofs);
        decode_req_l3(kL3Src, "src", src);
        decode_req_l3(kL3SrcOfs, "src_ofs", src_ofs);
        decode_req_l3(kL3Len, "len", len);
        if (!ok) return false;
        out = Stmt::make_slice_copy(
            std::move(dst), std::move(dst_ofs), std::move(src), std::move(src_ofs), std::move(len));
        return true;
    }

    if (kind == "atomic_store") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "target", "value", "order"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        MemoryOrder ord = MemoryOrder::SeqCst;
        ok = decode_memory_order_l3(view, obj_ofs, kL3Order, path, ord, diags) && ok;
        const auto t_ofs = view.try_get_obj(obj_ofs, kL3Target);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        Expr tgt;
        Expr val;
        if (!t_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".target",
                "atomic_store requires object 'target'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *t_ofs, path + ".target", depth + 1, tgt) && ok;
        }
        if (!v_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".value",
                "atomic_store requires object 'value'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, val) && ok;
        }
        if (!ok) return false;
        out = Stmt::make_atomic_store(std::move(tgt), std::move(val), ord);
        return true;
    }

    if (kind == "arena_reset") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "var_name"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string var_name;
        ok = decode_required_string_l3(view, obj_ofs, kL3VarName, path, var_name, diags) && ok;
        if (!ok) return false;
        out = Stmt::make_arena_reset(std::move(var_name));
        return true;
    }

    if (kind == "condvar_wait") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "condvar", "mutex"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto cv_ofs = view.try_get_obj(obj_ofs, kL3CondVar);
        const auto m_ofs = view.try_get_obj(obj_ofs, kL3Mutex);
        if (!cv_ofs.has_value() || !m_ofs.has_value()) return false;
        Expr cv, mtx;
        ok = decode_expr_l3(ctx, *cv_ofs, path + ".condvar", depth + 1, cv) && ok;
        ok = decode_expr_l3(ctx, *m_ofs, path + ".mutex", depth + 1, mtx) && ok;
        if (!ok) return false;
        out = Stmt::make_condvar_wait(std::move(cv), std::move(mtx));
        return true;
    }

    if (kind == "condvar_notify_one" || kind == "condvar_notify_all") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "condvar"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto cv_ofs = view.try_get_obj(obj_ofs, kL3CondVar);
        if (!cv_ofs.has_value()) return false;
        Expr cv;
        ok = decode_expr_l3(ctx, *cv_ofs, path + ".condvar", depth + 1, cv) && ok;
        if (!ok) return false;
        out = Stmt::make_condvar_notify(std::move(cv), kind == "condvar_notify_all");
        return true;
    }

    if (kind == "with_read_lock" || kind == "with_write_lock") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "rwlock_expr", "guard_name", "body"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string guard_name;
        ok = decode_required_string_l3(view, obj_ofs, kL3GuardName, path, guard_name, diags) && ok;
        const auto r_ofs = view.try_get_obj(obj_ofs, kL3RwLockExpr);
        if (!r_ofs.has_value()) return false;
        Expr rw_expr;
        ok = decode_expr_l3(ctx, *r_ofs, path + ".rwlock_expr", depth + 1, rw_expr) && ok;
        std::vector<Stmt> body;
        const auto b_ofs = view.try_get_arr(obj_ofs, kL3Body);
        if (!b_ofs.has_value()) return false;
        const uint32_t blen = view.arr_size(*b_ofs);
        for (uint32_t i = 0; i < blen; ++i) {
            const auto s_ofs = view.arr_try_get_obj(*b_ofs, i);
            Stmt s;
            if (s_ofs.has_value() &&
                decode_stmt_l3(ctx, *s_ofs, path + ".body[" + std::to_string(i) + "]", depth + 1, s)) {
                body.push_back(std::move(s));
            } else {
                ok = false;
            }
        }
        if (!ok) return false;
        out = (kind == "with_read_lock")
                  ? Stmt::make_with_read_lock(std::move(rw_expr), std::move(guard_name), std::move(body))
                  : Stmt::make_with_write_lock(std::move(rw_expr), std::move(guard_name), std::move(body));
        return true;
    }

    if (kind == "vec_set") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "vec", "index", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Vec);
        const auto i_ofs = view.try_get_obj(obj_ofs, kL3Index);
        const auto x_ofs = view.try_get_obj(obj_ofs, kL3Value);
        if (!v_ofs.has_value() || !i_ofs.has_value() || !x_ofs.has_value()) return false;
        Expr v, idx, val;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".vec", depth + 1, v) && ok;
        ok = decode_expr_l3(ctx, *i_ofs, path + ".index", depth + 1, idx) && ok;
        ok = decode_expr_l3(ctx, *x_ofs, path + ".value", depth + 1, val) && ok;
        if (!ok) return false;
        out = Stmt::make_vec_set(std::move(v), std::move(idx), std::move(val));
        return true;
    }

    if (kind == "vec_clear") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "vec"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Vec);
        if (!v_ofs.has_value()) return false;
        Expr v;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".vec", depth + 1, v) && ok;
        if (!ok) return false;
        out = Stmt::make_vec_clear(std::move(v));
        return true;
    }

    if (kind == "os_errno_set") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        if (!v_ofs.has_value()) return false;
        Expr val;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, val) && ok;
        if (!ok) return false;
        out = Stmt::make_os_errno_set(std::move(val));
        return true;
    }

    if (kind == "thread_yield") {
        static constexpr std::array<std::string_view, 1> kKeys = {{"kind"}};
        if (!reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags)) return false;
        out = Stmt::make_thread_yield();
        return true;
    }

    if (kind == "aligned_free_bytes") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "ptr"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto p_ofs = view.try_get_obj(obj_ofs, kL3Ptr);
        if (!p_ofs.has_value()) return false;
        Expr p;
        ok = decode_expr_l3(ctx, *p_ofs, path + ".ptr", depth + 1, p) && ok;
        if (!ok) return false;
        out = Stmt::make_aligned_free_bytes(std::move(p));
        return true;
    }

    if (kind == "slice_fill") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "dst", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto d_ofs = view.try_get_obj(obj_ofs, kL3Dst);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        if (!d_ofs.has_value() || !v_ofs.has_value()) return false;
        Expr d, v;
        ok = decode_expr_l3(ctx, *d_ofs, path + ".dst", depth + 1, d) && ok;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, v) && ok;
        if (!ok) return false;
        out = Stmt::make_slice_fill(std::move(d), std::move(v));
        return true;
    }

    if (kind == "vec_truncate") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "vec", "new_len"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Vec);
        const auto n_ofs = view.try_get_obj(obj_ofs, kL3NewLen);
        if (!v_ofs.has_value() || !n_ofs.has_value()) return false;
        Expr v, n;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".vec", depth + 1, v) && ok;
        ok = decode_expr_l3(ctx, *n_ofs, path + ".new_len", depth + 1, n) && ok;
        if (!ok) return false;
        out = Stmt::make_vec_truncate(std::move(v), std::move(n));
        return true;
    }

    if (kind == "slice_store_be") {
        static constexpr std::array<std::string_view, 5> kKeys = {
            {"kind", "value_type", "var_name", "offset", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        TelosType vt;
        std::string vname;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ValueType, path, vt) && ok;
        ok = decode_required_string_l3(view, obj_ofs, kL3VarName, path, vname, diags) && ok;
        const auto o_ofs = view.try_get_obj(obj_ofs, kL3Offset);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        if (!o_ofs.has_value() || !v_ofs.has_value()) return false;
        Expr ofs, val;
        ok = decode_expr_l3(ctx, *o_ofs, path + ".offset", depth + 1, ofs) && ok;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, val) && ok;
        if (!ok) return false;
        out = Stmt::make_slice_store_be(std::move(vt), std::move(vname), std::move(ofs), std::move(val));
        return true;
    }

    if (kind == "slice_store_u16") {
        static constexpr std::array<std::string_view, 5> kKeys = {
            {"kind", "big_endian", "var_name", "offset", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto be = view.try_get_bool(obj_ofs, kL3BigEndian);
        std::string vname;
        ok = decode_required_string_l3(view, obj_ofs, kL3VarName, path, vname, diags) && ok;
        const auto o_ofs = view.try_get_obj(obj_ofs, kL3Offset);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        if (!be.has_value() || !o_ofs.has_value() || !v_ofs.has_value()) return false;
        Expr ofs, val;
        ok = decode_expr_l3(ctx, *o_ofs, path + ".offset", depth + 1, ofs) && ok;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, val) && ok;
        if (!ok) return false;
        out = Stmt::make_slice_store_u16(*be, std::move(vname), std::move(ofs), std::move(val));
        return true;
    }

    if (kind == "thread_sleep_ns") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "ns"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto n_ofs = view.try_get_obj(obj_ofs, kL3Ns);
        if (!n_ofs.has_value()) return false;
        Expr ns;
        ok = decode_expr_l3(ctx, *n_ofs, path + ".ns", depth + 1, ns) && ok;
        if (!ok) return false;
        out = Stmt::make_thread_sleep_ns(std::move(ns));
        return true;
    }

    if (kind == "raw_ptr_store_ptr") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "ptr", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto p_ofs = view.try_get_obj(obj_ofs, kL3Ptr);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        if (!p_ofs.has_value() || !v_ofs.has_value()) return false;
        Expr p, v;
        ok = decode_expr_l3(ctx, *p_ofs, path + ".ptr", depth + 1, p) && ok;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, v) && ok;
        if (!ok) return false;
        out = Stmt::make_raw_ptr_store_ptr(std::move(p), std::move(v));
        return true;
    }

    if (kind == "raw_ptr_store_scalar") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "value_type", "ptr", "value"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        const auto p_ofs = view.try_get_obj(obj_ofs, kL3Ptr);
        const auto v_ofs = view.try_get_obj(obj_ofs, kL3Value);
        if (!p_ofs.has_value() || !v_ofs.has_value()) return false;
        TelosType vt;
        Expr p, v;
        ok = decode_type_field_l3(ctx, obj_ofs, kL3ValueType, path, vt) && ok;
        ok = decode_expr_l3(ctx, *p_ofs, path + ".ptr", depth + 1, p) && ok;
        ok = decode_expr_l3(ctx, *v_ofs, path + ".value", depth + 1, v) && ok;
        if (!ok) return false;
        out = Stmt::make_raw_ptr_store_scalar(std::move(vt), std::move(p), std::move(v));
        return true;
    }

    if (kind == "with_lock") {
        static constexpr std::array<std::string_view, 4> kKeys = {
            {"kind", "mutex_expr", "guard_name", "body"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string guard_name;
        ok = decode_required_string_l3(view, obj_ofs, kL3GuardName, path, guard_name, diags) && ok;
        const auto m_ofs = view.try_get_obj(obj_ofs, kL3MutexExpr);
        Expr mtx_expr;
        if (!m_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".mutex_expr",
                "with_lock requires object 'mutex_expr'", "Expr"));
            ok = false;
        } else {
            ok = decode_expr_l3(ctx, *m_ofs, path + ".mutex_expr", depth + 1, mtx_expr) && ok;
        }
        std::vector<Stmt> body;
        const auto b_ofs = view.try_get_arr(obj_ofs, kL3Body);
        if (!b_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", path + ".body",
                "with_lock requires array 'body'", "array<Stmt>"));
            ok = false;
        } else {
            const uint32_t count = view.arr_size(*b_ofs);
            if (count > ctx.max_obj_array_elems) {
                diags.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", path + ".body",
                    "Corrupted Lite3 'body' array length"));
                ok = false;
            } else {
                body.reserve(std::min<size_t>(count, 64));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) return false;
                    const std::string spath = path + ".body[" + std::to_string(i) + "]";
                    const auto elem_ofs = view.arr_try_get_obj(*b_ofs, i);
                    if (!elem_ofs.has_value()) {
                        diags.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", spath,
                            "Statement must be an object", "object"));
                        ok = false;
                        continue;
                    }
                    Stmt s;
                    if (decode_stmt_l3(ctx, *elem_ofs, spath, depth + 1, s)) {
                        body.push_back(std::move(s));
                    } else {
                        ok = false;
                    }
                }
            }
        }
        if (!ok) return false;
        out = Stmt::make_with_lock(std::move(mtx_expr), std::move(guard_name), std::move(body));
        return true;
    }

    diags.push_back(make_diag(
        ErrorCode::UnknownOp, "UnknownStmtKind", path + ".kind",
        "Unknown statement kind '" + kind + "'", "valid Stmt kind", kind, kStmtKindVocab));
    return false;
}

bool decode_global_l3(Lite3DecodeCtx& ctx,
                      size_t obj_ofs,
                      const std::string& path,
                      GlobalDecl& out) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    if (!ctx.consume_node(path)) return false;
    static constexpr std::array<std::string_view, 5> kKeys = {{"id", "name", "type", "init", "visibility"}};
    bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
    ok = decode_required_string_l3(view, obj_ofs, kL3Id, path, out.id, diags) && ok;
    ok = decode_required_string_l3(view, obj_ofs, kL3Name, path, out.name, diags) && ok;
    ok = decode_visibility_l3(ctx, obj_ofs, path, out.visibility) && ok;
    ok = decode_type_field_l3(ctx, obj_ofs, kL3Type, path, out.type) && ok;
    const auto init_ofs = view.try_get_obj(obj_ofs, kL3Init);
    if (!init_ofs.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".init",
            "GlobalDecl requires object 'init'", "Expr"));
        ok = false;
    } else {
        ok = decode_expr_l3(ctx, *init_ofs, path + ".init", 1, out.init) && ok;
    }
    return ok;
}

bool decode_expr_list_l3(Lite3DecodeCtx& ctx,
                         size_t obj_ofs,
                         const lite3cpp::HashedKey& field_key,
                         const std::string& path,
                         std::vector<Expr>& target) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    const lite3cpp::Type lt = view.get_type_noexcept(obj_ofs, field_key);
    if (lt == lite3cpp::Type::Invalid || lt == lite3cpp::Type::Null) {
        return true;
    }
    const std::string list_path = path + "." + std::string(field_key.key);
    const auto arr_ofs = view.try_get_arr(obj_ofs, field_key);
    if (!arr_ofs.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch, "TypeMismatch", list_path,
            "Field '" + std::string(field_key.key) + "' must be an array",
            "array<Expr>", std::string(l3_type_name(lt))));
        return false;
    }
    const uint32_t count = view.arr_size(*arr_ofs);
    if (count > ctx.max_obj_array_elems) {
        diags.push_back(make_diag(
            ErrorCode::WireDecodeError, "MalformedLite3", list_path,
            "Corrupted Lite3 array length"));
        return false;
    }
    bool ok = true;
    target.reserve(std::min<size_t>(count, 64));
    for (uint32_t i = 0; i < count; ++i) {
        if (ctx.diag_limit_reached()) {
            return false;
        }
        const std::string epath = list_path + "[" + std::to_string(i) + "]";
        const auto elem_ofs = view.arr_try_get_obj(*arr_ofs, i);
        if (!elem_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", epath,
                "Expression must be an object", "object"));
            ok = false;
            continue;
        }
        Expr e;
        if (decode_expr_l3(ctx, *elem_ofs, epath, 1, e)) {
            target.push_back(std::move(e));
        } else {
            ok = false;
        }
    }
    return ok;
}

bool decode_extern_l3(Lite3DecodeCtx& ctx,
                      size_t obj_ofs,
                      const std::string& path,
                      ExternFuncDecl& out) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    if (!ctx.consume_node(path)) {
        return false;
    }
    static constexpr std::array<std::string_view, 9> kKeys = {
        {"id", "c_name", "params", "ret_type", "effects", "requires", "ensures",
         "taint_role", "typestate_op"}};
    bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
    ok = decode_required_string_l3(view, obj_ofs, kL3Id, path, out.id, diags) && ok;
    ok = decode_required_string_l3(view, obj_ofs, kL3CName, path, out.c_name, diags) && ok;
    ok = decode_params_l3(ctx, obj_ofs, path, out.params) && ok;
    ok = decode_type_field_l3(ctx, obj_ofs, kL3RetType, path, out.ret_type) && ok;
    ok = decode_effects_l3(ctx, obj_ofs, path, out.effects) && ok;
    ok = decode_taint_role_l3(ctx, obj_ofs, path, out.taint_role) && ok;
    ok = decode_typestate_op_l3(ctx, obj_ofs, path, out.typestate_op) && ok;
    ok = decode_expr_list_l3(ctx, obj_ofs, kL3Requires, path, out.requires_exprs) && ok;
    ok = decode_expr_list_l3(ctx, obj_ofs, kL3Ensures, path, out.ensures_exprs) && ok;
    return ok;
}

bool decode_test_l3(Lite3DecodeCtx& ctx,
                    size_t obj_ofs,
                    const std::string& path,
                    TestDecl& out) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    if (!ctx.consume_node(path)) {
        return false;
    }
    static constexpr std::array<std::string_view, 5> kKeys = {
        {"id", "target_fn_id", "args", "expected_ret", "synthesized"}};
    bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
    ok = decode_required_string_l3(view, obj_ofs, kL3Id, path, out.id, diags) && ok;
    ok = decode_required_string_l3(view, obj_ofs, kL3TargetFnId, path, out.target_fn_id, diags) && ok;
    ok = check_qualified_name_format(out.target_fn_id, path + ".target_fn_id", diags) && ok;
    ok = decode_expr_list_l3(ctx, obj_ofs, kL3Args, path, out.args) && ok;

    const lite3cpp::Type exp_t = view.get_type_noexcept(obj_ofs, kL3ExpectedRet);
    if (exp_t != lite3cpp::Type::Invalid && exp_t != lite3cpp::Type::Null) {
        const auto exp_ofs = view.try_get_obj(obj_ofs, kL3ExpectedRet);
        if (!exp_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".expected_ret",
                "TestDecl 'expected_ret' must be an Expr object", "object",
                std::string(l3_type_name(exp_t))));
            ok = false;
        } else {
            Expr expected;
            if (decode_expr_l3(ctx, *exp_ofs, path + ".expected_ret", 1, expected)) {
                out.expected_ret = std::move(expected);
            } else {
                ok = false;
            }
        }
    }

    const lite3cpp::Type syn_t = view.get_type_noexcept(obj_ofs, kL3Synthesized);
    if (syn_t != lite3cpp::Type::Invalid) {
        const auto syn_v = view.try_get_bool(obj_ofs, kL3Synthesized);
        if (!syn_v.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".synthesized",
                "Field 'synthesized' must be a boolean", "bool",
                std::string(l3_type_name(syn_t))));
            ok = false;
        } else {
            out.synthesized = *syn_v;
        }
    }
    return ok;
}

bool decode_func_l3(Lite3DecodeCtx& ctx,
                    size_t obj_ofs,
                    const std::string& path,
                    FuncDecl& out) {
    const auto& view = ctx.view;
    auto& diags = ctx.diags;
    if (!ctx.consume_node(path)) {
        return false;
    }
    static constexpr std::array<std::string_view, 16> kKeys = {{
        "id", "name", "export_c", "constant_time", "visibility", "type_params", "params", "ret_type",
        "effects", "origin", "requires", "ensures", "decreases", "body",
        "taint_role", "typestate_op",
    }};
    bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
    ok = decode_required_string_l3(view, obj_ofs, kL3Id, path, out.id, diags) && ok;
    ok = decode_required_string_l3(view, obj_ofs, kL3Name, path, out.name, diags) && ok;
    ok = decode_visibility_l3(ctx, obj_ofs, path, out.visibility, &out.visibility_explicit) && ok;
    ok = decode_type_params_l3(ctx, obj_ofs, path, out.type_params) && ok;

    const lite3cpp::Type exp_t = view.get_type_noexcept(obj_ofs, kL3ExportC);
    if (exp_t != lite3cpp::Type::Invalid) {
        const auto exp_v = view.try_get_bool(obj_ofs, kL3ExportC);
        if (!exp_v.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".export_c",
                "Field 'export_c' must be a boolean", "bool",
                std::string(l3_type_name(exp_t))));
            ok = false;
        } else {
            out.export_c = *exp_v;
        }
    }

    const lite3cpp::Type ct_t = view.get_type_noexcept(obj_ofs, kL3ConstantTime);
    if (ct_t != lite3cpp::Type::Invalid) {
        const auto ct_v = view.try_get_bool(obj_ofs, kL3ConstantTime);
        if (!ct_v.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".constant_time",
                "Field 'constant_time' must be a boolean", "bool",
                std::string(l3_type_name(ct_t))));
            ok = false;
        } else {
            out.constant_time = *ct_v;
        }
    }

    ok = decode_params_l3(ctx, obj_ofs, path, out.params) && ok;
    ok = decode_type_field_l3(ctx, obj_ofs, kL3RetType, path, out.ret_type) && ok;
    ok = decode_effects_l3(ctx, obj_ofs, path, out.effects) && ok;
    ok = decode_taint_role_l3(ctx, obj_ofs, path, out.taint_role) && ok;
    ok = decode_typestate_op_l3(ctx, obj_ofs, path, out.typestate_op) && ok;

    const lite3cpp::Type orig_t = view.get_type_noexcept(obj_ofs, kL3Origin);
    if (orig_t != lite3cpp::Type::Invalid && orig_t != lite3cpp::Type::Null) {
        const std::string orig_path = path + ".origin";
        const auto orig_ofs = view.try_get_obj(obj_ofs, kL3Origin);
        if (!orig_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", orig_path,
                "Field 'origin' must be an object or null", "LegacyOrigin",
                std::string(l3_type_name(orig_t))));
            ok = false;
        } else if (!ctx.consume_node(orig_path)) {
            return false;
        } else {
            static constexpr std::array<std::string_view, 3> kOrigKeys = {
                {"repo", "usr", "legacy_symbol"}};
            bool o_ok = reject_unknown_keys_l3(view, *orig_ofs, kOrigKeys, orig_path, diags);
            LegacyOrigin orig;
            o_ok = decode_required_string_l3(view, *orig_ofs, kL3Repo, orig_path, orig.repo, diags) && o_ok;
            o_ok = decode_required_string_l3(view, *orig_ofs, kL3Usr, orig_path, orig.usr, diags) && o_ok;
            o_ok = decode_required_string_l3(
                       view, *orig_ofs, kL3LegacySymbol, orig_path, orig.legacy_symbol, diags) &&
                   o_ok;
            if (o_ok) {
                out.origin = std::move(orig);
            } else {
                ok = false;
            }
        }
    }

    ok = decode_expr_list_l3(ctx, obj_ofs, kL3Requires, path, out.requires_exprs) && ok;
    ok = decode_expr_list_l3(ctx, obj_ofs, kL3Ensures, path, out.ensures_exprs) && ok;
    const lite3cpp::Type dec_t = view.get_type_noexcept(obj_ofs, kL3Decreases);
    if (dec_t != lite3cpp::Type::Invalid && dec_t != lite3cpp::Type::Null) {
        const auto dec_ofs = view.try_get_obj(obj_ofs, kL3Decreases);
        if (!dec_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", path + ".decreases",
                "Field 'decreases' must be an Expr object", "Expr",
                std::string(l3_type_name(dec_t))));
            ok = false;
        } else {
            Expr dec;
            if (decode_expr_l3(ctx, *dec_ofs, path + ".decreases", 1, dec)) {
                out.decreases_expr = std::move(dec);
            } else {
                ok = false;
            }
        }
    }

    const auto body_ofs = view.try_get_arr(obj_ofs, kL3Body);
    if (!body_ofs.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", path + ".body",
            "FuncDecl requires array 'body'", "array<Stmt>"));
        ok = false;
    } else {
        const uint32_t count = view.arr_size(*body_ofs);
        if (count > ctx.max_obj_array_elems) {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError, "MalformedLite3", path + ".body",
                "Corrupted Lite3 'body' array length"));
            ok = false;
        } else {
            out.body.reserve(std::min<size_t>(count, 64));
            for (uint32_t i = 0; i < count; ++i) {
                if (ctx.diag_limit_reached()) {
                    ok = false;
                    break;
                }
                const std::string spath = path + ".body[" + std::to_string(i) + "]";
                const auto elem_ofs = view.arr_try_get_obj(*body_ofs, i);
                if (!elem_ofs.has_value()) {
                    diags.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch, "TypeMismatch", spath,
                        "Statement must be an object", "object"));
                    ok = false;
                    continue;
                }
                Stmt s;
                if (decode_stmt_l3(ctx, *elem_ofs, spath, 1, s)) {
                    out.body.push_back(std::move(s));
                } else {
                    ok = false;
                }
            }
        }
    }

    return ok;
}

CodecResult<TelosModule> decode_lite3_view(const lite3cpp::BufferView& view) {
    CodecResult<TelosModule> res;
    if (view.size() > kMaxWireBytes) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "InputTooLarge",
            "$",
            "Lite3 input exceeds kMaxWireBytes (" + std::to_string(kMaxWireBytes) + ")",
            "<= " + std::to_string(kMaxWireBytes) + " bytes",
            std::to_string(view.size()) + " bytes"));
        return res;
    }
    if (view.data() == nullptr || view.size() < lite3cpp::config::node_size) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "MalformedLite3",
            "$",
            "Lite3 buffer is empty or smaller than minimum node header size",
            ">= " + std::to_string(lite3cpp::config::node_size) + " bytes",
            std::to_string(view.size()) + " bytes"));
        return res;
    }

    const auto* root_packed = reinterpret_cast<const lite3cpp::PackedNodeLayout*>(view.data());
    if (lite3cpp::NodeView(root_packed).type() != lite3cpp::Type::Object) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "MalformedLite3",
            "$",
            "Lite3 root node must be an Object",
            "object"));
        return res;
    }

    const size_t max_nodes = std::max<size_t>(1, view.size() / lite3cpp::config::node_size);
    Lite3DecodeCtx ctx{view, max_nodes, max_nodes, res.diagnostics};
    if (!ctx.consume_node("$")) {
        return res;
    }

    static constexpr std::array<std::string_view, 9> kRootKeys = {
        {"ir_version", "module_name", "imports", "structs", "enums", "globals", "externs", "functions", "tests"}};
    reject_unknown_keys_l3(view, 0, kRootKeys, "$", res.diagnostics);

    const lite3cpp::Type ver_t = view.get_type_noexcept(0, kL3IrVersion);
    if (ver_t == lite3cpp::Type::Invalid) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", "$.ir_version",
            "Missing required field 'ir_version'", "1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13"));
    } else {
        const auto ver = view.try_get_i64(0, kL3IrVersion);
        if (!ver.has_value() || (*ver < 1 || *ver > static_cast<int64_t>(kMaxIrVersion))) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::EnumConstraintViolation, "UnsupportedIrVersion", "$.ir_version",
                "Unsupported TelosIR version; expected 1..13", "1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13",
                ver.has_value() ? std::to_string(*ver) : std::string(l3_type_name(ver_t))));
        } else {
            res.value.ir_version = static_cast<uint32_t>(*ver);
        }
    }

    decode_required_string_l3(view, 0, kL3ModuleName, "$", res.value.module_name, res.diagnostics);

    const lite3cpp::Type imp_t = view.get_type_noexcept(0, kL3Imports);
    if (imp_t != lite3cpp::Type::Invalid && imp_t != lite3cpp::Type::Null) {
        const auto imp_ofs = view.try_get_arr(0, kL3Imports);
        if (!imp_ofs.has_value()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.imports",
                "Field 'imports' must be an array", "array<ImportDecl>",
                std::string(l3_type_name(imp_t))));
        } else {
            const uint32_t count = view.arr_size(*imp_ofs);
            if (count > ctx.max_obj_array_elems) {
                res.diagnostics.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", "$.imports",
                    "Corrupted Lite3 'imports' array length"));
            } else {
                res.value.imports.reserve(std::min<size_t>(count, 64));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) break;
                    const std::string ipath = "$.imports[" + std::to_string(i) + "]";
                    const auto elem_ofs = view.arr_try_get_obj(*imp_ofs, i);
                    if (!elem_ofs.has_value()) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", ipath,
                            "ImportDecl must be an object", "object"));
                        continue;
                    }
                    ImportDecl imp;
                    if (decode_import_l3(ctx, *elem_ofs, ipath, imp)) {
                        res.value.imports.push_back(std::move(imp));
                    }
                }
            }
        }
    }

    const lite3cpp::Type st_t = view.get_type_noexcept(0, kL3Structs);
    if (st_t != lite3cpp::Type::Invalid && st_t != lite3cpp::Type::Null) {
        const auto st_ofs = view.try_get_arr(0, kL3Structs);
        if (!st_ofs.has_value()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.structs",
                "Field 'structs' must be an array", "array<StructDecl>",
                std::string(l3_type_name(st_t))));
        } else {
            const uint32_t count = view.arr_size(*st_ofs);
            if (count > ctx.max_obj_array_elems) {
                res.diagnostics.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", "$.structs",
                    "Corrupted Lite3 'structs' array length"));
            } else {
                res.value.structs.reserve(std::min<size_t>(count, 64));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) break;
                    const std::string spath = "$.structs[" + std::to_string(i) + "]";
                    const auto elem_ofs = view.arr_try_get_obj(*st_ofs, i);
                    if (!elem_ofs.has_value()) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", spath,
                            "StructDecl must be an object", "object"));
                        continue;
                    }
                    StructDecl sd;
                    if (decode_struct_l3(ctx, *elem_ofs, spath, sd)) {
                        res.value.structs.push_back(std::move(sd));
                    }
                }
            }
        }
    }

    const lite3cpp::Type en_t = view.get_type_noexcept(0, kL3Enums);
    if (en_t != lite3cpp::Type::Invalid && en_t != lite3cpp::Type::Null) {
        const auto en_ofs = view.try_get_arr(0, kL3Enums);
        if (!en_ofs.has_value()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.enums",
                "Field 'enums' must be an array", "array<EnumDecl>",
                std::string(l3_type_name(en_t))));
        } else {
            const uint32_t count = view.arr_size(*en_ofs);
            if (count > ctx.max_obj_array_elems) {
                res.diagnostics.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", "$.enums",
                    "Corrupted Lite3 'enums' array length"));
            } else {
                res.value.enums.reserve(std::min<size_t>(count, 64));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) break;
                    const std::string epath = "$.enums[" + std::to_string(i) + "]";
                    const auto elem_ofs = view.arr_try_get_obj(*en_ofs, i);
                    if (!elem_ofs.has_value()) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", epath,
                            "EnumDecl must be an object", "object"));
                        continue;
                    }
                    EnumDecl ed;
                    if (decode_enum_l3(ctx, *elem_ofs, epath, ed)) {
                        res.value.enums.push_back(std::move(ed));
                    }
                }
            }
        }
    }

    const lite3cpp::Type gl_t = view.get_type_noexcept(0, kL3Globals);
    if (gl_t != lite3cpp::Type::Invalid && gl_t != lite3cpp::Type::Null) {
        const auto gl_ofs = view.try_get_arr(0, kL3Globals);
        if (!gl_ofs.has_value()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.globals",
                "Field 'globals' must be an array", "array<GlobalDecl>",
                std::string(l3_type_name(gl_t))));
        } else {
            const uint32_t count = view.arr_size(*gl_ofs);
            if (count > ctx.max_obj_array_elems) {
                res.diagnostics.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", "$.globals",
                    "Corrupted Lite3 'globals' array length"));
            } else {
                res.value.globals.reserve(std::min<size_t>(count, 64));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) break;
                    const std::string gpath = "$.globals[" + std::to_string(i) + "]";
                    const auto elem_ofs = view.arr_try_get_obj(*gl_ofs, i);
                    if (!elem_ofs.has_value()) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", gpath,
                            "GlobalDecl must be an object", "object"));
                        continue;
                    }
                    GlobalDecl gd;
                    if (decode_global_l3(ctx, *elem_ofs, gpath, gd)) {
                        res.value.globals.push_back(std::move(gd));
                    }
                }
            }
        }
    }

    const lite3cpp::Type ext_t = view.get_type_noexcept(0, kL3Externs);
    if (ext_t != lite3cpp::Type::Invalid) {
        const auto ext_ofs = view.try_get_arr(0, kL3Externs);
        if (!ext_ofs.has_value()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.externs",
                "Field 'externs' must be an array", "array<ExternFuncDecl>",
                std::string(l3_type_name(ext_t))));
        } else {
            const uint32_t count = view.arr_size(*ext_ofs);
            if (count > ctx.max_obj_array_elems) {
                res.diagnostics.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", "$.externs",
                    "Corrupted Lite3 'externs' array length"));
            } else {
                res.value.externs.reserve(std::min<size_t>(count, 64));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) {
                        break;
                    }
                    const std::string epath = "$.externs[" + std::to_string(i) + "]";
                    const auto elem_ofs = view.arr_try_get_obj(*ext_ofs, i);
                    if (!elem_ofs.has_value()) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", epath,
                            "ExternFuncDecl must be an object", "object"));
                        continue;
                    }
                    ExternFuncDecl ext;
                    if (decode_extern_l3(ctx, *elem_ofs, epath, ext)) {
                        res.value.externs.push_back(std::move(ext));
                    }
                }
            }
        }
    }

    const lite3cpp::Type fn_t = view.get_type_noexcept(0, kL3Functions);
    if (fn_t != lite3cpp::Type::Invalid) {
        const auto fn_ofs = view.try_get_arr(0, kL3Functions);
        if (!fn_ofs.has_value()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.functions",
                "Field 'functions' must be an array", "array<FuncDecl>",
                std::string(l3_type_name(fn_t))));
        } else {
            const uint32_t count = view.arr_size(*fn_ofs);
            if (count > ctx.max_obj_array_elems) {
                res.diagnostics.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", "$.functions",
                    "Corrupted Lite3 'functions' array length"));
            } else {
                res.value.functions.reserve(std::min<size_t>(count, 64));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) {
                        break;
                    }
                    const std::string fpath = "$.functions[" + std::to_string(i) + "]";
                    const auto elem_ofs = view.arr_try_get_obj(*fn_ofs, i);
                    if (!elem_ofs.has_value()) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", fpath,
                            "FuncDecl must be an object", "object"));
                        continue;
                    }
                    FuncDecl fn;
                    if (decode_func_l3(ctx, *elem_ofs, fpath, fn)) {
                        res.value.functions.push_back(std::move(fn));
                    }
                }
            }
        }
    }

    const lite3cpp::Type tests_t = view.get_type_noexcept(0, kL3Tests);
    if (tests_t != lite3cpp::Type::Invalid && tests_t != lite3cpp::Type::Null) {
        const auto tests_ofs = view.try_get_arr(0, kL3Tests);
        if (!tests_ofs.has_value()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.tests",
                "Field 'tests' must be an array", "array<TestDecl>",
                std::string(l3_type_name(tests_t))));
        } else {
            const uint32_t count = view.arr_size(*tests_ofs);
            if (count > ctx.max_obj_array_elems) {
                res.diagnostics.push_back(make_diag(
                    ErrorCode::WireDecodeError, "MalformedLite3", "$.tests",
                    "Corrupted Lite3 'tests' array length"));
            } else {
                res.value.tests.reserve(std::min<size_t>(count, 64));
                for (uint32_t i = 0; i < count; ++i) {
                    if (ctx.diag_limit_reached()) {
                        break;
                    }
                    const std::string tpath = "$.tests[" + std::to_string(i) + "]";
                    const auto elem_ofs = view.arr_try_get_obj(*tests_ofs, i);
                    if (!elem_ofs.has_value()) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::AttrTypeMismatch, "TypeMismatch", tpath,
                            "TestDecl must be an object", "object"));
                        continue;
                    }
                    TestDecl td;
                    if (decode_test_l3(ctx, *elem_ofs, tpath, td)) {
                        res.value.tests.push_back(std::move(td));
                    }
                }
            }
        }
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

}  // namespace

// ============================================================================
// Public JSON & Lite3 Codec API
// ============================================================================

std::string encode_json(const TelosModule& mod) {
    const bool emit_vis = (mod.ir_version >= 5);
    OrderedJson root = OrderedJson::object();
    root["ir_version"] = mod.ir_version;
    root["module_name"] = mod.module_name;

    if (!mod.imports.empty()) {
        OrderedJson imports = OrderedJson::array();
        for (const auto& imp : mod.imports) {
            imports.push_back(encode_import_json(imp));
        }
        root["imports"] = std::move(imports);
    }

    if (!mod.structs.empty()) {
        OrderedJson structs = OrderedJson::array();
        for (const auto& s : mod.structs) {
            structs.push_back(encode_struct_json(s, emit_vis));
        }
        root["structs"] = std::move(structs);
    }

    if (!mod.enums.empty()) {
        OrderedJson enums = OrderedJson::array();
        for (const auto& e : mod.enums) {
            enums.push_back(encode_enum_json(e, emit_vis));
        }
        root["enums"] = std::move(enums);
    }

    if (!mod.globals.empty()) {
        OrderedJson globals = OrderedJson::array();
        for (const auto& g : mod.globals) {
            globals.push_back(encode_global_json(g, emit_vis));
        }
        root["globals"] = std::move(globals);
    }

    OrderedJson externs = OrderedJson::array();
    for (const auto& ext : mod.externs) {
        externs.push_back(encode_extern_json(ext));
    }
    root["externs"] = std::move(externs);

    OrderedJson functions = OrderedJson::array();
    for (const auto& fn : mod.functions) {
        functions.push_back(encode_func_json(fn, emit_vis));
    }
    root["functions"] = std::move(functions);

    if (!mod.tests.empty() || mod.ir_version != 1) {
        OrderedJson tests = OrderedJson::array();
        for (const auto& t : mod.tests) {
            tests.push_back(encode_test_json(t));
        }
        root["tests"] = std::move(tests);
    }

    return root.dump();
}

CodecResult<TelosModule> decode_json(std::string_view json) {
    CodecResult<TelosModule> res;
    if (json.size() > kMaxWireBytes) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "InputTooLarge",
            "$",
            "JSON input exceeds kMaxWireBytes (" + std::to_string(kMaxWireBytes) + ")",
            "<= " + std::to_string(kMaxWireBytes) + " bytes",
            std::to_string(json.size()) + " bytes"));
        return res;
    }
    if (!check_raw_json_nesting(json, kMaxIrDepth * 4 + 32, res.diagnostics)) {
        return res;
    }

    Json root;
    try {
        root = Json::parse(json.begin(), json.end());
    } catch (const std::exception& ex) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "JsonParseError",
            "$",
            std::string("Failed to parse JSON: ") + ex.what(),
            "valid JSON object"));
        return res;
    }

    if (!root.is_object()) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            "$",
            "TelosModule root must be a JSON object",
            "object",
            root.type_name()));
        return res;
    }

    static constexpr std::array<std::string_view, 9> kRootKeys = {
        {"ir_version", "module_name", "imports", "structs", "enums", "globals", "externs", "functions", "tests"}};
    reject_unknown_keys(root, kRootKeys, "$", res.diagnostics);

    auto ver_it = root.find("ir_version");
    if (ver_it == root.end()) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::MissingRequiredAttr,
            "MissingField",
            "$.ir_version",
            "Missing required field 'ir_version'",
            "1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13"));
    } else if (!ver_it->is_number_integer()) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::EnumConstraintViolation,
            "UnsupportedIrVersion",
            "$.ir_version",
            "Unsupported TelosIR version; expected 1..13",
            "1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13",
            ver_it->dump()));
    } else {
        const auto check_ver = [&](int64_t expected) {
            return ver_it->is_number_unsigned()
                       ? (ver_it->get<uint64_t>() == static_cast<uint64_t>(expected))
                       : (ver_it->get<int64_t>() == expected);
        };
        if (check_ver(1)) {
            res.value.ir_version = 1U;
        } else if (check_ver(2)) {
            res.value.ir_version = 2U;
        } else if (check_ver(3)) {
            res.value.ir_version = 3U;
        } else if (check_ver(4)) {
            res.value.ir_version = 4U;
        } else if (check_ver(5)) {
            res.value.ir_version = 5U;
        } else if (check_ver(6)) {
            res.value.ir_version = 6U;
        } else if (check_ver(7)) {
            res.value.ir_version = 7U;
        } else if (check_ver(8)) {
            res.value.ir_version = 8U;
        } else if (check_ver(9)) {
            res.value.ir_version = 9U;
        } else if (check_ver(10)) {
            res.value.ir_version = 10U;
        } else if (check_ver(11)) {
            res.value.ir_version = 11U;
        } else if (check_ver(12)) {
            res.value.ir_version = 12U;
        } else if (check_ver(13)) {
            res.value.ir_version = 13U;
        } else {
            res.diagnostics.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "UnsupportedIrVersion",
                "$.ir_version",
                "Unsupported TelosIR version; expected 1..13",
                "1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13",
                ver_it->dump()));
        }
    }

    decode_required_string(root, "module_name", "$", res.value.module_name, res.diagnostics);

    if (auto imp_it = root.find("imports"); imp_it != root.end() && !imp_it->is_null()) {
        if (!imp_it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.imports",
                "Field 'imports' must be an array", "array<ImportDecl>", imp_it->type_name()));
        } else {
            res.value.imports.reserve(imp_it->size());
            for (size_t i = 0; i < imp_it->size(); ++i) {
                ImportDecl imp;
                if (decode_import_json(
                        (*imp_it)[i], "$.imports[" + std::to_string(i) + "]", imp, res.diagnostics)) {
                    res.value.imports.push_back(std::move(imp));
                }
            }
        }
    }

    if (auto st_it = root.find("structs"); st_it != root.end() && !st_it->is_null()) {
        if (!st_it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.structs",
                "Field 'structs' must be an array", "array<StructDecl>", st_it->type_name()));
        } else {
            res.value.structs.reserve(st_it->size());
            for (size_t i = 0; i < st_it->size(); ++i) {
                StructDecl sd;
                if (decode_struct_json(
                        (*st_it)[i], "$.structs[" + std::to_string(i) + "]", sd, res.diagnostics)) {
                    res.value.structs.push_back(std::move(sd));
                }
            }
        }
    }

    if (auto en_it = root.find("enums"); en_it != root.end() && !en_it->is_null()) {
        if (!en_it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.enums",
                "Field 'enums' must be an array", "array<EnumDecl>", en_it->type_name()));
        } else {
            res.value.enums.reserve(en_it->size());
            for (size_t i = 0; i < en_it->size(); ++i) {
                EnumDecl ed;
                if (decode_enum_json(
                        (*en_it)[i], "$.enums[" + std::to_string(i) + "]", ed, res.diagnostics)) {
                    res.value.enums.push_back(std::move(ed));
                }
            }
        }
    }

    if (auto gl_it = root.find("globals"); gl_it != root.end() && !gl_it->is_null()) {
        if (!gl_it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.globals",
                "Field 'globals' must be an array", "array<GlobalDecl>", gl_it->type_name()));
        } else {
            res.value.globals.reserve(gl_it->size());
            for (size_t i = 0; i < gl_it->size(); ++i) {
                GlobalDecl gd;
                if (decode_global_json(
                        (*gl_it)[i], "$.globals[" + std::to_string(i) + "]", gd, res.diagnostics)) {
                    res.value.globals.push_back(std::move(gd));
                }
            }
        }
    }

    auto ext_it = root.find("externs");
    if (ext_it != root.end()) {
        if (!ext_it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                "$.externs",
                "Field 'externs' must be an array",
                "array<ExternFuncDecl>",
                ext_it->type_name()));
        } else {
            res.value.externs.reserve(ext_it->size());
            for (size_t i = 0; i < ext_it->size(); ++i) {
                ExternFuncDecl ext;
                if (decode_extern_json(
                        (*ext_it)[i], "$.externs[" + std::to_string(i) + "]", ext, res.diagnostics)) {
                    res.value.externs.push_back(std::move(ext));
                }
            }
        }
    }

    auto fn_it = root.find("functions");
    if (fn_it != root.end()) {
        if (!fn_it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                "$.functions",
                "Field 'functions' must be an array",
                "array<FuncDecl>",
                fn_it->type_name()));
        } else {
            res.value.functions.reserve(fn_it->size());
            for (size_t i = 0; i < fn_it->size(); ++i) {
                FuncDecl fn;
                if (decode_func_json(
                        (*fn_it)[i], "$.functions[" + std::to_string(i) + "]", fn, res.diagnostics)) {
                    res.value.functions.push_back(std::move(fn));
                }
            }
        }
    }

    auto test_it = root.find("tests");
    if (test_it != root.end() && !test_it->is_null()) {
        if (!test_it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                "$.tests",
                "Field 'tests' must be an array",
                "array<TestDecl>",
                test_it->type_name()));
        } else {
            res.value.tests.reserve(test_it->size());
            for (size_t i = 0; i < test_it->size(); ++i) {
                TestDecl td;
                if (decode_test_json(
                        (*test_it)[i], "$.tests[" + std::to_string(i) + "]", td, res.diagnostics)) {
                    res.value.tests.push_back(std::move(td));
                }
            }
        }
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

CodecResult<lite3cpp::Buffer> encode_lite3(const TelosModule& mod) {
    CodecResult<lite3cpp::Buffer> res;
    try {
        const bool emit_vis = (mod.ir_version >= 5);
        lite3cpp::Buffer buf(1024);
        buf.init_object();
        buf.set_i64(0, kL3IrVersion, static_cast<int64_t>(mod.ir_version));
        buf.set_str(0, kL3ModuleName, mod.module_name);

        if (!mod.imports.empty()) {
            const size_t imp_arr = buf.set_arr(0, kL3Imports);
            for (size_t i = 0; i < mod.imports.size(); ++i) {
                const size_t imp_ofs = buf.arr_append_obj(imp_arr);
                if (!encode_import_l3(buf, imp_ofs, mod.imports[i],
                                      "$.imports[" + std::to_string(i) + "]", res.diagnostics)) {
                    return res;
                }
            }
        }

        if (!mod.structs.empty()) {
            const size_t st_arr = buf.set_arr(0, kL3Structs);
            for (size_t i = 0; i < mod.structs.size(); ++i) {
                const size_t st_ofs = buf.arr_append_obj(st_arr);
                if (!encode_struct_l3(buf, st_ofs, mod.structs[i],
                                      "$.structs[" + std::to_string(i) + "]", res.diagnostics, emit_vis)) {
                    return res;
                }
            }
        }

        if (!mod.enums.empty()) {
            const size_t en_arr = buf.set_arr(0, kL3Enums);
            for (size_t i = 0; i < mod.enums.size(); ++i) {
                const size_t en_ofs = buf.arr_append_obj(en_arr);
                if (!encode_enum_l3(buf, en_ofs, mod.enums[i],
                                    "$.enums[" + std::to_string(i) + "]", res.diagnostics, emit_vis)) {
                    return res;
                }
            }
        }

        if (!mod.globals.empty()) {
            const size_t gl_arr = buf.set_arr(0, kL3Globals);
            for (size_t i = 0; i < mod.globals.size(); ++i) {
                const size_t gl_ofs = buf.arr_append_obj(gl_arr);
                if (!encode_global_l3(buf, gl_ofs, mod.globals[i],
                                      "$.globals[" + std::to_string(i) + "]", res.diagnostics, emit_vis)) {
                    return res;
                }
            }
        }

        const size_t ext_arr = buf.set_arr(0, kL3Externs);
        for (size_t i = 0; i < mod.externs.size(); ++i) {
            const size_t ext_ofs = buf.arr_append_obj(ext_arr);
            if (!encode_extern_l3(buf,
                                  ext_ofs,
                                  mod.externs[i],
                                  "$.externs[" + std::to_string(i) + "]",
                                  res.diagnostics)) {
                return res;
            }
        }

        const size_t fn_arr = buf.set_arr(0, kL3Functions);
        for (size_t i = 0; i < mod.functions.size(); ++i) {
            const size_t fn_ofs = buf.arr_append_obj(fn_arr);
            if (!encode_func_l3(buf,
                                fn_ofs,
                                mod.functions[i],
                                "$.functions[" + std::to_string(i) + "]",
                                res.diagnostics,
                                emit_vis)) {
                return res;
            }
        }

        if (!mod.tests.empty() || mod.ir_version != 1) {
            const size_t test_arr = buf.set_arr(0, kL3Tests);
            for (size_t i = 0; i < mod.tests.size(); ++i) {
                const size_t t_ofs = buf.arr_append_obj(test_arr);
                if (!encode_test_l3(buf,
                                    t_ofs,
                                    mod.tests[i],
                                    "$.tests[" + std::to_string(i) + "]",
                                    res.diagnostics)) {
                    return res;
                }
            }
        }

        if (!check_encode_size_l3(buf, 0, "$", res.diagnostics)) {
            return res;
        }
        res.value = std::move(buf);
        res.ok = true;
    } catch (const std::exception& ex) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "Lite3EncodeError",
            "$",
            std::string("Failed to encode TelosModule to Lite3: ") + ex.what()));
    }
    return res;
}

CodecResult<TelosModule> decode_lite3(const lite3cpp::Buffer& buf) {
    return decode_lite3_view(buf.view());
}

CodecResult<TelosModule> decode_lite3(std::span<const uint8_t> bytes) {
    return decode_lite3_view(lite3cpp::BufferView(bytes.data(), bytes.size()));
}

std::string encode_patch_json(const TelosPatch& patch) {
    OrderedJson root = OrderedJson::object();

    OrderedJson up_ext = OrderedJson::array();
    for (const auto& ext : patch.upsert_externs) {
        up_ext.push_back(encode_extern_json(ext));
    }
    root["upsert_externs"] = std::move(up_ext);

    OrderedJson up_fn = OrderedJson::array();
    for (const auto& fn : patch.upsert_functions) {
        up_fn.push_back(encode_func_json(fn));
    }
    root["upsert_functions"] = std::move(up_fn);

    OrderedJson rm = OrderedJson::array();
    for (const auto& id : patch.remove_symbol_ids) {
        rm.push_back(id);
    }
    root["remove_symbol_ids"] = std::move(rm);

    OrderedJson ren = OrderedJson::array();
    for (const auto& r : patch.rename_symbols) {
        OrderedJson item = OrderedJson::object();
        item["id"] = r.id;
        item["new_name"] = r.new_name;
        ren.push_back(std::move(item));
    }
    root["rename_symbols"] = std::move(ren);

    if (!patch.upsert_tests.empty()) {
        OrderedJson up_tests = OrderedJson::array();
        for (const auto& t : patch.upsert_tests) {
            up_tests.push_back(encode_test_json(t));
        }
        root["upsert_tests"] = std::move(up_tests);
    }

    if (!patch.remove_test_ids.empty()) {
        OrderedJson rm_tests = OrderedJson::array();
        for (const auto& id : patch.remove_test_ids) {
            rm_tests.push_back(id);
        }
        root["remove_test_ids"] = std::move(rm_tests);
    }

    if (!patch.upsert_structs.empty()) {
        OrderedJson up_s = OrderedJson::array();
        for (const auto& s : patch.upsert_structs) {
            up_s.push_back(encode_struct_json(s));
        }
        root["upsert_structs"] = std::move(up_s);
    }

    if (!patch.remove_struct_names.empty()) {
        OrderedJson rm_s = OrderedJson::array();
        for (const auto& n : patch.remove_struct_names) {
            rm_s.push_back(n);
        }
        root["remove_struct_names"] = std::move(rm_s);
    }

    if (!patch.upsert_enums.empty()) {
        OrderedJson up_e = OrderedJson::array();
        for (const auto& e : patch.upsert_enums) {
            up_e.push_back(encode_enum_json(e));
        }
        root["upsert_enums"] = std::move(up_e);
    }

    if (!patch.remove_enum_names.empty()) {
        OrderedJson rm_e = OrderedJson::array();
        for (const auto& n : patch.remove_enum_names) {
            rm_e.push_back(n);
        }
        root["remove_enum_names"] = std::move(rm_e);
    }

    if (!patch.upsert_globals.empty()) {
        OrderedJson up_g = OrderedJson::array();
        for (const auto& g : patch.upsert_globals) {
            up_g.push_back(encode_global_json(g));
        }
        root["upsert_globals"] = std::move(up_g);
    }

    if (!patch.remove_global_ids.empty()) {
        OrderedJson rm_g = OrderedJson::array();
        for (const auto& id : patch.remove_global_ids) {
            rm_g.push_back(id);
        }
        root["remove_global_ids"] = std::move(rm_g);
    }

    if (!patch.upsert_imports.empty()) {
        OrderedJson up_imp = OrderedJson::array();
        for (const auto& imp : patch.upsert_imports) {
            up_imp.push_back(encode_import_json(imp));
        }
        root["upsert_imports"] = std::move(up_imp);
    }

    if (!patch.remove_import_modules.empty()) {
        OrderedJson rm_imp = OrderedJson::array();
        for (const auto& m : patch.remove_import_modules) {
            rm_imp.push_back(m);
        }
        root["remove_import_modules"] = std::move(rm_imp);
    }

    return root.dump();
}

CodecResult<TelosPatch> decode_patch_json(std::string_view json) {
    CodecResult<TelosPatch> res;
    if (json.size() > kMaxWireBytes) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "InputTooLarge",
            "$",
            "TelosPatch JSON input exceeds kMaxWireBytes (" + std::to_string(kMaxWireBytes) + ")",
            "<= " + std::to_string(kMaxWireBytes) + " bytes",
            std::to_string(json.size()) + " bytes"));
        return res;
    }
    if (!check_raw_json_nesting(json, kMaxIrDepth * 4 + 32, res.diagnostics)) {
        return res;
    }

    Json root;
    try {
        root = Json::parse(json.begin(), json.end());
    } catch (const std::exception& ex) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "JsonParseError",
            "$",
            std::string("Failed to parse TelosPatch JSON: ") + ex.what(),
            "valid JSON object"));
        return res;
    }

    if (!root.is_object()) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            "$",
            "TelosPatch root must be a JSON object",
            "object",
            root.type_name()));
        return res;
    }

    static constexpr std::array<std::string_view, 14> kPatchKeys = {
        {"upsert_externs", "upsert_functions", "remove_symbol_ids", "rename_symbols",
         "upsert_tests", "remove_test_ids",
         "upsert_structs", "remove_struct_names", "upsert_enums", "remove_enum_names",
         "upsert_globals", "remove_global_ids", "upsert_imports", "remove_import_modules"}};
    reject_unknown_keys(root, kPatchKeys, "$", res.diagnostics);

    if (auto it = root.find("upsert_externs"); it != root.end()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                "$.upsert_externs",
                "Field 'upsert_externs' must be an array",
                "array<ExternFuncDecl>",
                it->type_name()));
        } else {
            res.value.upsert_externs.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                ExternFuncDecl ext;
                if (decode_extern_json((*it)[i],
                                       "$.upsert_externs[" + std::to_string(i) + "]",
                                       ext,
                                       res.diagnostics)) {
                    res.value.upsert_externs.push_back(std::move(ext));
                }
            }
        }
    }

    if (auto it = root.find("upsert_functions"); it != root.end()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                "$.upsert_functions",
                "Field 'upsert_functions' must be an array",
                "array<FuncDecl>",
                it->type_name()));
        } else {
            res.value.upsert_functions.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                FuncDecl fn;
                if (decode_func_json((*it)[i],
                                     "$.upsert_functions[" + std::to_string(i) + "]",
                                     fn,
                                     res.diagnostics)) {
                    res.value.upsert_functions.push_back(std::move(fn));
                }
            }
        }
    }

    if (auto it = root.find("remove_symbol_ids"); it != root.end()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                "$.remove_symbol_ids",
                "Field 'remove_symbol_ids' must be an array of strings",
                "array<string>",
                it->type_name()));
        } else {
            res.value.remove_symbol_ids.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                const auto& elem = (*it)[i];
                if (!elem.is_string()) {
                    res.diagnostics.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch,
                        "TypeMismatch",
                        "$.remove_symbol_ids[" + std::to_string(i) + "]",
                        "Symbol ID must be a string",
                        "string",
                        elem.type_name()));
                } else {
                    res.value.remove_symbol_ids.push_back(elem.get<std::string>());
                }
            }
        }
    }

    if (auto it = root.find("rename_symbols"); it != root.end()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                "$.rename_symbols",
                "Field 'rename_symbols' must be an array",
                "array<SymbolRename>",
                it->type_name()));
        } else {
            static constexpr std::array<std::string_view, 2> kRenKeys = {{"id", "new_name"}};
            res.value.rename_symbols.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                const auto& elem = (*it)[i];
                const std::string rpath = "$.rename_symbols[" + std::to_string(i) + "]";
                if (!elem.is_object()) {
                    res.diagnostics.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch,
                        "TypeMismatch",
                        rpath,
                        "SymbolRename entry must be an object",
                        "object",
                        elem.type_name()));
                    continue;
                }
                bool r_ok = reject_unknown_keys(elem, kRenKeys, rpath, res.diagnostics);
                SymbolRename ren;
                r_ok = decode_required_string(elem, "id", rpath, ren.id, res.diagnostics) && r_ok;
                r_ok = decode_required_string(elem, "new_name", rpath, ren.new_name, res.diagnostics) &&
                       r_ok;
                if (r_ok) {
                    res.value.rename_symbols.push_back(std::move(ren));
                }
            }
        }
    }

    if (auto it = root.find("upsert_tests"); it != root.end() && !it->is_null()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                "$.upsert_tests",
                "Field 'upsert_tests' must be an array",
                "array<TestDecl>",
                it->type_name()));
        } else {
            res.value.upsert_tests.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                TestDecl td;
                if (decode_test_json((*it)[i],
                                     "$.upsert_tests[" + std::to_string(i) + "]",
                                     td,
                                     res.diagnostics)) {
                    res.value.upsert_tests.push_back(std::move(td));
                }
            }
        }
    }

    if (auto it = root.find("remove_test_ids"); it != root.end() && !it->is_null()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                "$.remove_test_ids",
                "Field 'remove_test_ids' must be an array of strings",
                "array<string>",
                it->type_name()));
        } else {
            res.value.remove_test_ids.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                const auto& elem = (*it)[i];
                if (!elem.is_string()) {
                    res.diagnostics.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch,
                        "TypeMismatch",
                        "$.remove_test_ids[" + std::to_string(i) + "]",
                        "Test ID must be a string",
                        "string",
                        elem.type_name()));
                } else {
                    res.value.remove_test_ids.push_back(elem.get<std::string>());
                }
            }
        }
    }

    if (auto it = root.find("upsert_structs"); it != root.end() && !it->is_null()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.upsert_structs",
                "Field 'upsert_structs' must be an array", "array<StructDecl>", it->type_name()));
        } else {
            res.value.upsert_structs.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                StructDecl sd;
                if (decode_struct_json((*it)[i], "$.upsert_structs[" + std::to_string(i) + "]",
                                       sd, res.diagnostics)) {
                    res.value.upsert_structs.push_back(std::move(sd));
                }
            }
        }
    }

    if (auto it = root.find("remove_struct_names"); it != root.end() && !it->is_null()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.remove_struct_names",
                "Field 'remove_struct_names' must be an array of strings", "array<string>",
                it->type_name()));
        } else {
            res.value.remove_struct_names.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                if (!(*it)[i].is_string()) {
                    res.diagnostics.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch, "TypeMismatch",
                        "$.remove_struct_names[" + std::to_string(i) + "]",
                        "Struct name must be a string", "string", (*it)[i].type_name()));
                } else {
                    res.value.remove_struct_names.push_back((*it)[i].get<std::string>());
                }
            }
        }
    }

    if (auto it = root.find("upsert_enums"); it != root.end() && !it->is_null()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.upsert_enums",
                "Field 'upsert_enums' must be an array", "array<EnumDecl>", it->type_name()));
        } else {
            res.value.upsert_enums.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                EnumDecl ed;
                if (decode_enum_json((*it)[i], "$.upsert_enums[" + std::to_string(i) + "]",
                                     ed, res.diagnostics)) {
                    res.value.upsert_enums.push_back(std::move(ed));
                }
            }
        }
    }

    if (auto it = root.find("remove_enum_names"); it != root.end() && !it->is_null()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.remove_enum_names",
                "Field 'remove_enum_names' must be an array of strings", "array<string>",
                it->type_name()));
        } else {
            res.value.remove_enum_names.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                if (!(*it)[i].is_string()) {
                    res.diagnostics.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch, "TypeMismatch",
                        "$.remove_enum_names[" + std::to_string(i) + "]",
                        "Enum name must be a string", "string", (*it)[i].type_name()));
                } else {
                    res.value.remove_enum_names.push_back((*it)[i].get<std::string>());
                }
            }
        }
    }

    if (auto it = root.find("upsert_globals"); it != root.end() && !it->is_null()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.upsert_globals",
                "Field 'upsert_globals' must be an array", "array<GlobalDecl>", it->type_name()));
        } else {
            res.value.upsert_globals.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                GlobalDecl gd;
                if (decode_global_json((*it)[i], "$.upsert_globals[" + std::to_string(i) + "]",
                                       gd, res.diagnostics)) {
                    res.value.upsert_globals.push_back(std::move(gd));
                }
            }
        }
    }

    if (auto it = root.find("remove_global_ids"); it != root.end() && !it->is_null()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.remove_global_ids",
                "Field 'remove_global_ids' must be an array of strings", "array<string>",
                it->type_name()));
        } else {
            res.value.remove_global_ids.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                if (!(*it)[i].is_string()) {
                    res.diagnostics.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch, "TypeMismatch",
                        "$.remove_global_ids[" + std::to_string(i) + "]",
                        "Global ID must be a string", "string", (*it)[i].type_name()));
                } else {
                    res.value.remove_global_ids.push_back((*it)[i].get<std::string>());
                }
            }
        }
    }

    if (auto it = root.find("upsert_imports"); it != root.end() && !it->is_null()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.upsert_imports",
                "Field 'upsert_imports' must be an array", "array<ImportDecl>", it->type_name()));
        } else {
            res.value.upsert_imports.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                ImportDecl imp;
                if (decode_import_json((*it)[i], "$.upsert_imports[" + std::to_string(i) + "]",
                                       imp, res.diagnostics)) {
                    res.value.upsert_imports.push_back(std::move(imp));
                }
            }
        }
    }

    if (auto it = root.find("remove_import_modules"); it != root.end() && !it->is_null()) {
        if (!it->is_array()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", "$.remove_import_modules",
                "Field 'remove_import_modules' must be an array of strings", "array<string>",
                it->type_name()));
        } else {
            res.value.remove_import_modules.reserve(it->size());
            for (size_t i = 0; i < it->size(); ++i) {
                if (!(*it)[i].is_string()) {
                    res.diagnostics.push_back(make_diag(
                        ErrorCode::AttrTypeMismatch, "TypeMismatch",
                        "$.remove_import_modules[" + std::to_string(i) + "]",
                        "Module name must be a string", "string", (*it)[i].type_name()));
                } else {
                    res.value.remove_import_modules.push_back((*it)[i].get<std::string>());
                }
            }
        }
    }

    res.ok = res.diagnostics.empty();
    if (!res.ok) {
        res.value = TelosPatch{};
    }
    return res;
}

}  // namespace telos
