#include "telos/codec.hpp"

#include "json.hpp"

#include <nlohmann/json.hpp>

#include <algorithm>
#include <array>
#include <cstdint>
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

inline constexpr std::array<std::string_view, 13> kTypeVocab = {{
    "void", "bool", "i32", "i64", "u8", "str_z",
    "struct", "enum", "slice", "own", "ref", "mut_ref", "handle",
}};

inline constexpr std::array<std::string_view, 7> kEffectVocab = {{
    "alloc", "ffi", "io", "lock", "pure", "read_mem", "write_mem",
}};

inline constexpr std::array<std::string_view, 2> kUnaryOpVocab = {{
    "neg", "not",
}};

inline constexpr std::array<std::string_view, 12> kBinaryOpVocab = {{
    "add", "sub", "mul", "div", "eq", "neq",
    "lt", "lte", "gt", "gte", "and", "or",
}};

inline constexpr std::array<std::string_view, 8> kExprKindVocab = {{
    "lit_bool", "lit_i32", "lit_i64", "lit_str_z", "var", "unary", "binary", "call",
}};

inline constexpr std::array<std::string_view, 5> kStmtKindVocab = {{
    "let", "assign", "if", "return", "expr",
}};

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
                OrderedJson args = OrderedJson::array();
                for (const auto& arg : node.args) {
                    args.push_back(encode_expr_json(arg));
                }
                obj["args"] = std::move(args);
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
                obj["type"] = std::string(type_to_string(node.type));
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
            } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                obj["kind"] = "return";
                if (node.value.has_value()) {
                    obj["value"] = encode_expr_json(*node.value);
                }
            } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                obj["kind"] = "expr";
                obj["expr"] = encode_expr_json(node.expr);
            }
            return obj;
        },
        stmt.node);
}

OrderedJson encode_param_json(const ParamDecl& p) {
    OrderedJson obj = OrderedJson::object();
    obj["name"] = p.name;
    obj["type"] = std::string(type_to_string(p.type));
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
    obj["ret_type"] = std::string(type_to_string(ext.ret_type));
    obj["effects"] = encode_effects_json(ext.effects);
    return obj;
}

OrderedJson encode_func_json(const FuncDecl& fn) {
    OrderedJson obj = OrderedJson::object();
    obj["id"] = fn.id;
    obj["name"] = fn.name;
    obj["export_c"] = fn.export_c;
    OrderedJson params = OrderedJson::array();
    for (const auto& p : fn.params) {
        params.push_back(encode_param_json(p));
    }
    obj["params"] = std::move(params);
    obj["ret_type"] = std::string(type_to_string(fn.ret_type));
    obj["effects"] = encode_effects_json(fn.effects);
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
                       std::vector<RepairDiagnostic>& diags) {
    if (!val.is_string()) {
        diags.push_back(make_diag(
            ErrorCode::AttrTypeMismatch,
            "TypeMismatch",
            path,
            "TelosType must be a string",
            "type name string",
            val.type_name()));
        return false;
    }
    const std::string s = val.get<std::string>();
    const auto parsed = string_to_type(s);
    if (!parsed.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::EnumConstraintViolation,
            "UnknownType",
            path,
            "Unknown TelosType '" + s + "'",
            "valid TelosType",
            s,
            kTypeVocab));
        return false;
    }
    out = *parsed;
    return true;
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
        reject_unknown_keys(j, kKeys, path, diags);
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
        return true;
    }

    if (kind == "lit_i64") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        reject_unknown_keys(j, kKeys, path, diags);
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
        return true;
    }

    if (kind == "lit_str_z") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        reject_unknown_keys(j, kKeys, path, diags);
        std::string v;
        if (!decode_required_string(j, "value", path, v, diags)) {
            return false;
        }
        out = Expr::make_str_z(std::move(v));
        return true;
    }

    if (kind == "var") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "name"}};
        reject_unknown_keys(j, kKeys, path, diags);
        std::string name;
        if (!decode_required_string(j, "name", path, name, diags)) {
            return false;
        }
        out = Expr::make_var(std::move(name));
        return true;
    }

    if (kind == "unary") {
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "op", "operand"}};
        reject_unknown_keys(j, kKeys, path, diags);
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
                "neg | not",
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
        return true;
    }

    if (kind == "binary") {
        static constexpr std::array<std::string_view, 4> kKeys = {{"kind", "op", "lhs", "rhs"}};
        reject_unknown_keys(j, kKeys, path, diags);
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
        bool ok = true;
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
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "callee_id", "args"}};
        reject_unknown_keys(j, kKeys, path, diags);
        std::string callee_id;
        if (!decode_required_string(j, "callee_id", path, callee_id, diags)) {
            return false;
        }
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
            bool ok = true;
            for (size_t i = 0; i < it->size(); ++i) {
                Expr arg;
                if (!decode_expr_json(
                        (*it)[i], path + ".args[" + std::to_string(i) + "]", depth + 1, arg, diags)) {
                    ok = false;
                } else {
                    args.push_back(std::move(arg));
                }
            }
            if (!ok) {
                return false;
            }
        }
        out = Expr::make_call(std::move(callee_id), std::move(args));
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
        reject_unknown_keys(j, kKeys, path, diags);
        Stmt::Let stmt;
        bool ok = decode_required_string(j, "name", path, stmt.name, diags);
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
        reject_unknown_keys(j, kKeys, path, diags);
        std::string name;
        bool ok = decode_required_string(j, "name", path, name, diags);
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
        reject_unknown_keys(j, kKeys, path, diags);
        Stmt::If stmt;
        bool ok = true;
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

    if (kind == "return") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "value"}};
        reject_unknown_keys(j, kKeys, path, diags);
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
        return true;
    }

    if (kind == "expr") {
        static constexpr std::array<std::string_view, 2> kKeys = {{"kind", "expr"}};
        reject_unknown_keys(j, kKeys, path, diags);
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
    static constexpr std::array<std::string_view, 2> kParamKeys = {{"name", "type"}};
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
        reject_unknown_keys(p, kParamKeys, p_path, diags);
        ParamDecl decl;
        bool p_ok = decode_required_string(p, "name", p_path, decl.name, diags);
        auto t_it = p.find("type");
        if (t_it == p.end()) {
            diags.push_back(make_diag(
                ErrorCode::MissingRequiredAttr, "MissingField", p_path + ".type",
                "Parameter requires 'type'", "TelosType"));
            p_ok = false;
        } else {
            p_ok = decode_type_value(*t_it, p_path + ".type", decl.type, diags) && p_ok;
        }
        if (p_ok) {
            out.push_back(std::move(decl));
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
    static constexpr std::array<std::string_view, 5> kKeys = {
        {"id", "c_name", "params", "ret_type", "effects"}};
    reject_unknown_keys(j, kKeys, path, diags);

    bool ok = true;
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
    static constexpr std::array<std::string_view, 10> kKeys = {{
        "id", "name", "export_c", "params", "ret_type",
        "effects", "origin", "requires", "ensures", "body",
    }};
    reject_unknown_keys(j, kKeys, path, diags);

    bool ok = true;
    ok = decode_required_string(j, "id", path, out.id, diags) && ok;
    ok = decode_required_string(j, "name", path, out.name, diags) && ok;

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
            reject_unknown_keys(*orig_it, kOrigKeys, orig_path, diags);
            LegacyOrigin orig;
            bool o_ok = decode_required_string(*orig_it, "repo", orig_path, orig.repo, diags);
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

    auto decode_expr_list = [&](const char* field_name, std::vector<Expr>& target) {
        auto it = j.find(field_name);
        if (it == j.end() || it->is_null()) {
            return;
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
            ok = false;
            return;
        }
        target.reserve(it->size());
        for (size_t i = 0; i < it->size(); ++i) {
            Expr e;
            if (decode_expr_json(
                    (*it)[i], list_path + "[" + std::to_string(i) + "]", 1, e, diags)) {
                target.push_back(std::move(e));
            } else {
                ok = false;
            }
        }
    };

    decode_expr_list("requires", out.requires_exprs);
    decode_expr_list("ensures", out.ensures_exprs);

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

}  // namespace

// ============================================================================
// Public JSON & Lite3 Codec API
// ============================================================================

std::string encode_json(const TelosModule& mod) {
    OrderedJson root = OrderedJson::object();
    root["ir_version"] = mod.ir_version;
    root["module_name"] = mod.module_name;

    OrderedJson externs = OrderedJson::array();
    for (const auto& ext : mod.externs) {
        externs.push_back(encode_extern_json(ext));
    }
    root["externs"] = std::move(externs);

    OrderedJson functions = OrderedJson::array();
    for (const auto& fn : mod.functions) {
        functions.push_back(encode_func_json(fn));
    }
    root["functions"] = std::move(functions);

    return root.dump();
}

CodecResult<TelosModule> decode_json(std::string_view json) {
    CodecResult<TelosModule> res;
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

    static constexpr std::array<std::string_view, 4> kRootKeys = {
        {"ir_version", "module_name", "externs", "functions"}};
    reject_unknown_keys(root, kRootKeys, "$", res.diagnostics);

    auto ver_it = root.find("ir_version");
    if (ver_it == root.end()) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::MissingRequiredAttr,
            "MissingField",
            "$.ir_version",
            "Missing required field 'ir_version'",
            "1"));
    } else if (!ver_it->is_number_integer() ||
               (ver_it->is_number_unsigned() ? ver_it->get<uint64_t>() != 1
                                             : ver_it->get<int64_t>() != 1)) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::EnumConstraintViolation,
            "UnsupportedIrVersion",
            "$.ir_version",
            "Unsupported TelosIR version; expected 1",
            "1",
            ver_it->dump()));
    } else {
        res.value.ir_version = 1;
    }

    decode_required_string(root, "module_name", "$", res.value.module_name, res.diagnostics);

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

    res.ok = res.diagnostics.empty();
    if (!res.ok) {
        res.value = TelosModule{};
    }
    return res;
}

CodecResult<lite3cpp::Buffer> encode_lite3(const TelosModule& mod) {
    CodecResult<lite3cpp::Buffer> res;
    try {
        const std::string json_str = encode_json(mod);
        res.value = lite3cpp::lite3_json::from_json_string(json_str);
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
    CodecResult<TelosModule> res;
    if (buf.data() == nullptr || buf.size() < lite3cpp::config::node_size) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "MalformedLite3",
            "$",
            "Lite3 buffer is empty or smaller than minimum node header size",
            ">= " + std::to_string(lite3cpp::config::node_size) + " bytes",
            std::to_string(buf.size()) + " bytes"));
        return res;
    }

    std::string json_str;
    try {
        json_str = lite3cpp::lite3_json::to_json_string(buf);
    } catch (const std::exception& ex) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "MalformedLite3",
            "$",
            std::string("Failed to decode Lite3 buffer: ") + ex.what()));
        return res;
    }

    return decode_json(json_str);
}

CodecResult<TelosModule> decode_lite3(std::span<const uint8_t> bytes) {
    if (bytes.size() < lite3cpp::config::node_size) {
        CodecResult<TelosModule> res;
        res.diagnostics.push_back(make_diag(
            ErrorCode::WireDecodeError,
            "MalformedLite3",
            "$",
            "Lite3 byte span is empty or smaller than minimum node header size",
            ">= " + std::to_string(lite3cpp::config::node_size) + " bytes",
            std::to_string(bytes.size()) + " bytes"));
        return res;
    }
    const lite3cpp::Buffer view = lite3cpp::Buffer::from_view(bytes.data(), bytes.size());
    return decode_lite3(view);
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

    return root.dump();
}

CodecResult<TelosPatch> decode_patch_json(std::string_view json) {
    CodecResult<TelosPatch> res;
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

    static constexpr std::array<std::string_view, 4> kPatchKeys = {
        {"upsert_externs", "upsert_functions", "remove_symbol_ids", "rename_symbols"}};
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
                reject_unknown_keys(elem, kRenKeys, rpath, res.diagnostics);
                SymbolRename ren;
                bool r_ok = decode_required_string(elem, "id", rpath, ren.id, res.diagnostics);
                r_ok = decode_required_string(elem, "new_name", rpath, ren.new_name, res.diagnostics) &&
                       r_ok;
                if (r_ok) {
                    res.value.rename_symbols.push_back(std::move(ren));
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
