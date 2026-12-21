#include "telos/codec.hpp"

#include "buffer_view.hpp"
#include "node.hpp"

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

inline constexpr std::array<std::string_view, 6> kStmtKindVocab = {{
    "let", "assign", "if", "while", "return", "expr",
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
        const bool keys_ok = reject_unknown_keys(j, kKeys, path, diags);
        std::string name;
        if (!decode_required_string(j, "name", path, name, diags)) {
            return false;
        }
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
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "callee_id", "args"}};
        bool ok = reject_unknown_keys(j, kKeys, path, diags);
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
    static constexpr std::array<std::string_view, 7> kKeys = {
        {"id", "c_name", "params", "ret_type", "effects", "requires", "ensures"}};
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

    auto args_it = j.find("args");
    if (args_it != j.end() && !args_it->is_null()) {
        if (!args_it->is_array()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch,
                "TypeMismatch",
                path + ".args",
                "TestDecl 'args' must be an array",
                "array<Expr>",
                args_it->type_name()));
            ok = false;
        } else {
            out.args.reserve(args_it->size());
            for (size_t i = 0; i < args_it->size(); ++i) {
                Expr arg;
                if (decode_expr_json(
                        (*args_it)[i], path + ".args[" + std::to_string(i) + "]", 1, arg, diags)) {
                    out.args.push_back(std::move(arg));
                } else {
                    ok = false;
                }
            }
        }
    }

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
    static constexpr std::array<std::string_view, 10> kKeys = {{
        "id", "name", "export_c", "params", "ret_type",
        "effects", "origin", "requires", "ensures", "body",
    }};
    bool ok = reject_unknown_keys(j, kKeys, path, diags);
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
                buf.set_str(obj_ofs, kL3Type, type_to_string(node.type));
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
            }
        },
        stmt.node);
}

void encode_params_l3(lite3cpp::Buffer& buf, size_t obj_ofs, const std::vector<ParamDecl>& params) {
    const size_t arr_ofs = buf.set_arr(obj_ofs, kL3Params);
    for (const auto& p : params) {
        const size_t p_ofs = buf.arr_append_obj(arr_ofs);
        buf.set_str(p_ofs, kL3Name, p.name);
        buf.set_str(p_ofs, kL3Type, type_to_string(p.type));
    }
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
    encode_params_l3(buf, obj_ofs, ext.params);
    buf.set_str(obj_ofs, kL3RetType, type_to_string(ext.ret_type));
    encode_effects_l3(buf, obj_ofs, ext.effects);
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
                    std::vector<RepairDiagnostic>& diags) {
    buf.set_str(obj_ofs, kL3Id, fn.id);
    buf.set_str(obj_ofs, kL3Name, fn.name);
    buf.set_bool(obj_ofs, kL3ExportC, fn.export_c);
    encode_params_l3(buf, obj_ofs, fn.params);
    buf.set_str(obj_ofs, kL3RetType, type_to_string(fn.ret_type));
    encode_effects_l3(buf, obj_ofs, fn.effects);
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

bool decode_type_field_l3(const lite3cpp::BufferView& view,
                          size_t obj_ofs,
                          const lite3cpp::HashedKey& key,
                          const std::string& path,
                          TelosType& out,
                          std::vector<RepairDiagnostic>& diags) {
    std::string s;
    if (!decode_required_string_l3(view, obj_ofs, key, path, s, diags)) {
        return false;
    }
    const auto parsed = string_to_type(s);
    if (!parsed.has_value()) {
        diags.push_back(make_diag(
            ErrorCode::EnumConstraintViolation,
            "UnknownType",
            path + "." + std::string(key.key),
            "Unknown TelosType '" + s + "'",
            "valid TelosType",
            s,
            kTypeVocab));
        return false;
    }
    out = *parsed;
    return true;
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
    static constexpr std::array<std::string_view, 2> kParamKeys = {{"name", "type"}};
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
        p_ok = decode_type_field_l3(view, *p_ofs, kL3Type, p_path, decl.type, diags) && p_ok;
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
        const bool keys_ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string name;
        if (!decode_required_string_l3(view, obj_ofs, kL3Name, path, name, diags)) {
            return false;
        }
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
                "Unknown unary operator '" + op_str + "'", "neg | not", op_str, kUnaryOpVocab));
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
        static constexpr std::array<std::string_view, 3> kKeys = {{"kind", "callee_id", "args"}};
        bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
        std::string callee_id;
        if (!decode_required_string_l3(view, obj_ofs, kL3CalleeId, path, callee_id, diags)) {
            return false;
        }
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
        out = Expr::make_call(std::move(callee_id), std::move(args));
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
        ok = decode_type_field_l3(view, obj_ofs, kL3Type, path, stmt.type, diags) && ok;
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

    diags.push_back(make_diag(
        ErrorCode::UnknownOp, "UnknownStmtKind", path + ".kind",
        "Unknown statement kind '" + kind + "'", "valid Stmt kind", kind, kStmtKindVocab));
    return false;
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
    static constexpr std::array<std::string_view, 7> kKeys = {
        {"id", "c_name", "params", "ret_type", "effects", "requires", "ensures"}};
    bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
    ok = decode_required_string_l3(view, obj_ofs, kL3Id, path, out.id, diags) && ok;
    ok = decode_required_string_l3(view, obj_ofs, kL3CName, path, out.c_name, diags) && ok;
    ok = decode_params_l3(ctx, obj_ofs, path, out.params) && ok;
    ok = decode_type_field_l3(view, obj_ofs, kL3RetType, path, out.ret_type, diags) && ok;
    ok = decode_effects_l3(ctx, obj_ofs, path, out.effects) && ok;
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
    static constexpr std::array<std::string_view, 10> kKeys = {{
        "id", "name", "export_c", "params", "ret_type",
        "effects", "origin", "requires", "ensures", "body",
    }};
    bool ok = reject_unknown_keys_l3(view, obj_ofs, kKeys, path, diags);
    ok = decode_required_string_l3(view, obj_ofs, kL3Id, path, out.id, diags) && ok;
    ok = decode_required_string_l3(view, obj_ofs, kL3Name, path, out.name, diags) && ok;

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

    ok = decode_params_l3(ctx, obj_ofs, path, out.params) && ok;
    ok = decode_type_field_l3(view, obj_ofs, kL3RetType, path, out.ret_type, diags) && ok;
    ok = decode_effects_l3(ctx, obj_ofs, path, out.effects) && ok;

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

    auto decode_expr_list_l3 = [&](const lite3cpp::HashedKey& field_key,
                                   std::vector<Expr>& target) {
        const lite3cpp::Type lt = view.get_type_noexcept(obj_ofs, field_key);
        if (lt == lite3cpp::Type::Invalid || lt == lite3cpp::Type::Null) {
            return;
        }
        const std::string list_path = path + "." + std::string(field_key.key);
        const auto arr_ofs = view.try_get_arr(obj_ofs, field_key);
        if (!arr_ofs.has_value()) {
            diags.push_back(make_diag(
                ErrorCode::AttrTypeMismatch, "TypeMismatch", list_path,
                "Field '" + std::string(field_key.key) + "' must be an array",
                "array<Expr>", std::string(l3_type_name(lt))));
            ok = false;
            return;
        }
        const uint32_t count = view.arr_size(*arr_ofs);
        if (count > ctx.max_obj_array_elems) {
            diags.push_back(make_diag(
                ErrorCode::WireDecodeError, "MalformedLite3", list_path,
                "Corrupted Lite3 array length"));
            ok = false;
            return;
        }
        target.reserve(std::min<size_t>(count, 64));
        for (uint32_t i = 0; i < count; ++i) {
            if (ctx.diag_limit_reached()) {
                ok = false;
                return;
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
    };

    decode_expr_list_l3(kL3Requires, out.requires_exprs);
    decode_expr_list_l3(kL3Ensures, out.ensures_exprs);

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

    static constexpr std::array<std::string_view, 5> kRootKeys = {
        {"ir_version", "module_name", "externs", "functions", "tests"}};
    reject_unknown_keys_l3(view, 0, kRootKeys, "$", res.diagnostics);

    const lite3cpp::Type ver_t = view.get_type_noexcept(0, kL3IrVersion);
    if (ver_t == lite3cpp::Type::Invalid) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::MissingRequiredAttr, "MissingField", "$.ir_version",
            "Missing required field 'ir_version'", "1 | 2"));
    } else {
        const auto ver = view.try_get_i64(0, kL3IrVersion);
        if (!ver.has_value() || (*ver != 1 && *ver != 2)) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::EnumConstraintViolation, "UnsupportedIrVersion", "$.ir_version",
                "Unsupported TelosIR version; expected 1 or 2", "1 | 2",
                ver.has_value() ? std::to_string(*ver) : std::string(l3_type_name(ver_t))));
        } else {
            res.value.ir_version = static_cast<uint32_t>(*ver);
        }
    }

    decode_required_string_l3(view, 0, kL3ModuleName, "$", res.value.module_name, res.diagnostics);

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

    static constexpr std::array<std::string_view, 5> kRootKeys = {
        {"ir_version", "module_name", "externs", "functions", "tests"}};
    reject_unknown_keys(root, kRootKeys, "$", res.diagnostics);

    auto ver_it = root.find("ir_version");
    if (ver_it == root.end()) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::MissingRequiredAttr,
            "MissingField",
            "$.ir_version",
            "Missing required field 'ir_version'",
            "1 | 2"));
    } else if (!ver_it->is_number_integer()) {
        res.diagnostics.push_back(make_diag(
            ErrorCode::EnumConstraintViolation,
            "UnsupportedIrVersion",
            "$.ir_version",
            "Unsupported TelosIR version; expected 1 or 2",
            "1 | 2",
            ver_it->dump()));
    } else {
        const bool is_v1 = ver_it->is_number_unsigned() ? (ver_it->get<uint64_t>() == 1)
                                                        : (ver_it->get<int64_t>() == 1);
        const bool is_v2 = ver_it->is_number_unsigned() ? (ver_it->get<uint64_t>() == 2)
                                                        : (ver_it->get<int64_t>() == 2);
        if (!is_v1 && !is_v2) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "UnsupportedIrVersion",
                "$.ir_version",
                "Unsupported TelosIR version; expected 1 or 2",
                "1 | 2",
                ver_it->dump()));
        } else {
            res.value.ir_version = is_v2 ? 2U : 1U;
        }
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

    res.ok = res.diagnostics.empty();
    if (!res.ok) {
        res.value = TelosModule{};
    }
    return res;
}

CodecResult<lite3cpp::Buffer> encode_lite3(const TelosModule& mod) {
    CodecResult<lite3cpp::Buffer> res;
    try {
        lite3cpp::Buffer buf(1024);
        buf.init_object();
        buf.set_i64(0, kL3IrVersion, static_cast<int64_t>(mod.ir_version));
        buf.set_str(0, kL3ModuleName, mod.module_name);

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
                                res.diagnostics)) {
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

    static constexpr std::array<std::string_view, 6> kPatchKeys = {
        {"upsert_externs", "upsert_functions", "remove_symbol_ids", "rename_symbols",
         "upsert_tests", "remove_test_ids"}};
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

    res.ok = res.diagnostics.empty();
    if (!res.ok) {
        res.value = TelosPatch{};
    }
    return res;
}

}  // namespace telos
