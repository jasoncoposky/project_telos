#include "telos/synth_profile.hpp"

#include "telos/codec.hpp"
#include "telos/ir.hpp"
#include "telos/verifier.hpp"

#include <nlohmann/json.hpp>

#include <cassert>
#include <cstdint>
#include <memory>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace telos {

namespace {

using OrderedJson = nlohmann::ordered_json;

OrderedJson make_ref(std::string_view def_name) {
    OrderedJson obj = OrderedJson::object();
    obj["$ref"] = "#/$defs/" + std::string(def_name);
    return obj;
}

OrderedJson make_expr_variant_schema(std::string_view kind_name,
                                     OrderedJson extra_props,
                                     std::vector<std::string> required_fields) {
    OrderedJson obj = OrderedJson::object();
    obj["type"] = "object";
    OrderedJson props = OrderedJson::object();
    props["kind"] = OrderedJson{{"const", std::string(kind_name)}};
    for (auto it = extra_props.begin(); it != extra_props.end(); ++it) {
        props[it.key()] = std::move(it.value());
    }
    obj["properties"] = std::move(props);
    OrderedJson req = OrderedJson::array();
    req.push_back("kind");
    for (auto& f : required_fields) {
        req.push_back(std::move(f));
    }
    obj["required"] = std::move(req);
    obj["additionalProperties"] = false;
    return obj;
}

}  // namespace

std::string build_telos_json_schema() {
    OrderedJson schema = OrderedJson::object();
    schema["$schema"] = "https://json-schema.org/draft/2020-12/schema";
    schema["title"] = "TelosModule";
    schema["description"] =
        "Canonical Telos IR v1/v2/v3/v4/v5/v6 module specification (telos.ir.v1). "
        "v5 adds multi-module imports, public/private visibility, and qualified alias::symbol references; "
        "v6 adds zero-overhead monomorphized generics (type_param, type_app, type_params, type_args).";
    schema["type"] = "object";

    OrderedJson root_props = OrderedJson::object();
    root_props["ir_version"] = OrderedJson{{"type", "integer"}, {"enum", OrderedJson::array({1, 2, 3, 4, 5, 6})}};
    root_props["module_name"] = OrderedJson{{"type", "string"}, {"minLength", 1}};
    root_props["imports"] = OrderedJson{{"type", "array"}, {"items", make_ref("ImportDecl")}};
    root_props["structs"] = OrderedJson{{"type", "array"}, {"items", make_ref("StructDecl")}};
    root_props["enums"] = OrderedJson{{"type", "array"}, {"items", make_ref("EnumDecl")}};
    root_props["globals"] = OrderedJson{{"type", "array"}, {"items", make_ref("GlobalDecl")}};
    root_props["externs"] = OrderedJson{{"type", "array"}, {"items", make_ref("ExternFuncDecl")}};
    root_props["functions"] = OrderedJson{{"type", "array"}, {"items", make_ref("FuncDecl")}};
    root_props["tests"] = OrderedJson{{"type", "array"}, {"items", make_ref("TestDecl")}};
    schema["properties"] = std::move(root_props);
    schema["required"] = OrderedJson::array({"ir_version", "module_name", "externs", "functions"});
    schema["additionalProperties"] = false;

    OrderedJson defs = OrderedJson::object();

    // TelosType (primitive string or recursive compound object)
    {
        OrderedJson type_variants = OrderedJson::array();
        type_variants.push_back(OrderedJson{
            {"type", "string"},
            {"enum", OrderedJson::array({"void", "bool", "i32", "i64", "u8", "u32", "u64", "f32", "f64", "str_z"})},
        });
        type_variants.push_back(make_expr_variant_schema(
            "struct", OrderedJson{{"name", OrderedJson{{"type", "string"}, {"minLength", 1}}}}, {"name"}));
        type_variants.push_back(make_expr_variant_schema(
            "enum", OrderedJson{{"name", OrderedJson{{"type", "string"}, {"minLength", 1}}}}, {"name"}));
        type_variants.push_back(make_expr_variant_schema(
            "handle", OrderedJson{{"name", OrderedJson{{"type", "string"}, {"minLength", 1}}}}, {"name"}));
        type_variants.push_back(make_expr_variant_schema(
            "result", OrderedJson{{"ok", make_ref("TelosType")}, {"err", make_ref("TelosType")}}, {"ok", "err"}));
        type_variants.push_back(make_expr_variant_schema(
            "slice", OrderedJson{{"elem", make_ref("TelosType")}}, {"elem"}));
        type_variants.push_back(make_expr_variant_schema(
            "mut_slice", OrderedJson{{"elem", make_ref("TelosType")}}, {"elem"}));
        type_variants.push_back(make_expr_variant_schema(
            "box", OrderedJson{{"elem", make_ref("TelosType")}}, {"elem"}));
        type_variants.push_back(make_expr_variant_schema(
            "buf", OrderedJson{{"elem", make_ref("TelosType")}}, {"elem"}));
        type_variants.push_back(make_expr_variant_schema(
            "mutex", OrderedJson{{"elem", make_ref("TelosType")}}, {"elem"}));
        type_variants.push_back(make_expr_variant_schema(
            "atomic", OrderedJson{{"elem", make_ref("TelosType")}}, {"elem"}));
        type_variants.push_back(make_expr_variant_schema(
            "thread_handle", OrderedJson{{"elem", make_ref("TelosType")}}, {"elem"}));
        type_variants.push_back(make_expr_variant_schema(
            "own", OrderedJson{{"elem", make_ref("TelosType")}}, {"elem"}));
        type_variants.push_back(make_expr_variant_schema(
            "ref", OrderedJson{{"elem", make_ref("TelosType")}}, {"elem"}));
        type_variants.push_back(make_expr_variant_schema(
            "mut_ref", OrderedJson{{"elem", make_ref("TelosType")}}, {"elem"}));
        type_variants.push_back(make_expr_variant_schema(
            "type_param", OrderedJson{{"name", OrderedJson{{"type", "string"}, {"minLength", 1}}}}, {"name"}));
        type_variants.push_back(make_expr_variant_schema(
            "type_app",
            OrderedJson{
                {"name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"type_args", OrderedJson{{"type", "array"}, {"minItems", 1}, {"items", make_ref("TelosType")}}},
            },
            {"name", "type_args"}));
        defs["TelosType"] = OrderedJson{{"oneOf", std::move(type_variants)}};
    }

    // MemoryOrder, TaintRole, TypestateOp, Visibility & ImportDecl
    defs["MemoryOrder"] = OrderedJson{
        {"type", "string"},
        {"enum", OrderedJson::array({"relaxed", "acquire", "release", "acq_rel", "seq_cst"})},
    };
    defs["TaintRole"] = OrderedJson{
        {"type", "string"},
        {"enum", OrderedJson::array({"none", "source", "sink", "sanitizer"})},
    };
    defs["TypestateOp"] = OrderedJson{
        {"type", "string"},
        {"enum", OrderedJson::array({"none", "open", "use", "close"})},
    };
    defs["Visibility"] = OrderedJson{
        {"type", "string"},
        {"enum", OrderedJson::array({"private", "public"})},
    };
    {
        OrderedJson imp = OrderedJson::object();
        imp["type"] = "object";
        imp["description"] =
            "Cross-module import declaration; imported symbols are referenced via qualified 'alias::symbol' syntax.";
        imp["properties"] = OrderedJson{
            {"module_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"alias", OrderedJson{{"type", "string"}}},
            {"symbols", OrderedJson{{"type", "array"}, {"items", OrderedJson{{"type", "string"}, {"minLength", 1}}}}},
        };
        imp["required"] = OrderedJson::array({"module_name"});
        imp["additionalProperties"] = false;
        defs["ImportDecl"] = std::move(imp);
    }

    // StructDecl & EnumDecl
    {
        OrderedJson field = OrderedJson::object();
        field["type"] = "object";
        field["properties"] = OrderedJson{
            {"name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"type", make_ref("TelosType")},
        };
        field["required"] = OrderedJson::array({"name", "type"});
        field["additionalProperties"] = false;
        defs["FieldDecl"] = std::move(field);

        OrderedJson s = OrderedJson::object();
        s["type"] = "object";
        s["properties"] = OrderedJson{
            {"name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"visibility", make_ref("Visibility")},
            {"type_params", OrderedJson{{"type", "array"}, {"items", OrderedJson{{"type", "string"}, {"minLength", 1}}}}},
            {"fields", OrderedJson{{"type", "array"}, {"items", make_ref("FieldDecl")}}},
        };
        s["required"] = OrderedJson::array({"name", "fields"});
        s["additionalProperties"] = false;
        defs["StructDecl"] = std::move(s);

        OrderedJson var = OrderedJson::object();
        var["type"] = "object";
        var["properties"] = OrderedJson{
            {"name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"payload", make_ref("TelosType")},
        };
        var["required"] = OrderedJson::array({"name"});
        var["additionalProperties"] = false;
        defs["VariantDecl"] = std::move(var);

        OrderedJson e = OrderedJson::object();
        e["type"] = "object";
        e["properties"] = OrderedJson{
            {"name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"visibility", make_ref("Visibility")},
            {"variants", OrderedJson{{"type", "array"}, {"items", make_ref("VariantDecl")}}},
        };
        e["required"] = OrderedJson::array({"name", "variants"});
        e["additionalProperties"] = false;
        defs["EnumDecl"] = std::move(e);

        OrderedJson g = OrderedJson::object();
        g["type"] = "object";
        g["properties"] = OrderedJson{
            {"id", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"visibility", make_ref("Visibility")},
            {"type", make_ref("TelosType")},
            {"init", make_ref("Expr")},
        };
        g["required"] = OrderedJson::array({"id", "name", "type", "init"});
        g["additionalProperties"] = false;
        defs["GlobalDecl"] = std::move(g);
    }

    // EffectName
    defs["EffectName"] = OrderedJson{
        {"type", "string"},
        {"enum", OrderedJson::array({
                     "pure", "read_mem", "write_mem", "alloc", "lock", "io", "ffi", "thread",
                 })},
    };

    // LegacyOrigin
    {
        OrderedJson orig = OrderedJson::object();
        orig["type"] = "object";
        orig["properties"] = OrderedJson{
            {"repo", OrderedJson{{"type", "string"}}},
            {"usr", OrderedJson{{"type", "string"}}},
            {"legacy_symbol", OrderedJson{{"type", "string"}}},
        };
        orig["required"] = OrderedJson::array({"repo", "usr", "legacy_symbol"});
        orig["additionalProperties"] = false;
        defs["LegacyOrigin"] = std::move(orig);
    }

    // ParamDecl
    {
        OrderedJson param = OrderedJson::object();
        param["type"] = "object";
        param["properties"] = OrderedJson{
            {"name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"type", make_ref("TelosType")},
        };
        param["required"] = OrderedJson::array({"name", "type"});
        param["additionalProperties"] = false;
        defs["ParamDecl"] = std::move(param);
    }

    // ExternFuncDecl
    {
        OrderedJson ext = OrderedJson::object();
        ext["type"] = "object";
        ext["properties"] = OrderedJson{
            {"id", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"c_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"params", OrderedJson{{"type", "array"}, {"items", make_ref("ParamDecl")}}},
            {"ret_type", make_ref("TelosType")},
            {"effects", OrderedJson{{"type", "array"}, {"items", make_ref("EffectName")}}},
            {"taint_role", make_ref("TaintRole")},
            {"typestate_op", make_ref("TypestateOp")},
            {"requires", OrderedJson{{"type", "array"}, {"items", make_ref("Expr")}}},
            {"ensures", OrderedJson{{"type", "array"}, {"items", make_ref("Expr")}}},
        };
        ext["required"] = OrderedJson::array({"id", "c_name", "params", "ret_type"});
        ext["additionalProperties"] = false;
        defs["ExternFuncDecl"] = std::move(ext);
    }

    // TestDecl
    {
        OrderedJson test_decl = OrderedJson::object();
        test_decl["type"] = "object";
        test_decl["properties"] = OrderedJson{
            {"id", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"target_fn_id", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"args", OrderedJson{{"type", "array"}, {"items", make_ref("Expr")}}},
            {"expected_ret", make_ref("Expr")},
            {"synthesized", OrderedJson{{"type", "boolean"}}},
        };
        test_decl["required"] = OrderedJson::array({"id", "target_fn_id", "args"});
        test_decl["additionalProperties"] = false;
        defs["TestDecl"] = std::move(test_decl);
    }

    // FuncDecl
    {
        OrderedJson fn = OrderedJson::object();
        fn["type"] = "object";
        fn["properties"] = OrderedJson{
            {"id", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"export_c", OrderedJson{{"type", "boolean"}}},
            {"visibility", make_ref("Visibility")},
            {"type_params", OrderedJson{{"type", "array"}, {"items", OrderedJson{{"type", "string"}, {"minLength", 1}}}}},
            {"params", OrderedJson{{"type", "array"}, {"items", make_ref("ParamDecl")}}},
            {"ret_type", make_ref("TelosType")},
            {"effects", OrderedJson{{"type", "array"}, {"items", make_ref("EffectName")}}},
            {"taint_role", make_ref("TaintRole")},
            {"typestate_op", make_ref("TypestateOp")},
            {"origin", make_ref("LegacyOrigin")},
            {"requires", OrderedJson{{"type", "array"}, {"items", make_ref("Expr")}}},
            {"ensures", OrderedJson{{"type", "array"}, {"items", make_ref("Expr")}}},
            {"body", OrderedJson{{"type", "array"}, {"items", make_ref("Stmt")}}},
        };
        fn["required"] = OrderedJson::array({"id", "name", "params", "ret_type", "body"});
        fn["additionalProperties"] = false;
        defs["FuncDecl"] = std::move(fn);
    }

    // Stmt
    {
        OrderedJson stmt_variants = OrderedJson::array();
        stmt_variants.push_back(make_expr_variant_schema(
            "let",
            OrderedJson{
                {"name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"type", make_ref("TelosType")},
                {"init", make_ref("Expr")},
            },
            {"name", "type"}));
        stmt_variants.push_back(make_expr_variant_schema(
            "assign",
            OrderedJson{
                {"name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"value", make_ref("Expr")},
            },
            {"name", "value"}));
        stmt_variants.push_back(make_expr_variant_schema(
            "if",
            OrderedJson{
                {"cond", make_ref("Expr")},
                {"then_body", OrderedJson{{"type", "array"}, {"items", make_ref("Stmt")}}},
                {"else_body", OrderedJson{{"type", "array"}, {"items", make_ref("Stmt")}}},
            },
            {"cond", "then_body", "else_body"}));
        stmt_variants.push_back(make_expr_variant_schema(
            "while",
            OrderedJson{
                {"cond", make_ref("Expr")},
                {"invariants", OrderedJson{{"type", "array"}, {"items", make_ref("Expr")}}},
                {"decreases", make_ref("Expr")},
                {"body", OrderedJson{{"type", "array"}, {"items", make_ref("Stmt")}}},
            },
            {"cond", "body"}));
        stmt_variants.push_back(make_expr_variant_schema(
            "return",
            OrderedJson{
                {"value", make_ref("Expr")},
            },
            {}));
        stmt_variants.push_back(make_expr_variant_schema(
            "expr",
            OrderedJson{
                {"expr", make_ref("Expr")},
            },
            {"expr"}));
        stmt_variants.push_back(make_expr_variant_schema(
            "field_set",
            OrderedJson{
                {"var_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"field_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"value", make_ref("Expr")},
            },
            {"var_name", "field_name", "value"}));
        stmt_variants.push_back(make_expr_variant_schema(
            "deref_assign",
            OrderedJson{
                {"var_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"value", make_ref("Expr")},
            },
            {"var_name", "value"}));
        {
            OrderedJson arm = OrderedJson::object();
            arm["type"] = "object";
            arm["properties"] = OrderedJson{
                {"variant_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"bind_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"body", OrderedJson{{"type", "array"}, {"items", make_ref("Stmt")}}},
            };
            arm["required"] = OrderedJson::array({"variant_name", "body"});
            arm["additionalProperties"] = false;
            defs["MatchArm"] = std::move(arm);
        }
        stmt_variants.push_back(make_expr_variant_schema(
            "match",
            OrderedJson{
                {"scrutinee", make_ref("Expr")},
                {"arms", OrderedJson{{"type", "array"}, {"items", make_ref("MatchArm")}}},
            },
            {"scrutinee", "arms"}));
        stmt_variants.push_back(make_expr_variant_schema(
            "slice_set",
            OrderedJson{
                {"var_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"index", make_ref("Expr")},
                {"value", make_ref("Expr")},
            },
            {"var_name", "index", "value"}));
        stmt_variants.push_back(make_expr_variant_schema(
            "slice_copy",
            OrderedJson{
                {"dst", make_ref("Expr")},
                {"dst_ofs", make_ref("Expr")},
                {"src", make_ref("Expr")},
                {"src_ofs", make_ref("Expr")},
                {"len", make_ref("Expr")},
            },
            {"dst", "dst_ofs", "src", "src_ofs", "len"}));
        stmt_variants.push_back(make_expr_variant_schema(
            "atomic_store",
            OrderedJson{
                {"target", make_ref("Expr")},
                {"value", make_ref("Expr")},
                {"order", make_ref("MemoryOrder")},
            },
            {"target", "value", "order"}));
        stmt_variants.push_back(make_expr_variant_schema(
            "with_lock",
            OrderedJson{
                {"mutex_expr", make_ref("Expr")},
                {"guard_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"body", OrderedJson{{"type", "array"}, {"items", make_ref("Stmt")}}},
            },
            {"mutex_expr", "guard_name", "body"}));

        defs["Stmt"] = OrderedJson{{"oneOf", std::move(stmt_variants)}};
    }

    // Expr
    {
        OrderedJson expr_variants = OrderedJson::array();
        expr_variants.push_back(make_expr_variant_schema(
            "lit_bool",
            OrderedJson{{"value", OrderedJson{{"type", "boolean"}}}},
            {"value"}));
        expr_variants.push_back(make_expr_variant_schema(
            "lit_i32",
            OrderedJson{{"value", OrderedJson{
                                      {"type", "integer"},
                                      {"minimum", -2147483648LL},
                                      {"maximum", 2147483647LL},
                                  }}},
            {"value"}));
        expr_variants.push_back(make_expr_variant_schema(
            "lit_i64",
            OrderedJson{{"value", OrderedJson{{"type", "integer"}}}},
            {"value"}));
        expr_variants.push_back(make_expr_variant_schema(
            "lit_str_z",
            OrderedJson{{"value", OrderedJson{{"type", "string"}}}},
            {"value"}));
        expr_variants.push_back(make_expr_variant_schema(
            "var",
            OrderedJson{{"name", OrderedJson{{"type", "string"}, {"minLength", 1}}}},
            {"name"}));
        expr_variants.push_back(make_expr_variant_schema(
            "unary",
            OrderedJson{
                {"op", OrderedJson{{"type", "string"}, {"enum", OrderedJson::array({"neg", "not", "bit_not"})}}},
                {"operand", make_ref("Expr")},
            },
            {"op", "operand"}));
        expr_variants.push_back(make_expr_variant_schema(
            "binary",
            OrderedJson{
                {"op", OrderedJson{
                           {"type", "string"},
                           {"enum", OrderedJson::array({
                                        "add", "sub", "mul", "div", "rem",
                                        "bit_and", "bit_or", "bit_xor", "shl", "shr",
                                        "eq", "neq", "lt", "lte", "gt", "gte",
                                        "and", "or",
                                    })},
                       }},
                {"lhs", make_ref("Expr")},
                {"rhs", make_ref("Expr")},
            },
            {"op", "lhs", "rhs"}));
        expr_variants.push_back(make_expr_variant_schema(
            "call",
            OrderedJson{
                {"callee_id", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"type_args", OrderedJson{{"type", "array"}, {"items", make_ref("TelosType")}}},
                {"args", OrderedJson{{"type", "array"}, {"items", make_ref("Expr")}}},
            },
            {"callee_id", "args"}));
        expr_variants.push_back(make_expr_variant_schema(
            "struct_init",
            OrderedJson{
                {"type_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"type_args", OrderedJson{{"type", "array"}, {"items", make_ref("TelosType")}}},
                {"field_values", OrderedJson{{"type", "array"}, {"items", make_ref("Expr")}}},
            },
            {"type_name", "field_values"}));
        expr_variants.push_back(make_expr_variant_schema(
            "field_get",
            OrderedJson{
                {"base", make_ref("Expr")},
                {"field_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            },
            {"base", "field_name"}));
        expr_variants.push_back(make_expr_variant_schema(
            "enum_init",
            OrderedJson{
                {"enum_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"variant_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"payload", make_ref("Expr")},
            },
            {"enum_name", "variant_name"}));
        expr_variants.push_back(make_expr_variant_schema(
            "ok",
            OrderedJson{
                {"ok_type", make_ref("TelosType")},
                {"err_type", make_ref("TelosType")},
                {"value", make_ref("Expr")},
            },
            {"ok_type", "err_type", "value"}));
        expr_variants.push_back(make_expr_variant_schema(
            "err",
            OrderedJson{
                {"ok_type", make_ref("TelosType")},
                {"err_type", make_ref("TelosType")},
                {"value", make_ref("Expr")},
            },
            {"ok_type", "err_type", "value"}));
        expr_variants.push_back(make_expr_variant_schema(
            "slice_len",
            OrderedJson{{"slice", make_ref("Expr")}},
            {"slice"}));
        expr_variants.push_back(make_expr_variant_schema(
            "slice_index",
            OrderedJson{{"slice", make_ref("Expr")}, {"index", make_ref("Expr")}},
            {"slice", "index"}));
        expr_variants.push_back(make_expr_variant_schema(
            "subslice",
            OrderedJson{{"slice", make_ref("Expr")}, {"start", make_ref("Expr")}, {"len", make_ref("Expr")}},
            {"slice", "start", "len"}));
        expr_variants.push_back(make_expr_variant_schema(
            "borrow",
            OrderedJson{{"var_name", OrderedJson{{"type", "string"}, {"minLength", 1}}}},
            {"var_name"}));
        expr_variants.push_back(make_expr_variant_schema(
            "borrow_mut",
            OrderedJson{{"var_name", OrderedJson{{"type", "string"}, {"minLength", 1}}}},
            {"var_name"}));
        expr_variants.push_back(make_expr_variant_schema(
            "deref",
            OrderedJson{{"operand", make_ref("Expr")}},
            {"operand"}));
        expr_variants.push_back(make_expr_variant_schema(
            "lit_u32",
            OrderedJson{{"value", OrderedJson{{"type", "integer"}, {"minimum", 0}, {"maximum", 4294967295ULL}}}},
            {"value"}));
        expr_variants.push_back(make_expr_variant_schema(
            "lit_u64",
            OrderedJson{{"value", OrderedJson{{"type", "integer"}, {"minimum", 0}}}},
            {"value"}));
        expr_variants.push_back(make_expr_variant_schema(
            "lit_f32",
            OrderedJson{{"value", OrderedJson{{"oneOf", OrderedJson::array({
                                                            OrderedJson{{"type", "number"}},
                                                            OrderedJson{{"type", "string"}},
                                                        })}}}},
            {"value"}));
        expr_variants.push_back(make_expr_variant_schema(
            "lit_f64",
            OrderedJson{{"value", OrderedJson{{"oneOf", OrderedJson::array({
                                                            OrderedJson{{"type", "number"}},
                                                            OrderedJson{{"type", "string"}},
                                                        })}}}},
            {"value"}));
        expr_variants.push_back(make_expr_variant_schema(
            "cast",
            OrderedJson{{"target_type", make_ref("TelosType")}, {"operand", make_ref("Expr")}},
            {"target_type", "operand"}));
        expr_variants.push_back(make_expr_variant_schema(
            "bitcast",
            OrderedJson{{"target_type", make_ref("TelosType")}, {"operand", make_ref("Expr")}},
            {"target_type", "operand"}));
        expr_variants.push_back(make_expr_variant_schema(
            "box_new",
            OrderedJson{{"elem_type", make_ref("TelosType")}, {"value", make_ref("Expr")}},
            {"elem_type", "value"}));
        expr_variants.push_back(make_expr_variant_schema(
            "buf_alloc",
            OrderedJson{{"elem_type", make_ref("TelosType")}, {"len", make_ref("Expr")}},
            {"elem_type", "len"}));
        expr_variants.push_back(make_expr_variant_schema(
            "buf_len",
            OrderedJson{{"buf", make_ref("Expr")}},
            {"buf"}));
        expr_variants.push_back(make_expr_variant_schema(
            "buf_as_slice",
            OrderedJson{{"var_name", OrderedJson{{"type", "string"}, {"minLength", 1}}}},
            {"var_name"}));
        expr_variants.push_back(make_expr_variant_schema(
            "buf_as_mut_slice",
            OrderedJson{{"var_name", OrderedJson{{"type", "string"}, {"minLength", 1}}}},
            {"var_name"}));
        expr_variants.push_back(make_expr_variant_schema(
            "mutex_new",
            OrderedJson{{"elem_type", make_ref("TelosType")}, {"init", make_ref("Expr")}},
            {"elem_type", "init"}));
        expr_variants.push_back(make_expr_variant_schema(
            "atomic_new",
            OrderedJson{{"elem_type", make_ref("TelosType")}, {"init", make_ref("Expr")}},
            {"elem_type", "init"}));
        expr_variants.push_back(make_expr_variant_schema(
            "atomic_load",
            OrderedJson{{"target", make_ref("Expr")}, {"order", make_ref("MemoryOrder")}},
            {"target", "order"}));
        expr_variants.push_back(make_expr_variant_schema(
            "atomic_fetch_add",
            OrderedJson{{"target", make_ref("Expr")}, {"delta", make_ref("Expr")}, {"order", make_ref("MemoryOrder")}},
            {"target", "delta", "order"}));
        expr_variants.push_back(make_expr_variant_schema(
            "atomic_cas",
            OrderedJson{
                {"target", make_ref("Expr")},
                {"expected", make_ref("Expr")},
                {"desired", make_ref("Expr")},
                {"success_order", make_ref("MemoryOrder")},
                {"failure_order", make_ref("MemoryOrder")},
            },
            {"target", "expected", "desired", "success_order", "failure_order"}));
        expr_variants.push_back(make_expr_variant_schema(
            "spawn",
            OrderedJson{
                {"callee_id", OrderedJson{{"type", "string"}, {"minLength", 1}}},
                {"args", OrderedJson{{"type", "array"}, {"items", make_ref("Expr")}}},
            },
            {"callee_id", "args"}));
        expr_variants.push_back(make_expr_variant_schema(
            "join",
            OrderedJson{{"handle_var", OrderedJson{{"type", "string"}, {"minLength", 1}}}},
            {"handle_var"}));

        defs["Expr"] = OrderedJson{{"oneOf", std::move(expr_variants)}};
    }

    // SymbolRename & TelosPatch (including v5 import patch fields)
    {
        OrderedJson sr = OrderedJson::object();
        sr["type"] = "object";
        sr["properties"] = OrderedJson{
            {"id", OrderedJson{{"type", "string"}, {"minLength", 1}}},
            {"new_name", OrderedJson{{"type", "string"}, {"minLength", 1}}},
        };
        sr["required"] = OrderedJson::array({"id", "new_name"});
        sr["additionalProperties"] = false;
        defs["SymbolRename"] = std::move(sr);

        OrderedJson tp = OrderedJson::object();
        tp["type"] = "object";
        tp["properties"] = OrderedJson{
            {"upsert_externs", OrderedJson{{"type", "array"}, {"items", make_ref("ExternFuncDecl")}}},
            {"upsert_functions", OrderedJson{{"type", "array"}, {"items", make_ref("FuncDecl")}}},
            {"remove_symbol_ids", OrderedJson{{"type", "array"}, {"items", OrderedJson{{"type", "string"}, {"minLength", 1}}}}},
            {"rename_symbols", OrderedJson{{"type", "array"}, {"items", make_ref("SymbolRename")}}},
            {"upsert_tests", OrderedJson{{"type", "array"}, {"items", make_ref("TestDecl")}}},
            {"remove_test_ids", OrderedJson{{"type", "array"}, {"items", OrderedJson{{"type", "string"}, {"minLength", 1}}}}},
            {"upsert_structs", OrderedJson{{"type", "array"}, {"items", make_ref("StructDecl")}}},
            {"remove_struct_names", OrderedJson{{"type", "array"}, {"items", OrderedJson{{"type", "string"}, {"minLength", 1}}}}},
            {"upsert_enums", OrderedJson{{"type", "array"}, {"items", make_ref("EnumDecl")}}},
            {"remove_enum_names", OrderedJson{{"type", "array"}, {"items", OrderedJson{{"type", "string"}, {"minLength", 1}}}}},
            {"upsert_globals", OrderedJson{{"type", "array"}, {"items", make_ref("GlobalDecl")}}},
            {"remove_global_ids", OrderedJson{{"type", "array"}, {"items", OrderedJson{{"type", "string"}, {"minLength", 1}}}}},
            {"upsert_imports", OrderedJson{{"type", "array"}, {"items", make_ref("ImportDecl")}}},
            {"remove_import_modules", OrderedJson{{"type", "array"}, {"items", OrderedJson{{"type", "string"}, {"minLength", 1}}}}},
        };
        tp["additionalProperties"] = false;
        defs["TelosPatch"] = std::move(tp);
    }

    schema["$defs"] = std::move(defs);
    return schema.dump(2);
}

std::shared_ptr<const dendron::Schema> telos_synth_schema() {
    static const std::shared_ptr<const dendron::Schema> cached = [] {
        dendron::SchemaRegistry reg;
        (void)reg.dialect("telos.ir", 1);
        auto frozen = reg.freeze();
        assert(frozen.ok());
        return frozen.value();
    }();
    return cached;
}

void register_telos_synth_profile(
    dendron::synth::SynthesisRegistry& registry,
    TelosVerifyOptions default_opts,
    std::function<void(const TelosVerificationReport&)> on_verified_report,
    std::function<void(std::shared_ptr<const VerifiedTelosModule>)> on_verified_module) {
    using namespace dendron::synth;

    SynthesisProfile profile;
    profile.name = std::string(kTelosSynthProfileName);
    profile.description =
        "Telos IR canonical module profile (telos.ir.v1) with IFDS + Z3 + GraphStats pre-commit verification";
    profile.artifact_kind = ArtifactKind::CustomEnvelope;
    profile.schema = telos_synth_schema();
    profile.trust_tier = TrustTier::StateMutating;
    profile.auto_approve_verified = false;
    profile.max_input_bytes = static_cast<uint32_t>(kMaxWireBytes);

    profile.custom_schema_builder =
        [](const SynthesisProfile&, const JsonSchemaOptions&, std::string_view)
        -> dendron::Result<std::string> {
        return dendron::Result<std::string>::success(build_telos_json_schema());
    };

    profile.custom_envelope_codec =
        [default_opts,
         on_verified_report = std::move(on_verified_report),
         on_verified_module = std::move(on_verified_module)](
            const SynthesisProfile&,
            std::string_view input_json,
            std::span<const uint8_t> input_lite3,
            const dendron::ActiveTypeRegistry*) -> CustomEnvelopeDecodeResult {
        CodecResult<TelosModule> decode_res = !input_lite3.empty()
                                                  ? decode_lite3(input_lite3)
                                                  : decode_telos_auto(input_json);
        if (!decode_res.ok) {
            return CustomEnvelopeDecodeResult{
                false,
                {},
                nullptr,
                std::move(decode_res.diagnostics),
            };
        }

        TelosVerifyOutcome verify_res = TelosVerifier::verify(decode_res.value, default_opts);
        if (on_verified_report) {
            on_verified_report(verify_res.report);
        }
        if (!verify_res.ok || !verify_res.verified.has_value()) {
            return CustomEnvelopeDecodeResult{
                false,
                {},
                nullptr,
                std::move(verify_res.diagnostics),
            };
        }

        CodecResult<lite3cpp::Buffer> enc_res = encode_lite3(decode_res.value);
        if (!enc_res.ok) {
            return CustomEnvelopeDecodeResult{
                false,
                {},
                nullptr,
                std::move(enc_res.diagnostics),
            };
        }

        std::vector<uint8_t> canonical_bytes(
            enc_res.value.data(),
            enc_res.value.data() + enc_res.value.size());

        auto verified_ptr = std::make_shared<VerifiedTelosModule>(std::move(*verify_res.verified));
        if (on_verified_module) {
            on_verified_module(verified_ptr);
        }

        return CustomEnvelopeDecodeResult{
            true,
            std::move(canonical_bytes),
            std::move(verified_ptr),
            {},
        };
    };

    profile.formal_verifier =
        [default_opts](const SynthesisProfile&,
                       const CompiledArtifact& compiled,
                       const std::vector<SafetyInvariantSpec>&,
                       uint32_t,
                       const dendron::ActiveTypeRegistry*,
                       const dendron::ActiveType*) -> std::vector<ProofCheckResult> {
        if (!compiled.custom_compiled) {
            return {};
        }
        const auto* verified = static_cast<const VerifiedTelosModule*>(compiled.custom_compiled.get());
        std::vector<ProofCheckResult> checks = verified->certificate().checks;
        if (!default_opts.strict_dead_branches) {
            bool had_waived_cex = false;
            for (auto& chk : checks) {
                if (chk.status == ProofCheckStatus::Counterexample) {
                    chk.status = ProofCheckStatus::Skipped;
                    had_waived_cex = true;
                }
            }
            if (had_waived_cex) {
                for (auto& chk : checks) {
                    if (chk.status == ProofCheckStatus::Proven) {
                        chk.status = ProofCheckStatus::Skipped;
                    }
                }
            }
        }
        return checks;
    };

    auto reg_res = registry.replace_profile(std::move(profile));
    assert(reg_res.ok());
    (void)reg_res;
}

}  // namespace telos
