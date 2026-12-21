#include "telos/codec.hpp"
#include "telos/ir.hpp"

#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <string_view>
#include <vector>

namespace {

int g_passed = 0;
int g_failed = 0;

void check(bool cond, std::string_view expr, const char* file, int line) {
    if (cond) {
        ++g_passed;
    } else {
        ++g_failed;
        std::cerr << "[FAIL] " << file << ":" << line << ": " << expr << "\n";
    }
}

#define CHECK(expr) check(static_cast<bool>(expr), #expr, __FILE__, __LINE__)

telos::TelosModule make_complex_module() {
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 1;
    mod.module_name = "complex_suite";

    ExternFuncDecl ext_puts;
    ext_puts.id = "extern:puts";
    ext_puts.c_name = "puts";
    ext_puts.params = {ParamDecl{"s", TelosType{TypeKind::StrZ}}};
    ext_puts.ret_type = TelosType{TypeKind::I32};
    ext_puts.effects = EffectBits::Ffi | EffectBits::Io;
    mod.externs.push_back(std::move(ext_puts));

    ExternFuncDecl ext_pure;
    ext_pure.id = "extern:noop";
    ext_pure.c_name = "noop";
    ext_pure.params = {};
    ext_pure.ret_type = TelosType{TypeKind::Void};
    ext_pure.effects = EffectBits::Pure;
    mod.externs.push_back(std::move(ext_pure));

    FuncDecl fn;
    fn.id = "fn:eval_all";
    fn.name = "eval_all";
    fn.export_c = true;
    fn.params = {
        ParamDecl{"a", TelosType{TypeKind::I32}},
        ParamDecl{"b", TelosType{TypeKind::I64}},
        ParamDecl{"flag", TelosType{TypeKind::Bool}},
    };
    fn.ret_type = TelosType{TypeKind::I64};
    fn.effects = EffectBits::ReadMem | EffectBits::WriteMem | EffectBits::Alloc |
                 EffectBits::Lock | EffectBits::Io | EffectBits::Ffi;
    fn.origin = LegacyOrigin{
        "legacy/repo",
        "c:@F@eval_all#I#L#b#",
        "eval_all_legacy",
    };

    fn.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::Gte, Expr::make_var("a"), Expr::make_i32(-100)));
    fn.ensures_exprs.push_back(Expr::make_binary(
        BinaryOp::Neq, Expr::make_var("b"), Expr::make_i64(0)));

    // Let without init
    fn.body.push_back(Stmt::Let{"uninit_x", TelosType{TypeKind::I32}, std::nullopt});

    // Let with init covering Unary Neg and arithmetic BinaryOps
    Expr arith = Expr::make_binary(
        BinaryOp::Div,
        Expr::make_binary(
            BinaryOp::Mul,
            Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_i32(7)),
            Expr::make_binary(
                BinaryOp::Sub,
                Expr::make_unary(UnaryOp::Neg, Expr::make_i32(3)),
                Expr::make_i32(1))),
        Expr::make_i32(2));
    fn.body.push_back(Stmt::Let{"calc", TelosType{TypeKind::I32}, std::move(arith)});

    // Assign
    fn.body.push_back(Stmt::Assign{"uninit_x", Expr::make_var("calc")});

    // ExprStmt with Call and escaped string literal (quotes, backslash, newline, tab, cr, nul)
    std::string escaped_str = "line1\n\t\"quoted\"\\slash\r";
    escaped_str.push_back('\0');
    escaped_str.append("tail");
    fn.body.push_back(Stmt::ExprStmt{
        Expr::make_call("extern:puts", {Expr::make_str_z(escaped_str)}),
    });

    // If with all remaining BinaryOps (Eq, Neq, Lt, Lte, Gt, Gte, And, Or) + Unary Not + LitBool
    Expr cmp1 = Expr::make_binary(BinaryOp::Eq, Expr::make_var("a"), Expr::make_i32(1));
    Expr cmp2 = Expr::make_binary(BinaryOp::Neq, Expr::make_var("a"), Expr::make_i32(2));
    Expr cmp3 = Expr::make_binary(BinaryOp::Lt, Expr::make_var("b"), Expr::make_i64(100));
    Expr cmp4 = Expr::make_binary(BinaryOp::Lte, Expr::make_var("b"), Expr::make_i64(200));
    Expr cmp5 = Expr::make_binary(BinaryOp::Gt, Expr::make_var("b"), Expr::make_i64(-50));
    Expr cmp6 = Expr::make_binary(BinaryOp::Gte, Expr::make_var("b"), Expr::make_i64(-60));

    Expr cond = Expr::make_binary(
        BinaryOp::Or,
        Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::And, std::move(cmp1), std::move(cmp2)),
            Expr::make_binary(BinaryOp::And, std::move(cmp3), std::move(cmp4))),
        Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Or, std::move(cmp5), std::move(cmp6)),
            Expr::make_unary(
                UnaryOp::Not,
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("flag"), Expr::make_bool(false)))));

    std::vector<Stmt> then_body;
    then_body.push_back(Stmt::Return{Expr::make_i64(9000000000LL)});

    std::vector<Stmt> else_body;
    else_body.push_back(Stmt::If{
        Expr::make_bool(true),
        {Stmt::ExprStmt{Expr::make_call("extern:noop", {})}},
        {},  // empty else_body
    });
    else_body.push_back(Stmt::Return{Expr::make_var("b")});

    fn.body.push_back(Stmt::If{std::move(cond), std::move(then_body), std::move(else_body)});
    mod.functions.push_back(std::move(fn));

    // Void function with bare Return
    FuncDecl void_fn;
    void_fn.id = "fn:done";
    void_fn.name = "done";
    void_fn.export_c = false;
    void_fn.ret_type = TelosType{TypeKind::Void};
    void_fn.effects = EffectBits::Pure;
    void_fn.body.push_back(Stmt::Return{std::nullopt});
    mod.functions.push_back(std::move(void_fn));

    return mod;
}

void test_hello_world_json_roundtrip() {
    const auto hello = telos::make_hello_world_module();
    const std::string j1 = telos::encode_json(hello);
    const std::string j2 = telos::encode_json(hello);
    CHECK(!j1.empty());
    CHECK(j1 == j2);

    const auto decoded = telos::decode_json(j1);
    CHECK(decoded.ok);
    CHECK(decoded.diagnostics.empty());
    CHECK(decoded.value == hello);
    CHECK(telos::encode_json(decoded.value) == j1);

    // Pure effect normalization: ["pure"] decodes to EffectBits::Pure and re-encodes as []
    telos::TelosModule pure_mod;
    pure_mod.module_name = "pure_test";
    telos::FuncDecl f;
    f.id = "fn:p";
    f.name = "p";
    f.ret_type = telos::TelosType{telos::TypeKind::Void};
    f.effects = telos::EffectBits::Pure;
    f.body.push_back(telos::Stmt::Return{std::nullopt});
    pure_mod.functions.push_back(f);

    const std::string pure_json = R"({
        "ir_version": 1,
        "module_name": "pure_test",
        "externs": [],
        "functions": [{
            "id": "fn:p",
            "name": "p",
            "export_c": false,
            "params": [],
            "ret_type": "void",
            "effects": ["pure"],
            "body": [{"kind": "return"}]
        }]
    })";
    const auto dec_pure = telos::decode_json(pure_json);
    CHECK(dec_pure.ok);
    CHECK(dec_pure.value == pure_mod);
    CHECK(telos::encode_json(dec_pure.value).find("\"pure\"") == std::string::npos);
}

void test_hello_world_lite3_roundtrip() {
    const auto hello = telos::make_hello_world_module();
    const auto enc = telos::encode_lite3(hello);
    CHECK(enc.ok);
    CHECK(enc.diagnostics.empty());
    CHECK(enc.value.size() > 0);

    const auto dec_buf = telos::decode_lite3(enc.value);
    CHECK(dec_buf.ok);
    CHECK(dec_buf.diagnostics.empty());
    CHECK(dec_buf.value == hello);

    std::span<const uint8_t> raw_bytes(enc.value.data(), enc.value.size());
    const auto dec_span = telos::decode_lite3(raw_bytes);
    CHECK(dec_span.ok);
    CHECK(dec_span.diagnostics.empty());
    CHECK(dec_span.value == hello);
}

void test_hello_world_sexpr_roundtrip() {
    const auto hello = telos::make_hello_world_module();
    const std::string sexpr = telos::encode_sexpr(hello);
    CHECK(!sexpr.empty());

    const auto dec_roundtrip = telos::decode_sexpr(sexpr);
    CHECK(dec_roundtrip.ok);
    CHECK(dec_roundtrip.diagnostics.empty());
    CHECK(dec_roundtrip.value == hello);

    // Exact canonical spec literal must match encode_sexpr(hello) AND parse to hello
    const std::string_view exact_spec_sexpr =
        "(module \"hello\"\n"
        "  (extern \"extern:puts\" (c_name \"puts\") (params (s str_z)) (ret i32) (effects ffi io))\n"
        "  (fn \"fn:main\" (name \"main\") (export_c true) (params) (ret i32) (effects ffi io)\n"
        "    (body\n"
        "      (expr (call \"extern:puts\" (str_z \"Hello, World!\")))\n"
        "      (ret (i32 0)))))";
    CHECK(sexpr == exact_spec_sexpr);

    // Also parse with leading ';' comment
    const std::string_view spec_literal = R"lisp(
; Canonical Telos Hello, World! module
(module "hello"
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:main" (name "main") (export_c true) (params) (ret i32) (effects ffi io)
    (body
      (expr (call "extern:puts" (str_z "Hello, World!")))
      (ret (i32 0)))))
)lisp";

    const auto dec_spec = telos::decode_sexpr(spec_literal);
    CHECK(dec_spec.ok);
    CHECK(dec_spec.diagnostics.empty());
    CHECK(dec_spec.value == hello);

    // Check grammar spec is non-empty and documents key forms
    const std::string grammar = telos::sexpr_grammar_spec();
    CHECK(grammar.find("(module") != std::string::npos);
    CHECK(grammar.find("(extern") != std::string::npos);
    CHECK(grammar.find("(fn") != std::string::npos);
}

void test_complex_control_flow_and_origin_bijection() {
    const auto complex = make_complex_module();

    // Deep copy, move, and clone independence checks
    auto copied = complex;
    CHECK(copied == complex);
    copied.functions[0].name = "mutated_copy";
    CHECK(!(copied == complex));
    auto moved = std::move(copied);
    CHECK(moved.functions[0].name == "mutated_copy");
    CHECK(complex.functions[0].name == "eval_all");
    CHECK(complex.functions[0].body[1].clone() == complex.functions[0].body[1]);
    CHECK(complex.functions[0].requires_exprs[0].clone() == complex.functions[0].requires_exprs[0]);

    // JSON round-trip + auto
    const std::string json_str = telos::encode_json(complex);
    const auto from_json = telos::decode_json(json_str);
    CHECK(from_json.ok);
    CHECK(from_json.value == complex);
    const auto auto_json = telos::decode_telos_auto("  \n\t" + json_str);
    CHECK(auto_json.ok);
    CHECK(auto_json.value == complex);

    // Lite3 round-trip
    const auto l3 = telos::encode_lite3(complex);
    CHECK(l3.ok);
    const auto from_l3 = telos::decode_lite3(l3.value);
    CHECK(from_l3.ok);
    CHECK(from_l3.value == complex);
    const auto from_l3_span = telos::decode_lite3(std::span<const uint8_t>(l3.value.data(), l3.value.size()));
    CHECK(from_l3_span.ok);
    CHECK(from_l3_span.value == complex);

    // S-expr round-trip + auto
    const std::string sexpr_str = telos::encode_sexpr(complex);
    const auto from_sexpr = telos::decode_sexpr(sexpr_str);
    CHECK(from_sexpr.ok);
    CHECK(from_sexpr.value == complex);
    const auto auto_sexpr = telos::decode_telos_auto("  \n\t" + sexpr_str);
    CHECK(auto_sexpr.ok);
    CHECK(auto_sexpr.value == complex);
    CHECK(telos::encode_sexpr(from_sexpr.value) == sexpr_str);
}

void test_depth_limit_and_malformed_diagnostics() {
    using dendron::synth::SynthStage;

    // 1. Deeply nested JSON expression (> kMaxIrDepth)
    {
        std::string deep_expr = R"({"kind":"lit_i32","value":1})";
        for (uint32_t i = 0; i <= telos::kMaxIrDepth + 2; ++i) {
            deep_expr = R"({"kind":"unary","op":"neg","operand":)" + deep_expr + "}";
        }
        const std::string deep_json =
            R"({"ir_version":1,"module_name":"deep","externs":[],"functions":[{"id":"fn:d","name":"d","export_c":false,"params":[],"ret_type":"i32","effects":[],"body":[{"kind":"return","value":)" +
            deep_expr + "}]}]}";
        const auto res = telos::decode_json(deep_json);
        CHECK(!res.ok);
        CHECK(!res.diagnostics.empty());
        CHECK(res.diagnostics[0].stage == SynthStage::Decode);
    }

    // 2. Deeply nested S-expr expression (> kMaxIrDepth)
    {
        std::string deep_expr = "(i32 1)";
        for (uint32_t i = 0; i <= telos::kMaxIrDepth + 2; ++i) {
            deep_expr = "(neg " + deep_expr + ")";
        }
        const std::string deep_sexpr =
            "(module \"deep\" (fn \"fn:d\" (name \"d\") (export_c false) (params) (ret i32) (effects) (body (ret " +
            deep_expr + "))))";
        const auto res = telos::decode_sexpr(deep_sexpr);
        CHECK(!res.ok);
        CHECK(!res.diagnostics.empty());
        CHECK(res.diagnostics[0].stage == SynthStage::Decode);
    }

    // 3. Invalid type/effect/op in JSON emits json_path + ranked candidates
    {
        const std::string bad_type_json = R"({
            "ir_version": 1,
            "module_name": "bad",
            "externs": [],
            "functions": [{
                "id": "fn:main",
                "name": "main",
                "export_c": false,
                "params": [],
                "ret_type": "int32",
                "effects": ["ioo"],
                "body": [{"kind": "return", "value": {"kind": "binary", "op": "adds", "lhs": {"kind": "lit_i32", "value": 1}, "rhs": {"kind": "lit_i32", "value": 2}}}]
            }]
        })";
        const auto res = telos::decode_json(bad_type_json);
        CHECK(!res.ok);
        CHECK(res.diagnostics.size() == 3);
        CHECK(res.diagnostics[0].stage == SynthStage::Decode);
        CHECK(res.diagnostics[0].json_path == "$.functions[0].ret_type");
        CHECK(!res.diagnostics[0].candidates.empty());
        CHECK(res.diagnostics[0].candidates[0] == "i32");
        CHECK(res.diagnostics[1].stage == SynthStage::Decode);
        CHECK(res.diagnostics[1].json_path == "$.functions[0].effects[0]");
        CHECK(!res.diagnostics[1].candidates.empty());
        CHECK(res.diagnostics[1].candidates[0] == "io");
        CHECK(res.diagnostics[2].stage == SynthStage::Decode);
        CHECK(res.diagnostics[2].json_path == "$.functions[0].body[0].value.op");
        CHECK(!res.diagnostics[2].candidates.empty());
        CHECK(res.diagnostics[2].candidates[0] == "add");
    }

    // 4. Malformed JSON syntax
    {
        const auto res = telos::decode_json("{not valid json");
        CHECK(!res.ok);
        CHECK(!res.diagnostics.empty());
        CHECK(res.diagnostics[0].stage == SynthStage::Decode);
    }

    // 5. Malformed S-expr syntax (unterminated list, bad escape, unknown head)
    {
        const auto r1 = telos::decode_sexpr("(module \"x\"");
        CHECK(!r1.ok);
        CHECK(!r1.diagnostics.empty());
        CHECK(r1.diagnostics[0].stage == SynthStage::Decode);

        const auto r2 = telos::decode_sexpr("(module \"bad\\q\")");
        CHECK(!r2.ok);
        CHECK(!r2.diagnostics.empty());
        CHECK(r2.diagnostics[0].stage == SynthStage::Decode);

        const auto r3 = telos::decode_sexpr("(not_a_module \"x\")");
        CHECK(!r3.ok);
        CHECK(!r3.diagnostics.empty());
        CHECK(r3.diagnostics[0].stage == SynthStage::Decode);
    }

    // 6. Malformed / empty Lite3 buffer and span
    {
        const lite3cpp::Buffer empty_buf;
        const auto r1 = telos::decode_lite3(empty_buf);
        CHECK(!r1.ok);
        CHECK(!r1.diagnostics.empty());
        CHECK(r1.diagnostics[0].stage == SynthStage::Decode);

        const std::vector<uint8_t> garbage = {0xFF, 0x00, 0x13, 0x37};
        const auto r2 = telos::decode_lite3(std::span<const uint8_t>(garbage));
        CHECK(!r2.ok);
        CHECK(!r2.diagnostics.empty());
        CHECK(r2.diagnostics[0].stage == SynthStage::Decode);

        // Node-sized corrupted Lite3 payload must also fail closed without throwing
        const std::vector<uint8_t> corrupt_node(128, 0xFF);
        const auto r3 = telos::decode_lite3(std::span<const uint8_t>(corrupt_node));
        CHECK(!r3.ok);
        CHECK(!r3.diagnostics.empty());
        CHECK(r3.diagnostics[0].stage == SynthStage::Decode);
    }

    // 7. decode_telos_auto rejects non-'(' / non-'{' input
    {
        const auto r1 = telos::decode_telos_auto("   ");
        CHECK(!r1.ok);
        CHECK(!r1.diagnostics.empty());
        CHECK(r1.diagnostics[0].stage == SynthStage::Decode);

        const auto r2 = telos::decode_telos_auto("int main() { return 0; }");
        CHECK(!r2.ok);
        CHECK(!r2.diagnostics.empty());
        CHECK(r2.diagnostics[0].stage == SynthStage::Decode);
    }
}

void test_patch_json_roundtrip() {
    using namespace telos;

    TelosPatch patch;
    patch.upsert_externs.push_back(ExternFuncDecl{
        "extern:strlen",
        "strlen",
        {ParamDecl{"s", TelosType{TypeKind::StrZ}}},
        TelosType{TypeKind::I64},
        EffectBits::Ffi | EffectBits::ReadMem,
    });
    patch.upsert_functions.push_back(FuncDecl{
        "fn:add",
        "telos_add",
        true,
        {ParamDecl{"a", TelosType{TypeKind::I32}}, ParamDecl{"b", TelosType{TypeKind::I32}}},
        TelosType{TypeKind::I32},
        EffectBits::Pure,
        std::nullopt,
        {},
        {},
        {Stmt::Return{Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b"))}},
    });
    patch.remove_symbol_ids = {"fn:old_helper", "extern:deprecated"};
    patch.rename_symbols = {
        SymbolRename{"fn:helper", "helper_v2"},
        SymbolRename{"extern:puts", "puts_wrapped"},
    };

    const std::string encoded = encode_patch_json(patch);
    CHECK(!encoded.empty());

    const auto decoded = decode_patch_json(encoded);
    CHECK(decoded.ok);
    CHECK(decoded.diagnostics.empty());
    CHECK(decoded.value == patch);
    CHECK(encode_patch_json(decoded.value) == encoded);
}

void test_conversion_helpers() {
    using namespace telos;

    const TypeKind all_types[] = {
        TypeKind::Void,   TypeKind::Bool,   TypeKind::I32,    TypeKind::I64,
        TypeKind::U8,     TypeKind::StrZ,   TypeKind::Struct, TypeKind::Enum,
        TypeKind::Slice,  TypeKind::Own,    TypeKind::Ref,    TypeKind::MutRef,
        TypeKind::Handle,
    };
    for (TypeKind k : all_types) {
        const auto s = type_to_string(TelosType{k});
        CHECK(!s.empty());
        const auto back = string_to_type(s);
        CHECK(back.has_value());
        CHECK(*back == TelosType{k});
    }
    CHECK(!string_to_type("unknown_type").has_value());

    CHECK(effects_to_names(EffectBits::Pure).empty());
    CHECK(name_to_effect_bit("pure") == EffectBits::Pure);
    CHECK(name_to_effect_bit("ffi") == EffectBits::Ffi);
    CHECK(name_to_effect_bit("io") == EffectBits::Io);
    CHECK(!name_to_effect_bit("bogus").has_value());

    const auto eff_names = effects_to_names(EffectBits::Ffi | EffectBits::Io);
    CHECK(eff_names.size() == 2);
    CHECK(eff_names[0] == "ffi");
    CHECK(eff_names[1] == "io");

    CHECK(string_to_unary_op(unary_op_to_string(UnaryOp::Neg)) == UnaryOp::Neg);
    CHECK(string_to_unary_op(unary_op_to_string(UnaryOp::Not)) == UnaryOp::Not);
    CHECK(!string_to_unary_op("inv").has_value());

    const BinaryOp all_bops[] = {
        BinaryOp::Add, BinaryOp::Sub, BinaryOp::Mul, BinaryOp::Div,
        BinaryOp::Eq,  BinaryOp::Neq, BinaryOp::Lt,  BinaryOp::Lte,
        BinaryOp::Gt,  BinaryOp::Gte, BinaryOp::And, BinaryOp::Or,
    };
    for (BinaryOp op : all_bops) {
        const auto s = binary_op_to_string(op);
        CHECK(!s.empty());
        CHECK(string_to_binary_op(s) == op);
    }
    CHECK(!string_to_binary_op("xor").has_value());
}

}  // namespace

int main() {
    test_conversion_helpers();
    test_hello_world_json_roundtrip();
    test_hello_world_lite3_roundtrip();
    test_hello_world_sexpr_roundtrip();
    test_complex_control_flow_and_origin_bijection();
    test_depth_limit_and_malformed_diagnostics();
    test_patch_json_roundtrip();

    std::cout << "test_telos_ir: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
