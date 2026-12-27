#include "telos/borrow_check.hpp"
#include "telos/codec.hpp"
#include "telos/ir.hpp"
#include "telos/module_index.hpp"
#include "telos/monomorphize.hpp"
#include "telos/typecheck.hpp"

#include "buffer.hpp"
#include "node.hpp"
#include "utils/hash.hpp"

#include <bit>
#include <chrono>
#include <cstring>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <string_view>
#include <unordered_map>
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

bool has_diag_code(const std::vector<dendron::synth::RepairDiagnostic>& diags,
                   std::string_view code) {
    for (const auto& d : diags) {
        if (d.code == code) {
            return true;
        }
    }
    return false;
}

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

void test_depth_boundaries_and_bijection() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 1. Depth == 70 nested Unary::Neg (exceeds lite3_json's old 64 cap)
    {
        Expr e = Expr::make_i32(42);
        for (uint32_t i = 0; i < 68; ++i) {  // body=1, ret.value=2, +68 = 70
            e = Expr::make_unary(UnaryOp::Neg, std::move(e));
        }
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "depth_70";
        FuncDecl fn;
        fn.id = "fn:d70";
        fn.name = "d70";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{std::move(e)});
        mod.functions.push_back(std::move(fn));

        const std::string j = encode_json(mod);
        const auto dj = decode_json(j);
        CHECK(dj.ok);
        CHECK(dj.value == mod);

        const auto l3 = encode_lite3(mod);
        CHECK(l3.ok);
        const auto dl3 = decode_lite3(l3.value);
        CHECK(dl3.ok);
        CHECK(dl3.value == mod);
        const auto dl3_span = decode_lite3(std::span<const uint8_t>(l3.value.data(), l3.value.size()));
        CHECK(dl3_span.ok);
        CHECK(dl3_span.value == mod);

        const std::string sx = encode_sexpr(mod);
        const auto dsx = decode_sexpr(sx);
        CHECK(dsx.ok);
        CHECK(dsx.value == mod);
    }

    // 2. 85-deep nested If chain (170+ S-expr parens > old kMaxIrDepth+32 cap)
    {
        Stmt cur = Stmt::Return{Expr::make_i32(1)};
        for (uint32_t i = 0; i < 85; ++i) {
            std::vector<Stmt> then_b;
            then_b.push_back(std::move(cur));
            cur = Stmt::If{Expr::make_bool(true), std::move(then_b), {}};
        }
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "if_chain_85";
        FuncDecl fn;
        fn.id = "fn:if85";
        fn.name = "if85";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(std::move(cur));
        mod.functions.push_back(std::move(fn));

        const std::string j = encode_json(mod);
        const auto dj = decode_json(j);
        CHECK(dj.ok);
        CHECK(dj.value == mod);

        const auto l3 = encode_lite3(mod);
        CHECK(l3.ok);
        const auto dl3 = decode_lite3(l3.value);
        CHECK(dl3.ok);
        CHECK(dl3.value == mod);

        const std::string sx = encode_sexpr(mod);
        const auto dsx = decode_sexpr(sx);
        CHECK(dsx.ok);
        CHECK(dsx.value == mod);
    }

    // 3. Depth > kMaxIrDepth fails closed in encode_lite3 AND decode_lite3
    {
        Expr e = Expr::make_i32(1);
        for (uint32_t i = 0; i <= kMaxIrDepth + 2; ++i) {
            e = Expr::make_unary(UnaryOp::Neg, std::move(e));
        }
        TelosModule too_deep;
        too_deep.ir_version = 1;
        too_deep.module_name = "too_deep";
        FuncDecl fn;
        fn.id = "fn:deep";
        fn.name = "deep";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{std::move(e)});
        too_deep.functions.push_back(std::move(fn));

        const auto enc_res = encode_lite3(too_deep);
        CHECK(!enc_res.ok);
        CHECK(!enc_res.diagnostics.empty());
        CHECK(enc_res.diagnostics[0].stage == SynthStage::Decode);
        CHECK(enc_res.diagnostics[0].code == "DepthLimitExceeded");

        // Manually construct an over-deep Lite3 buffer (bypassing encode_lite3) and verify decode_lite3 rejects it
        lite3cpp::Buffer raw_buf(4096);
        raw_buf.init_object();
        raw_buf.set_i64(0, lite3cpp::HashedKey("ir_version"), 1);
        raw_buf.set_str(0, lite3cpp::HashedKey("module_name"), "too_deep");
        raw_buf.set_arr(0, lite3cpp::HashedKey("externs"));
        const size_t fns = raw_buf.set_arr(0, lite3cpp::HashedKey("functions"));
        const size_t f0 = raw_buf.arr_append_obj(fns);
        raw_buf.set_str(f0, lite3cpp::HashedKey("id"), "fn:deep");
        raw_buf.set_str(f0, lite3cpp::HashedKey("name"), "deep");
        raw_buf.set_bool(f0, lite3cpp::HashedKey("export_c"), false);
        raw_buf.set_arr(f0, lite3cpp::HashedKey("params"));
        raw_buf.set_str(f0, lite3cpp::HashedKey("ret_type"), "i32");
        raw_buf.set_arr(f0, lite3cpp::HashedKey("effects"));
        const size_t body = raw_buf.set_arr(f0, lite3cpp::HashedKey("body"));
        const size_t s0 = raw_buf.arr_append_obj(body);
        raw_buf.set_str(s0, lite3cpp::HashedKey("kind"), "return");
        size_t cur_ofs = raw_buf.set_obj(s0, lite3cpp::HashedKey("value"));
        for (uint32_t i = 0; i <= kMaxIrDepth + 2; ++i) {
            raw_buf.set_str(cur_ofs, lite3cpp::HashedKey("kind"), "unary");
            raw_buf.set_str(cur_ofs, lite3cpp::HashedKey("op"), "neg");
            cur_ofs = raw_buf.set_obj(cur_ofs, lite3cpp::HashedKey("operand"));
        }
        raw_buf.set_str(cur_ofs, lite3cpp::HashedKey("kind"), "lit_i32");
        raw_buf.set_i64(cur_ofs, lite3cpp::HashedKey("value"), 1);

        const auto dec_res = decode_lite3(raw_buf);
        CHECK(!dec_res.ok);
        CHECK(!dec_res.diagnostics.empty());
        CHECK(dec_res.diagnostics[0].stage == SynthStage::Decode);
        CHECK(dec_res.diagnostics[0].code == "DepthLimitExceeded");
    }
}

void test_oversized_wire_bytes_and_comment_auto_decode() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 1. Oversized inputs (> kMaxWireBytes) rejected across all decoders
    {
        const std::string big_json(kMaxWireBytes + 1, ' ');
        const auto r_json = decode_json(big_json);
        CHECK(!r_json.ok);
        CHECK(!r_json.diagnostics.empty());
        CHECK(r_json.diagnostics[0].stage == SynthStage::Decode);
        CHECK(r_json.diagnostics[0].code == "InputTooLarge");

        const auto r_patch = decode_patch_json(big_json);
        CHECK(!r_patch.ok);
        CHECK(!r_patch.diagnostics.empty());
        CHECK(r_patch.diagnostics[0].stage == SynthStage::Decode);
        CHECK(r_patch.diagnostics[0].code == "InputTooLarge");

        const auto r_sexpr = decode_sexpr(big_json);
        CHECK(!r_sexpr.ok);
        CHECK(!r_sexpr.diagnostics.empty());
        CHECK(r_sexpr.diagnostics[0].stage == SynthStage::Decode);
        CHECK(r_sexpr.diagnostics[0].code == "InputTooLarge");

        const auto r_auto = decode_telos_auto(big_json);
        CHECK(!r_auto.ok);
        CHECK(!r_auto.diagnostics.empty());
        CHECK(r_auto.diagnostics[0].stage == SynthStage::Decode);
        CHECK(r_auto.diagnostics[0].code == "InputTooLarge");

        std::vector<uint8_t> big_l3_bytes(kMaxWireBytes + 1, 0);
        const auto r_l3_span = decode_lite3(std::span<const uint8_t>(big_l3_bytes));
        CHECK(!r_l3_span.ok);
        CHECK(!r_l3_span.diagnostics.empty());
        CHECK(r_l3_span.diagnostics[0].stage == SynthStage::Decode);
        CHECK(r_l3_span.diagnostics[0].code == "InputTooLarge");

        const lite3cpp::Buffer big_l3_buf(big_l3_bytes.data(), big_l3_bytes.size());
        const auto r_l3_buf = decode_lite3(big_l3_buf);
        CHECK(!r_l3_buf.ok);
        CHECK(!r_l3_buf.diagnostics.empty());
        CHECK(r_l3_buf.diagnostics[0].stage == SynthStage::Decode);
        CHECK(r_l3_buf.diagnostics[0].code == "InputTooLarge");
    }

    // 2. decode_telos_auto accepts S-expressions starting with ';' line comments
    {
        const std::string_view commented_sexpr = R"lisp(
  ; Leading comment line 1
  ; Leading comment line 2
  (module "hello"
    (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
    (fn "fn:main" (name "main") (export_c true) (params) (ret i32) (effects ffi io)
      (body
        (expr (call "extern:puts" (str_z "Hello, World!")))
        (ret (i32 0)))))
)lisp";
        const auto res = decode_telos_auto(commented_sexpr);
        CHECK(res.ok);
        CHECK(res.diagnostics.empty());
        CHECK(res.value == make_hello_world_module());
    }
}

void test_validation_and_edge_cases() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 1. names_to_effects() helper
    {
        const std::string_view empty_arr[] = {"pure"};
        CHECK(names_to_effects(std::span<const std::string_view>{}) == EffectBits::Pure);
        CHECK(names_to_effects(std::span<const std::string_view>(empty_arr, 1)) == EffectBits::Pure);

        const std::string_view valid[] = {"ffi", "io", "alloc"};
        CHECK(names_to_effects(std::span<const std::string_view>(valid, 3)) ==
              (EffectBits::Ffi | EffectBits::Io | EffectBits::Alloc));

        const std::string_view bad[] = {"ffi", "bogus"};
        CHECK(!names_to_effects(std::span<const std::string_view>(bad, 2)).has_value());
    }

    // 2. Unknown field rejection (+ ranked candidates) in JSON, Lite3, TelosPatch JSON, and S-expr clauses
    {
        // JSON unknown field
        const std::string bad_field_json = R"({
            "ir_version": 1,
            "module_name": "m",
            "externs": [],
            "functions": [{
                "id": "fn:f",
                "name": "f",
                "export_c": false,
                "params": [],
                "ret_type": "i32",
                "effects": [],
                "body": [{"kind": "return", "valeu": {"kind": "lit_i32", "value": 0}}]
            }]
        })";
        const auto rj = decode_json(bad_field_json);
        CHECK(!rj.ok);
        CHECK(!rj.diagnostics.empty());
        CHECK(rj.diagnostics[0].stage == SynthStage::Decode);
        CHECK(rj.diagnostics[0].code == "UnknownField");
        CHECK(rj.diagnostics[0].json_path == "$.functions[0].body[0].valeu");
        CHECK(!rj.diagnostics[0].candidates.empty());
        CHECK(rj.diagnostics[0].candidates[0] == "value");

        // Lite3 unknown field + semantic diagnostics (unknown type + unknown effect + unknown op)
        lite3cpp::Buffer bad_l3(1024);
        bad_l3.init_object();
        bad_l3.set_i64(0, lite3cpp::HashedKey("ir_version"), 1);
        bad_l3.set_str(0, lite3cpp::HashedKey("module_name"), "m");
        bad_l3.set_str(0, lite3cpp::HashedKey("externz"), "oops");  // unknown root field
        bad_l3.set_arr(0, lite3cpp::HashedKey("externs"));
        const size_t fns = bad_l3.set_arr(0, lite3cpp::HashedKey("functions"));
        const size_t f0 = bad_l3.arr_append_obj(fns);
        bad_l3.set_str(f0, lite3cpp::HashedKey("id"), "fn:f");
        bad_l3.set_str(f0, lite3cpp::HashedKey("name"), "f");
        bad_l3.set_str(f0, lite3cpp::HashedKey("ret_type"), "int32");
        const size_t effs = bad_l3.set_arr(f0, lite3cpp::HashedKey("effects"));
        bad_l3.arr_append_str(effs, "ioo");
        const size_t body = bad_l3.set_arr(f0, lite3cpp::HashedKey("body"));
        const size_t s0 = bad_l3.arr_append_obj(body);
        bad_l3.set_str(s0, lite3cpp::HashedKey("kind"), "return");
        const size_t v0 = bad_l3.set_obj(s0, lite3cpp::HashedKey("value"));
        bad_l3.set_str(v0, lite3cpp::HashedKey("kind"), "binary");
        bad_l3.set_str(v0, lite3cpp::HashedKey("op"), "adds");
        const size_t lhs = bad_l3.set_obj(v0, lite3cpp::HashedKey("lhs"));
        bad_l3.set_str(lhs, lite3cpp::HashedKey("kind"), "lit_i32");
        bad_l3.set_i64(lhs, lite3cpp::HashedKey("value"), 1);
        const size_t rhs = bad_l3.set_obj(v0, lite3cpp::HashedKey("rhs"));
        bad_l3.set_str(rhs, lite3cpp::HashedKey("kind"), "lit_i32");
        bad_l3.set_i64(rhs, lite3cpp::HashedKey("value"), 2);

        const auto rl3 = decode_lite3(bad_l3);
        CHECK(!rl3.ok);
        CHECK(rl3.diagnostics.size() == 4);
        CHECK(rl3.diagnostics[0].code == "UnknownField");
        CHECK(rl3.diagnostics[0].json_path == "$.externz");
        CHECK(!rl3.diagnostics[0].candidates.empty());
        CHECK(rl3.diagnostics[0].candidates[0] == "externs");
        CHECK(rl3.diagnostics[1].code == "UnknownType");
        CHECK(rl3.diagnostics[1].json_path == "$.functions[0].ret_type");
        CHECK(rl3.diagnostics[1].candidates[0] == "i32");
        CHECK(rl3.diagnostics[2].code == "UnknownEffect");
        CHECK(rl3.diagnostics[2].json_path == "$.functions[0].effects[0]");
        CHECK(rl3.diagnostics[2].candidates[0] == "io");
        CHECK(rl3.diagnostics[3].code == "UnknownBinaryOp");
        CHECK(rl3.diagnostics[3].json_path == "$.functions[0].body[0].value.op");
        CHECK(rl3.diagnostics[3].candidates[0] == "add");

        // TelosPatch unknown field & malformed inputs
        const auto rp_unknown = decode_patch_json(R"({"rename_symbolz": []})");
        CHECK(!rp_unknown.ok);
        CHECK(rp_unknown.diagnostics[0].stage == SynthStage::Decode);
        CHECK(rp_unknown.diagnostics[0].code == "UnknownField");
        CHECK(rp_unknown.diagnostics[0].candidates[0] == "rename_symbols");

        const auto rp_parse = decode_patch_json("{bad json");
        CHECK(!rp_parse.ok);
        CHECK(rp_parse.diagnostics[0].code == "JsonParseError");

        const auto rp_arr = decode_patch_json("[]");
        CHECK(!rp_arr.ok);
        CHECK(rp_arr.diagnostics[0].code == "TypeMismatch");

        const auto rp_bad_ren = decode_patch_json(R"({"rename_symbols": [{"id": "fn:a", "new_name": "b", "extra": 1}]})");
        CHECK(!rp_bad_ren.ok);
        CHECK(rp_bad_ren.diagnostics[0].code == "UnknownField");

        // S-expr unknown clause, duplicate clause, and semantic RepairDiagnostics with candidates
        const auto rs_unknown = decode_sexpr(R"lisp(
            (module "m"
              (fn "fn:f" (name "f") (expot_c true) (params) (ret int32) (effects ioo)
                (body (ret (adds (i32 1) (i32 2))))))
        )lisp");
        CHECK(!rs_unknown.ok);
        CHECK(rs_unknown.diagnostics.size() == 4);
        CHECK(rs_unknown.diagnostics[0].code == "UnknownClause");
        CHECK(rs_unknown.diagnostics[0].candidates[0] == "export_c");
        CHECK(rs_unknown.diagnostics[1].code == "UnknownType");
        CHECK(rs_unknown.diagnostics[1].json_path == "$.functions[0].ret_type");
        CHECK(rs_unknown.diagnostics[1].candidates[0] == "i32");
        CHECK(rs_unknown.diagnostics[2].code == "UnknownEffect");
        CHECK(rs_unknown.diagnostics[2].json_path == "$.functions[0].effects[0]");
        CHECK(rs_unknown.diagnostics[2].candidates[0] == "io");
        CHECK(rs_unknown.diagnostics[3].code == "UnknownExprOp");
        CHECK(rs_unknown.diagnostics[3].candidates[0] == "add");

        const auto rs_dup = decode_sexpr(R"lisp(
            (module "m"
              (fn "fn:f" (name "f") (params) (params) (ret void) (effects) (body (ret))))
        )lisp");
        CHECK(!rs_dup.ok);
        CHECK(rs_dup.diagnostics[0].code == "DuplicateClause");
    }

    // 3. Integer edge cases & range rejection (INT32_MIN, INT32_MAX, INT32_MAX+1, INT64_MIN, INT64_MAX, floats)
    {
        TelosModule int_mod;
        int_mod.ir_version = 1;
        int_mod.module_name = "int_bounds";
        FuncDecl fn;
        fn.id = "fn:bounds";
        fn.name = "bounds";
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::ExprStmt{Expr::make_i32(std::numeric_limits<int32_t>::min())});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_i32(std::numeric_limits<int32_t>::max())});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_i64(std::numeric_limits<int64_t>::min())});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_i64(std::numeric_limits<int64_t>::max())});
        fn.body.push_back(Stmt::Return{std::nullopt});
        int_mod.functions.push_back(std::move(fn));

        const auto dj = decode_json(encode_json(int_mod));
        CHECK(dj.ok);
        CHECK(dj.value == int_mod);

        const auto l3 = encode_lite3(int_mod);
        CHECK(l3.ok);
        const auto dl3 = decode_lite3(l3.value);
        CHECK(dl3.ok);
        CHECK(dl3.value == int_mod);

        const auto dsx = decode_sexpr(encode_sexpr(int_mod));
        CHECK(dsx.ok);
        CHECK(dsx.value == int_mod);

        // i32 overflow (INT32_MAX + 1) and float rejected in JSON
        const std::string j_over =
            R"({"ir_version":1,"module_name":"m","externs":[],"functions":[{"id":"fn:f","name":"f","params":[],"ret_type":"i32","effects":[],"body":[{"kind":"return","value":{"kind":"lit_i32","value":2147483648}}]}]})";
        const auto r_j_over = decode_json(j_over);
        CHECK(!r_j_over.ok);
        CHECK(r_j_over.diagnostics[0].code == "IntegerOutOfRange");

        const std::string j_float =
            R"({"ir_version":1,"module_name":"m","externs":[],"functions":[{"id":"fn:f","name":"f","params":[],"ret_type":"i32","effects":[],"body":[{"kind":"return","value":{"kind":"lit_i32","value":1.5}}]}]})";
        const auto r_j_float = decode_json(j_float);
        CHECK(!r_j_float.ok);
        CHECK(r_j_float.diagnostics[0].code == "TypeMismatch");

        // i32 overflow and float rejected in S-expr
        const auto r_sx_over = decode_sexpr(
            R"((module "m" (fn "fn:f" (name "f") (params) (ret i32) (effects) (body (ret (i32 2147483648))))))");
        CHECK(!r_sx_over.ok);
        CHECK(r_sx_over.diagnostics[0].code == "InvalidInteger");

        const auto r_sx_float = decode_sexpr(
            R"((module "m" (fn "fn:f" (name "f") (params) (ret i32) (effects) (body (ret (i32 1.5))))))");
        CHECK(!r_sx_float.ok);
        CHECK(r_sx_float.diagnostics[0].code == "InvalidInteger");

        // i32 overflow rejected in Lite3
        lite3cpp::Buffer over_l3(1024);
        over_l3.init_object();
        over_l3.set_i64(0, lite3cpp::HashedKey("ir_version"), 1);
        over_l3.set_str(0, lite3cpp::HashedKey("module_name"), "m");
        over_l3.set_arr(0, lite3cpp::HashedKey("externs"));
        const size_t fns = over_l3.set_arr(0, lite3cpp::HashedKey("functions"));
        const size_t f0 = over_l3.arr_append_obj(fns);
        over_l3.set_str(f0, lite3cpp::HashedKey("id"), "fn:f");
        over_l3.set_str(f0, lite3cpp::HashedKey("name"), "f");
        over_l3.set_str(f0, lite3cpp::HashedKey("ret_type"), "i32");
        const size_t body = over_l3.set_arr(f0, lite3cpp::HashedKey("body"));
        const size_t s0 = over_l3.arr_append_obj(body);
        over_l3.set_str(s0, lite3cpp::HashedKey("kind"), "return");
        const size_t v0 = over_l3.set_obj(s0, lite3cpp::HashedKey("value"));
        over_l3.set_str(v0, lite3cpp::HashedKey("kind"), "lit_i32");
        over_l3.set_i64(v0, lite3cpp::HashedKey("value"), int64_t{2147483648LL});
        const auto r_l3_over = decode_lite3(over_l3);
        CHECK(!r_l3_over.ok);
        CHECK(r_l3_over.diagnostics[0].code == "IntegerOutOfRange");
    }

    // 4. Exact depth boundary: depth == kMaxIrDepth ACCEPTED vs depth == kMaxIrDepth + 1 REJECTED
    {
        auto make_unary_depth_mod = [](uint32_t target_depth) {
            Expr e = Expr::make_i32(7);
            // body[0] = depth 1, ret.value = depth 2, each unary adds +1
            for (uint32_t i = 0; i < target_depth - 2; ++i) {
                e = Expr::make_unary(UnaryOp::Neg, std::move(e));
            }
            TelosModule mod;
            mod.ir_version = 1;
            mod.module_name = "exact_depth";
            FuncDecl fn;
            fn.id = "fn:d";
            fn.name = "d";
            fn.ret_type = TelosType{TypeKind::I32};
            fn.body.push_back(Stmt::Return{std::move(e)});
            mod.functions.push_back(std::move(fn));
            return mod;
        };

        // depth == kMaxIrDepth (128): MUST PASS across JSON, Lite3, and S-expr
        const auto exact_ok = make_unary_depth_mod(kMaxIrDepth);
        const auto dj_ok = decode_json(encode_json(exact_ok));
        CHECK(dj_ok.ok);
        CHECK(dj_ok.value == exact_ok);

        const auto el3_ok = encode_lite3(exact_ok);
        CHECK(el3_ok.ok);
        const auto dl3_ok = decode_lite3(el3_ok.value);
        CHECK(dl3_ok.ok);
        CHECK(dl3_ok.value == exact_ok);

        const auto dsx_ok = decode_sexpr(encode_sexpr(exact_ok));
        CHECK(dsx_ok.ok);
        CHECK(dsx_ok.value == exact_ok);

        // depth == kMaxIrDepth + 1 (129): MUST FAIL across JSON, encode_lite3, and S-expr
        const auto exact_fail = make_unary_depth_mod(kMaxIrDepth + 1);
        const auto dj_fail = decode_json(encode_json(exact_fail));
        CHECK(!dj_fail.ok);
        CHECK(dj_fail.diagnostics[0].code == "DepthLimitExceeded");

        const auto el3_fail = encode_lite3(exact_fail);
        CHECK(!el3_fail.ok);
        CHECK(el3_fail.diagnostics[0].code == "DepthLimitExceeded");

        const auto dsx_fail = decode_sexpr(encode_sexpr(exact_fail));
        CHECK(!dsx_fail.ok);
        CHECK(dsx_fail.diagnostics[0].code == "DepthLimitExceeded");
    }

    // 5. encode_lite3 null-operand & kMaxWireBytes enforcement
    {
        TelosModule null_u;
        null_u.module_name = "null_u";
        FuncDecl f1;
        f1.id = "fn:u";
        f1.name = "u";
        f1.ret_type = TelosType{TypeKind::I32};
        f1.body.push_back(Stmt::Return{Expr(Expr::Unary{UnaryOp::Neg, nullptr})});
        null_u.functions.push_back(std::move(f1));
        const auto r_null_u = encode_lite3(null_u);
        CHECK(!r_null_u.ok);
        CHECK(r_null_u.diagnostics[0].code == "NullOperand");

        TelosModule null_b;
        null_b.module_name = "null_b";
        FuncDecl f2;
        f2.id = "fn:b";
        f2.name = "b";
        f2.ret_type = TelosType{TypeKind::I32};
        f2.body.push_back(Stmt::Return{Expr(Expr::Binary{BinaryOp::Add, nullptr, nullptr})});
        null_b.functions.push_back(std::move(f2));
        const auto r_null_b = encode_lite3(null_b);
        CHECK(!r_null_b.ok);
        CHECK(r_null_b.diagnostics[0].code == "NullOperand");

        TelosModule huge_mod;
        huge_mod.module_name = "huge";
        FuncDecl f3;
        f3.id = "fn:h";
        f3.name = "h";
        f3.ret_type = TelosType{TypeKind::Void};
        f3.body.push_back(Stmt::ExprStmt{Expr::make_str_z(std::string(kMaxWireBytes + 1, 'A'))});
        huge_mod.functions.push_back(std::move(f3));
        const auto r_huge = encode_lite3(huge_mod);
        CHECK(!r_huge.ok);
        CHECK(r_huge.diagnostics[0].stage == SynthStage::Decode);
        CHECK(r_huge.diagnostics[0].code == "InputTooLarge");
    }

    // 6. Crafted malformed Lite3 buffer with forged huge arr_size fails closed immediately without huge allocation
    {
        const auto enc = encode_lite3(make_hello_world_module());
        CHECK(enc.ok);
        std::vector<uint8_t> forged(enc.value.data(), enc.value.data() + enc.value.size());
        const auto fn_arr_ofs = enc.value.view().try_get_arr(0, lite3cpp::HashedKey("functions"));
        CHECK(fn_arr_ofs.has_value());
        auto* arr_node = reinterpret_cast<lite3cpp::PackedNodeLayout*>(forged.data() + *fn_arr_ofs);
        lite3cpp::MutableNodeView mut_arr(arr_node);
        mut_arr.set_size(0x00FFFFFFu);  // Forge ~16.7M element count!

        const auto r_forged = decode_lite3(std::span<const uint8_t>(forged));
        CHECK(!r_forged.ok);
        CHECK(!r_forged.diagnostics.empty());
        CHECK(r_forged.diagnostics[0].stage == SynthStage::Decode);
        CHECK(r_forged.diagnostics[0].code == "MalformedLite3");
    }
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

void test_typecheck_hello_world_ok() {
    using namespace telos;

    TelosTypeChecker tc;
    const auto hello_res = tc.check(make_hello_world_module());
    CHECK(hello_res.ok);
    CHECK(hello_res.diagnostics.empty());

    const auto complex_res = tc.check(make_complex_module());
    CHECK(complex_res.ok);
    CHECK(complex_res.diagnostics.empty());
}

void test_typecheck_effect_violation() {
    using namespace telos;
    using dendron::synth::SynthStage;

    TelosModule mod = make_hello_world_module();
    mod.functions[0].effects = EffectBits::Pure;  // pure main calling extern:puts (ffi | io)

    TelosTypeChecker tc;
    const auto res = tc.check(mod);
    CHECK(!res.ok);
    CHECK(res.diagnostics.size() == 1);
    CHECK(res.diagnostics[0].stage == SynthStage::Validate);
    CHECK(res.diagnostics[0].code == "EffectViolation");
    CHECK(res.diagnostics[0].json_path == "$.functions[0].body[0].expr");
    CHECK(res.diagnostics[0].actual == "ffi, io");
}

void test_typecheck_transitive_effect_violation() {
    using namespace telos;
    using dendron::synth::SynthStage;

    TelosModule mod;
    mod.ir_version = 1;
    mod.module_name = "transitive_effects";

    ExternFuncDecl ext_puts;
    ext_puts.id = "extern:puts";
    ext_puts.c_name = "puts";
    ext_puts.params = {ParamDecl{"s", TelosType{TypeKind::StrZ}}};
    ext_puts.ret_type = TelosType{TypeKind::I32};
    ext_puts.effects = EffectBits::Ffi | EffectBits::Io;
    mod.externs.push_back(std::move(ext_puts));

    FuncDecl caller;
    caller.id = "fn:caller";
    caller.name = "caller";
    caller.ret_type = TelosType{TypeKind::Void};
    caller.effects = EffectBits::Pure;
    caller.body.push_back(Stmt::ExprStmt{Expr::make_call("fn:helper", {})});
    caller.body.push_back(Stmt::Return{std::nullopt});
    mod.functions.push_back(std::move(caller));

    FuncDecl helper;
    helper.id = "fn:helper";
    helper.name = "helper";
    helper.ret_type = TelosType{TypeKind::Void};
    helper.effects = EffectBits::Ffi | EffectBits::Io;
    helper.body.push_back(Stmt::ExprStmt{
        Expr::make_call("extern:puts", {Expr::make_str_z("hello from helper")}),
    });
    helper.body.push_back(Stmt::Return{std::nullopt});
    mod.functions.push_back(std::move(helper));

    TelosTypeChecker tc;

    // 1. Pure caller calling helper (ffi | io) fails reporting missing "ffi, io"
    const auto res_pure = tc.check(mod);
    CHECK(!res_pure.ok);
    CHECK(res_pure.diagnostics.size() == 1);
    CHECK(res_pure.diagnostics[0].stage == SynthStage::Validate);
    CHECK(res_pure.diagnostics[0].code == "EffectViolation");
    CHECK(res_pure.diagnostics[0].json_path == "$.functions[0].body[0].expr");
    CHECK(res_pure.diagnostics[0].actual == "ffi, io");

    // 2. Partial EffectBits::Io caller fails reporting missing "ffi"
    mod.functions[0].effects = EffectBits::Io;
    const auto res_partial = tc.check(mod);
    CHECK(!res_partial.ok);
    CHECK(res_partial.diagnostics.size() == 1);
    CHECK(res_partial.diagnostics[0].stage == SynthStage::Validate);
    CHECK(res_partial.diagnostics[0].code == "EffectViolation");
    CHECK(res_partial.diagnostics[0].json_path == "$.functions[0].body[0].expr");
    CHECK(res_partial.diagnostics[0].actual == "ffi");

    // 3. Caller declaring EffectBits::Ffi | EffectBits::Io passes
    mod.functions[0].effects = EffectBits::Ffi | EffectBits::Io;
    const auto ok_res = tc.check(mod);
    CHECK(ok_res.ok);
    CHECK(ok_res.diagnostics.empty());
}

void test_typecheck_unknown_callee_candidates() {
    using namespace telos;
    using dendron::synth::SynthStage;

    TelosModule mod = make_hello_world_module();
    mod.functions[0].body[0] = Stmt::ExprStmt{
        Expr::make_call("extern:put", {Expr::make_str_z("hi")}),
    };

    TelosTypeChecker tc;
    const auto res = tc.check(mod);
    CHECK(!res.ok);
    CHECK(res.diagnostics.size() == 1);
    CHECK(res.diagnostics[0].stage == SynthStage::Validate);
    CHECK(res.diagnostics[0].code == "UnknownCallee");
    CHECK(res.diagnostics[0].json_path == "$.functions[0].body[0].expr.callee_id");
    CHECK(!res.diagnostics[0].candidates.empty());
    CHECK(res.diagnostics[0].candidates[0] == "extern:puts");
}

void test_typecheck_unknown_variable_candidates() {
    using namespace telos;
    using dendron::synth::SynthStage;

    TelosModule mod;
    mod.ir_version = 1;
    mod.module_name = "var_typo";

    FuncDecl fn;
    fn.id = "fn:inc";
    fn.name = "inc";
    fn.params = {ParamDecl{"counter", TelosType{TypeKind::I32}}};
    fn.ret_type = TelosType{TypeKind::I32};
    fn.body.push_back(Stmt::Return{Expr::make_var("countr")});
    mod.functions.push_back(std::move(fn));

    TelosTypeChecker tc;
    const auto res = tc.check(mod);
    CHECK(!res.ok);
    CHECK(res.diagnostics.size() == 1);
    CHECK(res.diagnostics[0].stage == SynthStage::Validate);
    CHECK(res.diagnostics[0].code == "UnknownVariable");
    CHECK(res.diagnostics[0].json_path == "$.functions[0].body[0].value.name");
    CHECK(!res.diagnostics[0].candidates.empty());
    CHECK(res.diagnostics[0].candidates[0] == "counter");

    // Also test Assign to misspelled variable
    mod.functions[0].body.clear();
    mod.functions[0].body.push_back(Stmt::Assign{"countr", Expr::make_i32(1)});
    mod.functions[0].body.push_back(Stmt::Return{Expr::make_var("counter")});
    const auto res_assign = tc.check(mod);
    CHECK(!res_assign.ok);
    CHECK(res_assign.diagnostics.size() == 1);
    CHECK(res_assign.diagnostics[0].code == "UnknownVariable");
    CHECK(res_assign.diagnostics[0].json_path == "$.functions[0].body[0].name");
    CHECK(!res_assign.diagnostics[0].candidates.empty());
    CHECK(res_assign.diagnostics[0].candidates[0] == "counter");
}

void test_typecheck_missing_return() {
    using namespace telos;
    using dendron::synth::SynthStage;

    TelosModule mod;
    mod.ir_version = 1;
    mod.module_name = "ret_paths";

    FuncDecl fn;
    fn.id = "fn:choose";
    fn.name = "choose";
    fn.params = {ParamDecl{"cond", TelosType{TypeKind::Bool}}};
    fn.ret_type = TelosType{TypeKind::I32};
    fn.body.push_back(Stmt::If{
        Expr::make_var("cond"),
        {Stmt::Return{Expr::make_i32(1)}},
        {},  // else lacks Return
    });
    mod.functions.push_back(std::move(fn));

    TelosTypeChecker tc;
    const auto res_fail = tc.check(mod);
    CHECK(!res_fail.ok);
    CHECK(res_fail.diagnostics.size() == 1);
    CHECK(res_fail.diagnostics[0].stage == SynthStage::Validate);
    CHECK(res_fail.diagnostics[0].code == "MissingReturn");
    CHECK(res_fail.diagnostics[0].json_path == "$.functions[0].body");

    // When both branches return, passes!
    auto& if_stmt = std::get<Stmt::If>(mod.functions[0].body[0].node);
    if_stmt.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
    const auto res_ok = tc.check(mod);
    CHECK(res_ok.ok);
    CHECK(res_ok.diagnostics.empty());
}

void test_typecheck_if_non_bool_cond() {
    using namespace telos;
    using dendron::synth::SynthStage;

    TelosModule mod;
    mod.ir_version = 1;
    mod.module_name = "if_cond";

    FuncDecl fn;
    fn.id = "fn:f";
    fn.name = "f";
    fn.ret_type = TelosType{TypeKind::I32};
    fn.body.push_back(Stmt::If{
        Expr::make_i32(1),
        {Stmt::Return{Expr::make_i32(10)}},
        {Stmt::Return{Expr::make_i32(20)}},
    });
    mod.functions.push_back(std::move(fn));

    TelosTypeChecker tc;
    const auto res = tc.check(mod);
    CHECK(!res.ok);
    CHECK(res.diagnostics.size() == 1);
    CHECK(res.diagnostics[0].stage == SynthStage::Validate);
    CHECK(res.diagnostics[0].code == "TypeMismatch");
    CHECK(res.diagnostics[0].json_path == "$.functions[0].body[0].cond");
    CHECK(res.diagnostics[0].expected == "bool");
    CHECK(res.diagnostics[0].actual == "i32");
}

void test_typecheck_static_div_by_zero() {
    using namespace telos;
    using dendron::synth::SynthStage;

    TelosTypeChecker tc;

    // 1. i32 division by literal 0
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "div0_i32";
        FuncDecl fn;
        fn.id = "fn:d32";
        fn.name = "d32";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Div, Expr::make_i32(10), Expr::make_i32(0)),
        });
        mod.functions.push_back(std::move(fn));

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        CHECK(res.diagnostics.size() == 1);
        CHECK(res.diagnostics[0].stage == SynthStage::Validate);
        CHECK(res.diagnostics[0].code == "StaticDivByZero");
        CHECK(res.diagnostics[0].json_path == "$.functions[0].body[0].value");
    }

    // 2. i64 division by literal 0
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "div0_i64";
        FuncDecl fn;
        fn.id = "fn:d64";
        fn.name = "d64";
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Div, Expr::make_i64(10), Expr::make_i64(0)),
        });
        mod.functions.push_back(std::move(fn));

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        CHECK(res.diagnostics.size() == 1);
        CHECK(res.diagnostics[0].stage == SynthStage::Validate);
        CHECK(res.diagnostics[0].code == "StaticDivByZero");
        CHECK(res.diagnostics[0].json_path == "$.functions[0].body[0].value");
    }
}

void test_typecheck_duplicate_symbols() {
    using namespace telos;
    using dendron::synth::SynthStage;

    TelosTypeChecker tc;

    // 1. Duplicate symbol_id across extern and function
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "dup_id";
        mod.externs.push_back(ExternFuncDecl{"sym:foo", "c_foo", {}, TelosType{TypeKind::Void}, EffectBits::Pure});
        FuncDecl fn;
        fn.id = "sym:foo";
        fn.name = "fn_foo";
        fn.ret_type = TelosType{TypeKind::Void};
        mod.functions.push_back(std::move(fn));

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        CHECK(res.diagnostics.size() == 1);
        CHECK(res.diagnostics[0].stage == SynthStage::Validate);
        CHECK(res.diagnostics[0].code == "DuplicateSymbolId");
        CHECK(res.diagnostics[0].json_path == "$.functions[0].id");
    }

    // 2. Conflicting C ABI symbol name between extern c_name and export_c function
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "dup_csym";
        mod.externs.push_back(ExternFuncDecl{"extern:puts", "puts", {}, TelosType{TypeKind::Void}, EffectBits::Ffi});
        FuncDecl fn;
        fn.id = "fn:puts_impl";
        fn.name = "puts";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::Void};
        mod.functions.push_back(std::move(fn));

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        CHECK(res.diagnostics.size() == 1);
        CHECK(res.diagnostics[0].stage == SynthStage::Validate);
        CHECK(res.diagnostics[0].code == "DuplicateCSymbol");
        CHECK(res.diagnostics[0].json_path == "$.functions[0].name");
    }

    // 3. Conflicting "main" functions even with export_c == false
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "dup_main";
        FuncDecl f1;
        f1.id = "fn:main1";
        f1.name = "main";
        f1.export_c = false;
        f1.ret_type = TelosType{TypeKind::Void};
        FuncDecl f2;
        f2.id = "fn:main2";
        f2.name = "main";
        f2.export_c = false;
        f2.ret_type = TelosType{TypeKind::Void};
        mod.functions.push_back(std::move(f1));
        mod.functions.push_back(std::move(f2));

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        CHECK(res.diagnostics.size() == 1);
        CHECK(res.diagnostics[0].code == "DuplicateCSymbol");
        CHECK(res.diagnostics[0].json_path == "$.functions[1].name");
    }

    // 4. Module version (99), empty module_name, undeclared/invalid compound types, invalid effect bits, void/dup params
    {
        TelosModule mod;
        mod.ir_version = 99;
        mod.module_name = "";
        ExternFuncDecl ext;
        ext.id = "extern:bad";
        ext.c_name = "bad";
        ext.params = {
            ParamDecl{"p", TelosType{TypeKind::Void}},
            ParamDecl{"p", TelosType::make_struct("UndeclaredStruct")},
        };
        ext.ret_type = TelosType::make_handle("");
        ext.effects = 0x8000u;
        mod.externs.push_back(std::move(ext));

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        bool has_ver = false;
        bool has_mod_name = false;
        bool has_unknown_type = false;
        bool has_invalid_type = false;
        bool has_invalid_eff = false;
        bool has_dup_param = false;
        for (const auto& d : res.diagnostics) {
            CHECK(d.stage == SynthStage::Validate);
            if (d.json_path == "$.ir_version") has_ver = true;
            if (d.json_path == "$.module_name") has_mod_name = true;
            if (d.code == "UnknownType") has_unknown_type = true;
            if (d.code == "InvalidType") has_invalid_type = true;
            if (d.json_path == "$.externs[0].effects") has_invalid_eff = true;
            if (d.json_path == "$.externs[0].params[1].name") has_dup_param = true;
        }
        CHECK(has_ver);
        CHECK(has_mod_name);
        CHECK(has_unknown_type);
        CHECK(has_invalid_type);
        CHECK(has_invalid_eff);
        CHECK(has_dup_param);
    }
}

void test_typecheck_scoping_and_uninit_let() {
    using namespace telos;
    using dendron::synth::SynthStage;

    TelosTypeChecker tc;

    // 1. Uninitialized Let followed by Return(Var) PASSES type checking (left for Task 4 IFDS)
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "uninit_ok";
        FuncDecl fn;
        fn.id = "fn:u";
        fn.name = "u";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, std::nullopt});
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});
        mod.functions.push_back(std::move(fn));

        const auto res = tc.check(mod);
        CHECK(res.ok);
        CHECK(res.diagnostics.empty());
    }

    // 2. Variable declared inside then_body is NOT visible after If OR inside else_body
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "scope_leak";
        FuncDecl fn;
        fn.id = "fn:s";
        fn.name = "s";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::If{
            Expr::make_bool(true),
            {Stmt::Let{"inner", TelosType{TypeKind::I32}, Expr::make_i32(42)}},
            {Stmt::ExprStmt{Expr::make_var("inner")}},
        });
        fn.body.push_back(Stmt::Return{Expr::make_var("inner")});
        mod.functions.push_back(std::move(fn));

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        CHECK(res.diagnostics.size() == 2);
        CHECK(res.diagnostics[0].code == "UnknownVariable");
        CHECK(res.diagnostics[0].json_path == "$.functions[0].body[0].else_body[0].expr.name");
        CHECK(res.diagnostics[1].code == "UnknownVariable");
        CHECK(res.diagnostics[1].json_path == "$.functions[0].body[1].value.name");
    }

    // 3. Self-referential `let x = x` fails with UnknownVariable
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "self_let";
        FuncDecl fn;
        fn.id = "fn:self";
        fn.name = "self";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_var("x")});
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});
        mod.functions.push_back(std::move(fn));

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        CHECK(res.diagnostics.size() == 1);
        CHECK(res.diagnostics[0].code == "UnknownVariable");
        CHECK(res.diagnostics[0].json_path == "$.functions[0].body[0].init.name");
    }

    // 4. Duplicate Let in same scope fails with DuplicateVariable; inner scope shadowing passes
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "dup_var";
        FuncDecl fn;
        fn.id = "fn:dv";
        fn.name = "dv";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(1)});
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(2)});
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});
        mod.functions.push_back(std::move(fn));

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        CHECK(res.diagnostics.size() == 1);
        CHECK(res.diagnostics[0].code == "DuplicateVariable");
        CHECK(res.diagnostics[0].json_path == "$.functions[0].body[1].name");

        // Shadowing in inner If scope is allowed
        mod.functions[0].body[1] = Stmt::If{
            Expr::make_bool(true),
            {Stmt::Let{"x", TelosType{TypeKind::Bool}, Expr::make_bool(false)}},
            {},
        };
        const auto res_shadow = tc.check(mod);
        CHECK(res_shadow.ok);
        CHECK(res_shadow.diagnostics.empty());
    }

    // 5. Arg count mismatch, arg type mismatch, void/non-void return mismatches, unary/binary type mismatches
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "mismatches";
        mod.externs.push_back(ExternFuncDecl{
            "extern:puts", "puts", {ParamDecl{"s", TelosType{TypeKind::StrZ}}},
            TelosType{TypeKind::I32}, EffectBits::Ffi | EffectBits::Io});

        // f0: arg count mismatch + arg type mismatch + unary/binary mismatches + non-void bare return
        FuncDecl f0;
        f0.id = "fn:f0";
        f0.name = "f0";
        f0.ret_type = TelosType{TypeKind::I32};
        f0.effects = EffectBits::Ffi | EffectBits::Io;
        f0.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:puts", {})});
        f0.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:puts", {Expr::make_i32(5)})});
        f0.body.push_back(Stmt::ExprStmt{Expr::make_unary(UnaryOp::Neg, Expr::make_bool(true))});
        f0.body.push_back(Stmt::ExprStmt{Expr::make_unary(UnaryOp::Not, Expr::make_i32(1))});
        f0.body.push_back(Stmt::ExprStmt{Expr::make_binary(BinaryOp::Add, Expr::make_i32(1), Expr::make_i64(2))});
        f0.body.push_back(Stmt::ExprStmt{Expr::make_binary(BinaryOp::And, Expr::make_bool(true), Expr::make_i32(0))});
        f0.body.push_back(Stmt::ExprStmt{Expr::make_binary(BinaryOp::Eq, Expr::make_str_z("a"), Expr::make_str_z("b"))});
        f0.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(f0));

        // f1: void function returning a value
        FuncDecl f1;
        f1.id = "fn:f1";
        f1.name = "f1";
        f1.ret_type = TelosType{TypeKind::Void};
        f1.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mod.functions.push_back(std::move(f1));

        // f2: contracts (requires non-bool, ensures with `result` valid + impure call rejected)
        FuncDecl f2;
        f2.id = "fn:f2";
        f2.name = "f2";
        f2.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        f2.ret_type = TelosType{TypeKind::I32};
        f2.effects = EffectBits::Ffi | EffectBits::Io;
        f2.requires_exprs.push_back(Expr::make_var("x"));  // i32 != bool
        f2.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(0)));  // valid
        f2.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_call("extern:puts", {Expr::make_str_z("impure")}),
            Expr::make_i32(0)));  // impure contract -> EffectViolation
        f2.body.push_back(Stmt::Return{Expr::make_var("x")});
        mod.functions.push_back(std::move(f2));

        const auto res = tc.check(mod);
        CHECK(!res.ok);

        auto has_diag = [&](std::string_view code, std::string_view path) {
            for (const auto& d : res.diagnostics) {
                if (d.code == code && d.json_path == path) {
                    return true;
                }
            }
            return false;
        };

        CHECK(has_diag("ArgCountMismatch", "$.functions[0].body[0].expr.args"));
        CHECK(has_diag("TypeMismatch", "$.functions[0].body[1].expr.args[0]"));
        CHECK(has_diag("TypeMismatch", "$.functions[0].body[2].expr.operand"));
        CHECK(has_diag("TypeMismatch", "$.functions[0].body[3].expr.operand"));
        CHECK(has_diag("TypeMismatch", "$.functions[0].body[4].expr.rhs"));
        CHECK(has_diag("TypeMismatch", "$.functions[0].body[5].expr.rhs"));
        CHECK(has_diag("TypeMismatch", "$.functions[0].body[6].expr.lhs"));
        CHECK(has_diag("TypeMismatch", "$.functions[0].body[7]"));
        CHECK(has_diag("TypeMismatch", "$.functions[1].body[0].value"));
        CHECK(has_diag("TypeMismatch", "$.functions[2].requires[0]"));
        CHECK(has_diag("EffectViolation", "$.functions[2].ensures[1].lhs"));
    }

    // 6. Null operand & depth limit fail closed
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "null_and_deep";
        FuncDecl f_null;
        f_null.id = "fn:null";
        f_null.name = "null_op";
        f_null.ret_type = TelosType{TypeKind::I32};
        f_null.body.push_back(Stmt::Return{Expr(Expr::Unary{UnaryOp::Neg, nullptr})});
        mod.functions.push_back(std::move(f_null));

        Expr deep = Expr::make_i32(1);
        for (uint32_t i = 0; i <= kMaxIrDepth; ++i) {
            deep = Expr::make_unary(UnaryOp::Neg, std::move(deep));
        }
        FuncDecl f_deep;
        f_deep.id = "fn:deep";
        f_deep.name = "deep_op";
        f_deep.ret_type = TelosType{TypeKind::I32};
        f_deep.body.push_back(Stmt::Return{std::move(deep)});
        mod.functions.push_back(std::move(f_deep));

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        bool saw_null = false;
        bool saw_depth = false;
        for (const auto& d : res.diagnostics) {
            CHECK(d.stage == SynthStage::Validate);
            if (d.code == "NullOperand" && d.json_path == "$.functions[0].body[0].value.operand") {
                saw_null = true;
            }
            if (d.code == "DepthLimitExceeded") {
                saw_depth = true;
            }
        }
        CHECK(saw_null);
        CHECK(saw_depth);
    }

    // 7. Let Void type, Let init mismatch, Assign type mismatch, Binary null operands, and valid U8 Eq/Neq
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "extra_edge_cases";

        FuncDecl f_ok;
        f_ok.id = "fn:u8eq";
        f_ok.name = "u8eq";
        f_ok.params = {ParamDecl{"a", TelosType{TypeKind::U8}}, ParamDecl{"b", TelosType{TypeKind::U8}}};
        f_ok.ret_type = TelosType{TypeKind::Bool};
        f_ok.body.push_back(Stmt::Return{Expr::make_binary(BinaryOp::Eq, Expr::make_var("a"), Expr::make_var("b"))});
        mod.functions.push_back(std::move(f_ok));

        const auto res_u8 = tc.check(mod);
        CHECK(res_u8.ok);
        CHECK(res_u8.diagnostics.empty());

        FuncDecl f_bad;
        f_bad.id = "fn:bad";
        f_bad.name = "bad";
        f_bad.ret_type = TelosType{TypeKind::Void};
        f_bad.body.push_back(Stmt::Let{"v", TelosType{TypeKind::Void}, std::nullopt});
        f_bad.body.push_back(Stmt::Let{"n", TelosType{TypeKind::I32}, Expr::make_bool(true)});
        f_bad.body.push_back(Stmt::Assign{"n", Expr::make_str_z("oops")});
        f_bad.body.push_back(Stmt::ExprStmt{Expr(Expr::Binary{BinaryOp::Add, nullptr, nullptr})});
        mod.functions.push_back(std::move(f_bad));

        const auto res_bad = tc.check(mod);
        CHECK(!res_bad.ok);
        auto has_diag = [&](std::string_view code, std::string_view path) {
            for (const auto& d : res_bad.diagnostics) {
                if (d.code == code && d.json_path == path) {
                    return true;
                }
            }
            return false;
        };
        CHECK(has_diag("TypeMismatch", "$.functions[1].body[0].type"));
        CHECK(has_diag("TypeMismatch", "$.functions[1].body[1].init"));
        CHECK(has_diag("TypeMismatch", "$.functions[1].body[2].value"));
        CHECK(has_diag("NullOperand", "$.functions[1].body[3].expr.lhs"));
        CHECK(has_diag("NullOperand", "$.functions[1].body[3].expr.rhs"));
    }
}

void test_typecheck_identifier_validation() {
    using namespace telos;
    using dendron::ErrorCode;
    using dendron::synth::SynthStage;

    TelosTypeChecker tc;

    // 1. C-header injection attempts in fn.name and param.name (both FuncDecl and ExternFuncDecl)
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "ident_injection";

        ExternFuncDecl ext;
        ext.id = "extern:bad_param";
        ext.c_name = "valid_ext";
        ext.params = {ParamDecl{"p); #include <evil.h> //", TelosType{TypeKind::I32}}};
        ext.ret_type = TelosType{TypeKind::Void};
        ext.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(ext));

        FuncDecl fn;
        fn.id = "fn:injected";
        fn.name = "foo() { }\n#include <evil.h>";
        fn.export_c = true;
        fn.params = {ParamDecl{"a); #include <evil.h> //", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mod.functions.push_back(std::move(fn));

        const auto res = tc.check(mod);
        CHECK(!res.ok);

        auto has_invalid_ident = [&](std::string_view path) {
            for (const auto& d : res.diagnostics) {
                if (d.stage == SynthStage::Validate &&
                    d.error_code == ErrorCode::DomainValidationFailed &&
                    d.code == "InvalidIdentifier" &&
                    d.json_path == path &&
                    d.expected == "[A-Za-z_][A-Za-z0-9_]*") {
                    return true;
                }
            }
            return false;
        };

        CHECK(has_invalid_ident("$.externs[0].params[0].name"));
        CHECK(has_invalid_ident("$.functions[0].name"));
        CHECK(has_invalid_ident("$.functions[0].params[0].name"));
    }

    // 2. Space/paren in let.name and invalid ext.c_name
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "ident_bad_let_and_extern";

        ExternFuncDecl ext1;
        ext1.id = "extern:num";
        ext1.c_name = "123bad";
        ext1.ret_type = TelosType{TypeKind::Void};
        ext1.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(ext1));

        ExternFuncDecl ext2;
        ext2.id = "extern:semi";
        ext2.c_name = "puts;evil";
        ext2.ret_type = TelosType{TypeKind::Void};
        ext2.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(ext2));

        FuncDecl fn;
        fn.id = "fn:bad_lets";
        fn.name = "bad_lets";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"bad name", TelosType{TypeKind::I32}, Expr::make_i32(1)});
        fn.body.push_back(Stmt::Let{"a(b)", TelosType{TypeKind::I32}, Expr::make_i32(2)});
        fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mod.functions.push_back(std::move(fn));

        const auto res = tc.check(mod);
        CHECK(!res.ok);

        auto has_invalid_ident = [&](std::string_view path, std::string_view actual) {
            for (const auto& d : res.diagnostics) {
                if (d.stage == SynthStage::Validate &&
                    d.error_code == ErrorCode::DomainValidationFailed &&
                    d.code == "InvalidIdentifier" &&
                    d.json_path == path &&
                    d.expected == "[A-Za-z_][A-Za-z0-9_]*" &&
                    d.actual == actual) {
                    return true;
                }
            }
            return false;
        };

        CHECK(has_invalid_ident("$.externs[0].c_name", "123bad"));
        CHECK(has_invalid_ident("$.externs[1].c_name", "puts;evil"));
        CHECK(has_invalid_ident("$.functions[0].body[0].name", "bad name"));
        CHECK(has_invalid_ident("$.functions[0].body[1].name", "a(b)"));
    }

    // 3. Valid identifiers with underscores and digits (plus colon-namespaced symbol ids) pass cleanly
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "ident_valid";

        ExternFuncDecl ext;
        ext.id = "extern:_c_helper_1";
        ext.c_name = "_c_helper_1";
        ext.params = {ParamDecl{"_arg_0", TelosType{TypeKind::I32}}};
        ext.ret_type = TelosType{TypeKind::I32};
        ext.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(ext));

        FuncDecl helper;
        helper.id = "fn:_helper_2";
        helper.name = "_helper_2";
        helper.export_c = false;
        helper.params = {ParamDecl{"_x1", TelosType{TypeKind::I32}}};
        helper.ret_type = TelosType{TypeKind::I32};
        helper.body.push_back(Stmt::Let{"_tmp_9", TelosType{TypeKind::I32}, Expr::make_var("_x1")});
        helper.body.push_back(Stmt::Return{Expr::make_var("_tmp_9")});
        mod.functions.push_back(std::move(helper));

        FuncDecl add_fn;
        add_fn.id = "fn:telos_add";
        add_fn.name = "telos_add";
        add_fn.export_c = true;
        add_fn.params = {
            ParamDecl{"a_1", TelosType{TypeKind::I32}},
            ParamDecl{"b_2", TelosType{TypeKind::I32}},
        };
        add_fn.ret_type = TelosType{TypeKind::I32};
        add_fn.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add,
            Expr::make_call("fn:_helper_2", {Expr::make_var("a_1")}),
            Expr::make_var("b_2"))});
        mod.functions.push_back(std::move(add_fn));

        const auto res = tc.check(mod);
        CHECK(res.ok);
        CHECK(res.diagnostics.empty());
    }
}

void test_v2_while_extern_contracts_and_tests_bijection() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 1. Hello World v1 canonical JSON & S-expr remain 100% byte-for-byte Milestone 1 compatible
    {
        const TelosModule hw = make_hello_world_module();
        CHECK(!uses_v2_features(hw));
        const std::string hw_json = encode_json(hw);
        CHECK(hw_json.find("\"tests\"") == std::string::npos);
        CHECK(hw_json.find("\"requires\"") != std::string::npos);  // FuncDecl has requires:[]
        const std::string hw_sexpr = encode_sexpr(hw);
        CHECK(hw_sexpr.find("ir_version") == std::string::npos);
        const std::string_view expected_m1_sexpr =
            "(module \"hello\"\n"
            "  (extern \"extern:puts\" (c_name \"puts\") (params (s str_z)) (ret i32) (effects ffi io))\n"
            "  (fn \"fn:main\" (name \"main\") (export_c true) (params) (ret i32) (effects ffi io)\n"
            "    (body\n"
            "      (expr (call \"extern:puts\" (str_z \"Hello, World!\")))\n"
            "      (ret (i32 0)))))";
        CHECK(hw_sexpr == expected_m1_sexpr);
    }

    // 2. Full v2 module with Stmt::While, ExternFuncDecl contracts, and TestDecls
    TelosModule v2;
    v2.ir_version = 2;
    v2.module_name = "v2_full";

    ExternFuncDecl ext;
    ext.id = "extern:clamp_pos";
    ext.c_name = "clamp_pos";
    ext.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
    ext.ret_type = TelosType{TypeKind::I32};
    ext.effects = EffectBits::Ffi;
    ext.requires_exprs.push_back(
        Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i32(-1000)));
    ext.ensures_exprs.push_back(
        Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(0)));
    v2.externs.push_back(std::move(ext));

    FuncDecl sum_fn;
    sum_fn.id = "fn:sum_to";
    sum_fn.name = "sum_to";
    sum_fn.export_c = true;
    sum_fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
    sum_fn.ret_type = TelosType{TypeKind::I32};
    sum_fn.effects = EffectBits::Pure;
    sum_fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
    sum_fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});
    std::vector<Expr> invs;
    invs.push_back(Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i32(0)));
    invs.push_back(Expr::make_binary(BinaryOp::Gte, Expr::make_var("acc"), Expr::make_i32(0)));
    std::vector<Stmt> loop_body;
    loop_body.push_back(Stmt::Assign{
        "acc",
        Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_var("i")),
    });
    loop_body.push_back(Stmt::Assign{
        "i",
        Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1)),
    });
    sum_fn.body.push_back(Stmt::make_while(
        Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
        std::move(invs),
        Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
        std::move(loop_body)));
    sum_fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
    v2.functions.push_back(std::move(sum_fn));

    FuncDecl noop_fn;
    noop_fn.id = "fn:noop";
    noop_fn.name = "noop";
    noop_fn.export_c = true;
    noop_fn.ret_type = TelosType{TypeKind::Void};
    noop_fn.body.push_back(Stmt::Return{std::nullopt});
    v2.functions.push_back(std::move(noop_fn));

    v2.tests.push_back(TestDecl{
        "test:sum_5",
        "fn:sum_to",
        {Expr::make_i32(5)},
        Expr::make_i32(10),
        false,
    });
    v2.tests.push_back(TestDecl{
        "test:sum_neg",
        "fn:sum_to",
        {Expr::make_unary(UnaryOp::Neg, Expr::make_i32(3))},
        Expr::make_i32(0),
        true,
    });
    v2.tests.push_back(TestDecl{
        "test:noop_run",
        "fn:noop",
        {},
        std::nullopt,
        true,
    });

    CHECK(uses_v2_features(v2));

    // Deep copy/clone independence on Stmt::While
    {
        Stmt cloned = v2.functions[0].body[2].clone();
        CHECK(cloned == v2.functions[0].body[2]);
        Stmt copied = cloned;
        CHECK(copied == cloned);
        Stmt moved = std::move(copied);
        CHECK(moved == v2.functions[0].body[2]);
    }

    // Tri-format bijection check helper
    auto check_bijection = [](const TelosModule& mod) {
        const std::string j = encode_json(mod);
        const auto dj = decode_json(j);
        CHECK(dj.ok);
        CHECK(dj.diagnostics.empty());
        CHECK(dj.value == mod);
        CHECK(encode_json(dj.value) == j);

        const auto auto_j = decode_telos_auto("  " + j);
        CHECK(auto_j.ok);
        CHECK(auto_j.value == mod);

        const auto l3 = encode_lite3(mod);
        CHECK(l3.ok);
        CHECK(l3.diagnostics.empty());
        const auto dl3_buf = decode_lite3(l3.value);
        CHECK(dl3_buf.ok);
        CHECK(dl3_buf.value == mod);
        const auto dl3_span =
            decode_lite3(std::span<const uint8_t>(l3.value.data(), l3.value.size()));
        CHECK(dl3_span.ok);
        CHECK(dl3_span.value == mod);

        const std::string sx = encode_sexpr(mod);
        const auto dsx = decode_sexpr(sx);
        CHECK(dsx.ok);
        CHECK(dsx.diagnostics.empty());
        CHECK(dsx.value == mod);
        CHECK(encode_sexpr(dsx.value) == sx);

        const auto auto_sx = decode_telos_auto("\n; comment\n" + sx);
        CHECK(auto_sx.ok);
        CHECK(auto_sx.value == mod);
    };

    // Case A: ir_version == 2 && uses_v2_features == true (S-expr omits ir_version, decodes as 2)
    check_bijection(v2);
    CHECK(encode_sexpr(v2).find("(ir_version") == std::string::npos);

    // Case B: ir_version == 2 && uses_v2_features == false (S-expr emits (ir_version 2))
    {
        TelosModule v2_plain = make_hello_world_module();
        v2_plain.ir_version = 2;
        CHECK(!uses_v2_features(v2_plain));
        CHECK(encode_sexpr(v2_plain).find("(ir_version 2)") != std::string::npos);
        check_bijection(v2_plain);
    }

    // Case C: ir_version == 1 && uses_v2_features == true (S-expr emits (ir_version 1))
    {
        TelosModule v1_with_v2 = v2;
        v1_with_v2.ir_version = 1;
        CHECK(uses_v2_features(v1_with_v2));
        CHECK(encode_sexpr(v1_with_v2).find("(ir_version 1)") != std::string::npos);
        check_bijection(v1_with_v2);
    }

    // 3. uses_v2_features detects while nested inside If::else_body
    {
        TelosModule nested_mod = make_hello_world_module();
        CHECK(!uses_v2_features(nested_mod));
        Stmt::If wrap;
        wrap.cond = Expr::make_bool(true);
        wrap.else_body.push_back(Stmt::make_while(Expr::make_bool(false), {}, std::nullopt, {}));
        nested_mod.functions[0].body.insert(nested_mod.functions[0].body.begin(), std::move(wrap));
        CHECK(uses_v2_features(nested_mod));
    }

    // 4. 85-deep nested while chain round-trips across JSON, Lite3, and S-expr
    {
        Stmt cur = Stmt::Return{Expr::make_i32(0)};
        for (uint32_t i = 0; i < 85; ++i) {
            std::vector<Stmt> b;
            b.push_back(std::move(cur));
            cur = Stmt::make_while(Expr::make_bool(false), {}, std::nullopt, std::move(b));
        }
        TelosModule deep_while;
        deep_while.ir_version = 2;
        deep_while.module_name = "while_chain_85";
        FuncDecl fn;
        fn.id = "fn:w85";
        fn.name = "w85";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(std::move(cur));
        deep_while.functions.push_back(std::move(fn));
        check_bijection(deep_while);
    }

    // 5. Invalid ir_version (0, 14) & duplicate (ir_version ...) rejected
    {
        const auto rj = decode_json(R"({"ir_version":14,"module_name":"bad","externs":[],"functions":[]})");
        CHECK(!rj.ok);
        CHECK(!rj.diagnostics.empty());
        if (!rj.diagnostics.empty()) {
            CHECK(rj.diagnostics[0].code == "UnsupportedIrVersion");
        }

        const auto rs9 = decode_sexpr(R"lisp((module "bad" (ir_version 14)))lisp");
        CHECK(!rs9.ok);
        CHECK(!rs9.diagnostics.empty());
        if (!rs9.diagnostics.empty()) {
            CHECK(rs9.diagnostics[0].code == "UnsupportedIrVersion");
        }

        const auto rs_dup = decode_sexpr(R"lisp((module "bad" (ir_version 2) (ir_version 2)))lisp");
        CHECK(!rs_dup.ok);
        CHECK(!rs_dup.diagnostics.empty());
        CHECK(rs_dup.diagnostics[0].code == "DuplicateClause");

        // Malformed while clauses (missing body, duplicate invariant)
        const auto rw_missing = decode_sexpr(R"lisp(
            (module "m"
              (fn "fn:f" (name "f") (export_c false) (params) (ret void) (effects)
                (body (while (bool false) (invariant (bool true))))))
        )lisp");
        CHECK(!rw_missing.ok);
        CHECK(!rw_missing.diagnostics.empty());
        CHECK(rw_missing.diagnostics[0].stage == SynthStage::Decode);

        const auto rw_dup = decode_sexpr(R"lisp(
            (module "m"
              (fn "fn:f" (name "f") (export_c false) (params) (ret void) (effects)
                (body (while (bool false) (decreases (i32 1)) (decreases (i32 2)) (body)))))
        )lisp");
        CHECK(!rw_dup.ok);
        CHECK(!rw_dup.diagnostics.empty());
        CHECK(rw_dup.diagnostics[0].code == "DuplicateClause");
    }

    // 6. sexpr_grammar_spec documents v0.2 constructs
    {
        const std::string grammar = sexpr_grammar_spec();
        CHECK(grammar.find("ir_version") != std::string::npos);
        CHECK(grammar.find("(while") != std::string::npos);
        CHECK(grammar.find("(invariant") != std::string::npos);
        CHECK(grammar.find("(decreases") != std::string::npos);
        CHECK(grammar.find("(test") != std::string::npos);
    }
}

void test_v2_patch_tests_json_roundtrip() {
    using namespace telos;

    TelosPatch patch;
    patch.upsert_tests.push_back(TestDecl{
        "test:add_basic",
        "fn:add",
        {Expr::make_i32(2), Expr::make_i32(3)},
        Expr::make_i32(5),
        false,
    });
    patch.upsert_tests.push_back(TestDecl{
        "test:add_neg_synth",
        "fn:add",
        {Expr::make_unary(UnaryOp::Neg, Expr::make_i32(4)), Expr::make_i32(1)},
        Expr::make_unary(UnaryOp::Neg, Expr::make_i32(3)),
        true,
    });
    patch.upsert_tests.push_back(TestDecl{
        "test:void_call",
        "fn:noop",
        {},
        std::nullopt,
        true,
    });
    patch.remove_test_ids = {"test:obsolete_1", "test:obsolete_2"};

    const std::string encoded = encode_patch_json(patch);
    CHECK(encoded.find("\"upsert_tests\"") != std::string::npos);
    CHECK(encoded.find("\"remove_test_ids\"") != std::string::npos);

    const auto decoded = decode_patch_json(encoded);
    CHECK(decoded.ok);
    CHECK(decoded.diagnostics.empty());
    CHECK(decoded.value == patch);
    CHECK(encode_patch_json(decoded.value) == encoded);

    // Invalid types for upsert_tests / remove_test_ids fail cleanly
    const auto bad1 = decode_patch_json(R"({"upsert_tests": "not_an_array"})");
    CHECK(!bad1.ok);
    CHECK(!bad1.diagnostics.empty());
    CHECK(bad1.diagnostics[0].code == "TypeMismatch");

    const auto bad2 = decode_patch_json(R"({"remove_test_ids": [123]})");
    CHECK(!bad2.ok);
    CHECK(!bad2.diagnostics.empty());
    CHECK(bad2.diagnostics[0].code == "TypeMismatch");
}

void test_typecheck_while_and_tests() {
    using namespace telos;
    using dendron::synth::SynthStage;

    TelosTypeChecker tc;

    auto has_diag = [](const TypeCheckResult& r, std::string_view code, std::string_view path) {
        for (const auto& d : r.diagnostics) {
            if (d.code == code && d.json_path == path && d.stage == SynthStage::Validate) {
                return true;
            }
        }
        return false;
    };

    // 1. Valid v2 module with while (invariants + decreases), extern contracts, and valid tests
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "valid_v2";

        ExternFuncDecl ext;
        ext.id = "extern:io_check";
        ext.c_name = "io_check";
        ext.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        ext.ret_type = TelosType{TypeKind::I32};
        ext.effects = EffectBits::Ffi | EffectBits::Io;
        ext.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i32(0)));
        ext.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(0)));
        mod.externs.push_back(std::move(ext));

        FuncDecl fn;
        fn.id = "fn:count_down";
        fn.name = "count_down";
        fn.export_c = true;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_var("n")});
        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i64(0)));
        std::vector<Stmt> wbody;
        wbody.push_back(Stmt::Let{"step", TelosType{TypeKind::I64}, Expr::make_i64(1)});
        wbody.push_back(Stmt::Assign{
            "i",
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("i"), Expr::make_var("step")),
        });
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("i"), Expr::make_i64(0)),
            std::move(invs),
            Expr::make_var("i"),
            std::move(wbody)));
        fn.body.push_back(Stmt::Return{Expr::make_var("i")});
        mod.functions.push_back(std::move(fn));

        FuncDecl void_fn;
        void_fn.id = "fn:ping";
        void_fn.name = "ping";
        void_fn.params = {ParamDecl{"msg", TelosType{TypeKind::StrZ}},
                          ParamDecl{"flag", TelosType{TypeKind::Bool}}};
        void_fn.ret_type = TelosType{TypeKind::Void};
        void_fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(void_fn));

        mod.tests.push_back(TestDecl{
            "test:neg_i64",
            "fn:count_down",
            {Expr::make_unary(UnaryOp::Neg, Expr::make_i64(5))},
            Expr::make_unary(UnaryOp::Neg, Expr::make_i64(5)),
            false,
        });
        mod.tests.push_back(TestDecl{
            "test:ping_void",
            "fn:ping",
            {Expr::make_str_z("hi"), Expr::make_bool(true)},
            std::nullopt,
            true,
        });

        const auto res = tc.check(mod);
        CHECK(res.ok);
        CHECK(res.diagnostics.empty());
    }

    // 2. While errors: non-bool cond, non-bool invariant, effectful invariant/decreases,
    //    non-int decreases, body scope escape, and conservative definite_return (MissingReturn)
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "bad_while";

        ExternFuncDecl ext_bool;
        ext_bool.id = "extern:impure_bool";
        ext_bool.c_name = "impure_bool";
        ext_bool.ret_type = TelosType{TypeKind::Bool};
        ext_bool.effects = EffectBits::Ffi | EffectBits::Io;
        mod.externs.push_back(std::move(ext_bool));

        ExternFuncDecl ext_i32;
        ext_i32.id = "extern:impure_i32";
        ext_i32.c_name = "impure_i32";
        ext_i32.ret_type = TelosType{TypeKind::I32};
        ext_i32.effects = EffectBits::Ffi | EffectBits::Io;
        mod.externs.push_back(std::move(ext_i32));

        // Function 0: bad cond, bad invariant, effectful invariant, effectful decreases, scope escape
        FuncDecl f0;
        f0.id = "fn:bad_w0";
        f0.name = "bad_w0";
        f0.ret_type = TelosType{TypeKind::I32};
        f0.effects = EffectBits::Ffi | EffectBits::Io;
        std::vector<Expr> invs;
        invs.push_back(Expr::make_i32(42));                              // non-bool
        invs.push_back(Expr::make_call("extern:impure_bool", {}));       // effectful
        std::vector<Stmt> wbody;
        wbody.push_back(Stmt::Let{"inner_only", TelosType{TypeKind::I32}, Expr::make_i32(7)});
        f0.body.push_back(Stmt::make_while(
            Expr::make_i32(1),                                           // non-bool cond
            std::move(invs),
            Expr::make_call("extern:impure_i32", {}),                    // effectful decreases
            std::move(wbody)));
        f0.body.push_back(Stmt::Return{Expr::make_var("inner_only")});   // scope escape
        mod.functions.push_back(std::move(f0));

        // Function 1: non-int decreases & return ONLY inside while -> MissingReturn
        FuncDecl f1;
        f1.id = "fn:bad_w1";
        f1.name = "bad_w1";
        f1.ret_type = TelosType{TypeKind::I32};
        std::vector<Stmt> wbody1;
        wbody1.push_back(Stmt::Return{Expr::make_i32(1)});
        f1.body.push_back(Stmt::make_while(
            Expr::make_bool(true),
            {},
            Expr::make_bool(false),                                      // non-int decreases
            std::move(wbody1)));
        mod.functions.push_back(std::move(f1));

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        CHECK(has_diag(res, "TypeMismatch", "$.functions[0].body[0].cond"));
        CHECK(has_diag(res, "TypeMismatch", "$.functions[0].body[0].invariants[0]"));
        CHECK(has_diag(res, "EffectViolation", "$.functions[0].body[0].invariants[1]"));
        CHECK(has_diag(res, "EffectViolation", "$.functions[0].body[0].decreases"));
        CHECK(has_diag(res, "UnknownVariable", "$.functions[0].body[1].value.name"));
        CHECK(has_diag(res, "TypeMismatch", "$.functions[1].body[0].decreases"));
        CHECK(has_diag(res, "MissingReturn", "$.functions[1].body"));
    }

    // 3. Invalid extern contracts (non-bool requires, effectful ensures, 'result' on void extern)
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "bad_ext_contracts";

        ExternFuncDecl ext_io;
        ext_io.id = "extern:side_eff";
        ext_io.c_name = "side_eff";
        ext_io.ret_type = TelosType{TypeKind::Bool};
        ext_io.effects = EffectBits::Ffi | EffectBits::Io;
        mod.externs.push_back(std::move(ext_io));

        ExternFuncDecl ext_bad;
        ext_bad.id = "extern:bad_c";
        ext_bad.c_name = "bad_c";
        ext_bad.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        ext_bad.ret_type = TelosType{TypeKind::Void};
        ext_bad.effects = EffectBits::Ffi;
        ext_bad.requires_exprs.push_back(Expr::make_var("x"));  // i32, not bool
        ext_bad.ensures_exprs.push_back(Expr::make_call("extern:side_eff", {}));  // effectful
        ext_bad.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i32(0)));  // void has no result
        mod.externs.push_back(std::move(ext_bad));

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        CHECK(has_diag(res, "TypeMismatch", "$.externs[1].requires[0]"));
        CHECK(has_diag(res, "EffectViolation", "$.externs[1].ensures[0]"));
        CHECK(has_diag(res, "UnknownVariable", "$.externs[1].ensures[1].lhs.name"));
    }

    // 4. TestDecl validation cases + ranked UnknownTestTarget over functions ONLY (not externs!)
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "bad_tests";

        ExternFuncDecl ext;
        ext.id = "extern:add_ext";
        ext.c_name = "add_ext";
        ext.params = {ParamDecl{"a", TelosType{TypeKind::I32}}};
        ext.ret_type = TelosType{TypeKind::I32};
        ext.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(ext));

        FuncDecl fn_add;
        fn_add.id = "fn:add_nums";
        fn_add.name = "add_nums";
        fn_add.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        fn_add.ret_type = TelosType{TypeKind::I32};
        fn_add.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b"))});
        mod.functions.push_back(std::move(fn_add));

        FuncDecl fn_void;
        fn_void.id = "fn:do_nothing";
        fn_void.name = "do_nothing";
        fn_void.ret_type = TelosType{TypeKind::Void};
        fn_void.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn_void));

        // tests[0]: empty id + typo target_fn_id ("fn:add_numz") -> ranked candidates must include fn:add_nums and NOT extern:add_ext
        mod.tests.push_back(TestDecl{"", "fn:add_numz", {}, std::nullopt, false});
        // tests[1]: targeting extern -> UnknownTestTarget
        mod.tests.push_back(TestDecl{"t1", "extern:add_ext", {Expr::make_i32(1)}, Expr::make_i32(1), false});
        // tests[2]: duplicate id ("t1") + arg count mismatch + non-literal arg + missing expected_ret
        mod.tests.push_back(TestDecl{
            "t1",
            "fn:add_nums",
            {Expr::make_binary(BinaryOp::Add, Expr::make_i32(1), Expr::make_i32(2))},
            std::nullopt,
            false,
        });
        // tests[3]: wrong arg type + non-literal expected_ret
        mod.tests.push_back(TestDecl{
            "t3",
            "fn:add_nums",
            {Expr::make_bool(true), Expr::make_i32(2)},
            Expr::make_binary(BinaryOp::Add, Expr::make_i32(1), Expr::make_i32(2)),
            false,
        });
        // tests[4]: wrong expected_ret literal type
        mod.tests.push_back(TestDecl{
            "t4",
            "fn:add_nums",
            {Expr::make_i32(1), Expr::make_i32(2)},
            Expr::make_bool(true),
            false,
        });
        // tests[5]: void function with unexpected expected_ret
        mod.tests.push_back(TestDecl{
            "t5",
            "fn:do_nothing",
            {},
            Expr::make_i32(0),
            false,
        });

        const auto res = tc.check(mod);
        CHECK(!res.ok);
        CHECK(has_diag(res, "EmptyTestId", "$.tests[0].id"));
        CHECK(has_diag(res, "UnknownTestTarget", "$.tests[0].target_fn_id"));
        CHECK(has_diag(res, "UnknownTestTarget", "$.tests[1].target_fn_id"));
        CHECK(has_diag(res, "DuplicateTestId", "$.tests[2].id"));
        CHECK(has_diag(res, "ArgCountMismatch", "$.tests[2].args"));
        CHECK(has_diag(res, "NonLiteralTestArg", "$.tests[2].args[0]"));
        CHECK(has_diag(res, "TypeMismatch", "$.tests[2].expected_ret"));
        CHECK(has_diag(res, "TypeMismatch", "$.tests[3].args[0]"));
        CHECK(has_diag(res, "NonLiteralTestExpected", "$.tests[3].expected_ret"));
        CHECK(has_diag(res, "TypeMismatch", "$.tests[4].expected_ret"));
        CHECK(has_diag(res, "TypeMismatch", "$.tests[5].expected_ret"));

        // Verify ranked candidates on $.tests[0].target_fn_id contain fn:add_nums and exclude externs
        bool checked_candidates = false;
        bool checked_void_expected_msg = false;
        for (const auto& d : res.diagnostics) {
            if (d.code == "UnknownTestTarget" && d.json_path == "$.tests[0].target_fn_id") {
                checked_candidates = true;
                CHECK(!d.candidates.empty());
                if (!d.candidates.empty()) {
                    CHECK(d.candidates[0] == "fn:add_nums");
                }
                for (const auto& cand : d.candidates) {
                    CHECK(cand != "extern:add_ext");
                }
            }
            if (d.code == "TypeMismatch" && d.json_path == "$.tests[5].expected_ret") {
                checked_void_expected_msg = true;
                CHECK(d.expected == "no expected_ret for void function");
            }
        }
        CHECK(checked_candidates);
        CHECK(checked_void_expected_msg);
    }
}

void test_v3_tri_format_bijection_and_type_depth_limit() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 1. Rich v0.3 module exercising every v3 type, decl, role, expr, and stmt
    TelosModule v3;
    v3.ir_version = 3;
    v3.module_name = "v3_full_bijection";

    v3.structs.push_back(StructDecl{
        "Point",
        {
            FieldDecl{"x", TelosType{TypeKind::I32}},
            FieldDecl{"y", TelosType{TypeKind::I32}},
        },
    });
    v3.structs.push_back(StructDecl{
        "Buf",
        {
            FieldDecl{"data", TelosType::make_slice(TelosType{TypeKind::I32})},
            FieldDecl{"tag", TelosType::make_handle("File")},
        },
    });
    v3.enums.push_back(EnumDecl{
        "Status",
        {
            VariantDecl{"Ok", std::nullopt},
            VariantDecl{"Fail", TelosType{TypeKind::I32}},
        },
    });

    ExternFuncDecl ext_src;
    ext_src.id = "extern:read_untrusted";
    ext_src.c_name = "read_untrusted";
    ext_src.ret_type = TelosType::make_handle("File");
    ext_src.effects = EffectBits::Ffi | EffectBits::Io;
    ext_src.taint_role = TaintRole::Source;
    ext_src.typestate_op = TypestateOp::Open;
    v3.externs.push_back(std::move(ext_src));

    ExternFuncDecl ext_sink;
    ext_sink.id = "extern:close_file";
    ext_sink.c_name = "close_file";
    ext_sink.params = {ParamDecl{"f", TelosType::make_handle("File")}};
    ext_sink.ret_type = TelosType{TypeKind::Void};
    ext_sink.effects = EffectBits::Ffi | EffectBits::Io;
    ext_sink.taint_role = TaintRole::Sink;
    ext_sink.typestate_op = TypestateOp::Close;
    v3.externs.push_back(std::move(ext_sink));

    ExternFuncDecl ext_san;
    ext_san.id = "extern:sanitize";
    ext_san.c_name = "sanitize";
    ext_san.params = {ParamDecl{"p", TelosType::make_ref(TelosType::make_struct("Point"))},
                      ParamDecl{"q", TelosType::make_mut_ref(TelosType::make_struct("Point"))}};
    ext_san.ret_type = TelosType::make_own(TelosType::make_struct("Point"));
    ext_san.effects = EffectBits::Ffi | EffectBits::WriteMem;
    ext_san.taint_role = TaintRole::Sanitizer;
    ext_san.typestate_op = TypestateOp::Use;
    v3.externs.push_back(std::move(ext_san));

    FuncDecl fn;
    fn.id = "fn:demo_v3";
    fn.name = "demo_v3";
    fn.export_c = true;
    fn.params = {
        ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})},
        ParamDecl{"r", TelosType::make_mut_ref(TelosType{TypeKind::I32})},
    };
    fn.ret_type = TelosType::make_result(TelosType{TypeKind::I32}, TelosType{TypeKind::I32});
    fn.effects = EffectBits::Ffi | EffectBits::Io | EffectBits::WriteMem;
    fn.taint_role = TaintRole::Sanitizer;
    fn.typestate_op = TypestateOp::Use;

    fn.body.push_back(Stmt::Let{
        "p",
        TelosType::make_struct("Point"),
        Expr::make_struct_init("Point", {Expr::make_i32(1), Expr::make_i32(2)}),
    });
    fn.body.push_back(Stmt::make_field_set("p", "x", Expr::make_i32(10)));
    fn.body.push_back(Stmt::make_deref_assign(
        "r", Expr::make_binary(BinaryOp::Add, Expr::make_deref(Expr::make_var("r")), Expr::make_i32(1))));
    fn.body.push_back(Stmt::Let{
        "st",
        TelosType::make_enum("Status"),
        Expr::make_enum_init("Status", "Fail", Expr::make_i32(7)),
    });
    fn.body.push_back(Stmt::Let{
        "st_ok",
        TelosType::make_enum("Status"),
        Expr::make_enum_init("Status", "Ok", std::nullopt),
    });
    fn.body.push_back(Stmt::Let{
        "n",
        TelosType{TypeKind::I64},
        Expr::make_slice_len(Expr::make_var("s")),
    });
    fn.body.push_back(Stmt::Let{
        "v0",
        TelosType{TypeKind::I32},
        Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0)),
    });
    fn.body.push_back(Stmt::Let{
        "p2",
        TelosType::make_struct("Point"),
        Expr::make_struct_init("Point", {Expr::make_i32(3), Expr::make_i32(4)}),
    });
    fn.body.push_back(Stmt::ExprStmt{
        Expr::make_call("extern:sanitize", {Expr::make_borrow("p"), Expr::make_borrow_mut("p2")}),
    });
    fn.body.push_back(Stmt::make_match(
        Expr::make_var("st"),
        {
            MatchArm{
                "Ok",
                std::nullopt,
                {Stmt::Return{Expr::make_ok(
                    TelosType{TypeKind::I32},
                    TelosType{TypeKind::I32},
                    Expr::make_binary(
                        BinaryOp::Add,
                        Expr::make_field_get(Expr::make_var("p"), "x"),
                        Expr::make_var("v0")))}},
            },
            MatchArm{
                "Fail",
                "code",
                {Stmt::Return{Expr::make_err(
                    TelosType{TypeKind::I32},
                    TelosType{TypeKind::I32},
                    Expr::make_var("code"))}},
            },
        }));
    v3.functions.push_back(std::move(fn));

    CHECK(uses_v3_features(v3));
    CHECK(!uses_v3_features(make_hello_world_module()));

    // Type-check passes
    const auto tc = TelosTypeChecker{}.check(v3);
    CHECK(tc.ok);
    CHECK(tc.diagnostics.empty());

    // JSON round-trip
    const std::string j = encode_json(v3);
    const auto dj = decode_json(j);
    CHECK(dj.ok);
    CHECK(dj.diagnostics.empty());
    CHECK(dj.value == v3);
    CHECK(encode_json(dj.value) == j);

    // Direct Lite3 round-trip
    const auto l3 = encode_lite3(v3);
    CHECK(l3.ok);
    CHECK(l3.diagnostics.empty());
    const auto dl3 = decode_lite3(l3.value);
    CHECK(dl3.ok);
    CHECK(dl3.diagnostics.empty());
    CHECK(dl3.value == v3);

    // Canonical S-expr round-trip
    const std::string sx = encode_sexpr(v3);
    CHECK(sx.find("(struct \"Point\"") != std::string::npos);
    CHECK(sx.find("(enum \"Status\"") != std::string::npos);
    CHECK(sx.find("(taint source)") != std::string::npos);
    CHECK(sx.find("(typestate open)") != std::string::npos);
    CHECK(sx.find("(slice_len ") != std::string::npos);
    CHECK(sx.find("(slice_index ") != std::string::npos);
    CHECK(sx.find("(field_set ") != std::string::npos);
    CHECK(sx.find("(deref_set ") != std::string::npos);
    CHECK(sx.find("(match ") != std::string::npos);
    CHECK(sx.find("(ir_version") == std::string::npos);  // inferred as 3!
    const auto dsx = decode_sexpr(sx);
    CHECK(dsx.ok);
    CHECK(dsx.diagnostics.empty());
    CHECK(dsx.value == v3);
    CHECK(encode_sexpr(dsx.value) == sx);

    // 2. Type nesting depth > kMaxTypeDepth rejected across JSON, Lite3, and S-expr
    {
        TelosType deep_t{TypeKind::I32};
        for (uint32_t i = 0; i <= kMaxTypeDepth + 1; ++i) {
            deep_t = TelosType::make_own(std::move(deep_t));
        }
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "deep_type";
        FuncDecl f;
        f.id = "fn:dt";
        f.name = "dt";
        f.params = {ParamDecl{"x", deep_t}};
        f.ret_type = TelosType{TypeKind::Void};
        f.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(f));

        // JSON decode rejects depth > kMaxTypeDepth
        const auto dj_deep = decode_json(encode_json(mod));
        CHECK(!dj_deep.ok);
        CHECK(!dj_deep.diagnostics.empty());
        CHECK(dj_deep.diagnostics[0].stage == SynthStage::Decode);
        CHECK(dj_deep.diagnostics[0].code == "DepthLimitExceeded");

        // S-expr decode rejects depth > kMaxTypeDepth
        const auto dsx_deep = decode_sexpr(encode_sexpr(mod));
        CHECK(!dsx_deep.ok);
        CHECK(!dsx_deep.diagnostics.empty());
        CHECK(dsx_deep.diagnostics[0].stage == SynthStage::Decode);
        CHECK(dsx_deep.diagnostics[0].code == "DepthLimitExceeded");

        // Lite3 encode rejects depth > kMaxTypeDepth
        const auto el3_deep = encode_lite3(mod);
        CHECK(!el3_deep.ok);
        CHECK(!el3_deep.diagnostics.empty());
        CHECK(el3_deep.diagnostics[0].code == "DepthLimitExceeded");

        // Hand-crafted Lite3 buffer with type depth > kMaxTypeDepth rejected by decode_lite3
        lite3cpp::Buffer raw(4096);
        raw.init_object();
        raw.set_i64(0, lite3cpp::HashedKey("ir_version"), 3);
        raw.set_str(0, lite3cpp::HashedKey("module_name"), "deep_l3_type");
        raw.set_arr(0, lite3cpp::HashedKey("externs"));
        const size_t fns = raw.set_arr(0, lite3cpp::HashedKey("functions"));
        const size_t f0 = raw.arr_append_obj(fns);
        raw.set_str(f0, lite3cpp::HashedKey("id"), "fn:dt");
        raw.set_str(f0, lite3cpp::HashedKey("name"), "dt");
        raw.set_arr(f0, lite3cpp::HashedKey("params"));
        size_t t_ofs = raw.set_obj(f0, lite3cpp::HashedKey("ret_type"));
        for (uint32_t i = 0; i <= kMaxTypeDepth + 1; ++i) {
            raw.set_str(t_ofs, lite3cpp::HashedKey("kind"), "own");
            t_ofs = raw.set_obj(t_ofs, lite3cpp::HashedKey("elem"));
        }
        raw.set_str(t_ofs, lite3cpp::HashedKey("kind"), "handle");
        raw.set_str(t_ofs, lite3cpp::HashedKey("name"), "Leaf");
        raw.set_arr(f0, lite3cpp::HashedKey("body"));

        const auto dl3_deep = decode_lite3(raw);
        CHECK(!dl3_deep.ok);
        CHECK(!dl3_deep.diagnostics.empty());
        CHECK(dl3_deep.diagnostics[0].stage == SynthStage::Decode);
        CHECK(dl3_deep.diagnostics[0].code == "DepthLimitExceeded");
    }

    // 3. v3 grammar spec documents new constructs
    {
        const std::string g = sexpr_grammar_spec();
        CHECK(g.find("(struct") != std::string::npos);
        CHECK(g.find("(enum") != std::string::npos);
        CHECK(g.find("(match") != std::string::npos);
        CHECK(g.find("kMaxTypeDepth") != std::string::npos);
    }

    // 4. Strict ir_version tri-format bijection:
    //    (a) ir_version == 1 with v3 features preserves ir_version == 1 across JSON, Lite3, S-expr
    //    (b) ir_version == 3 without v3 features preserves ir_version == 3 across JSON, Lite3, S-expr
    {
        TelosModule v1_with_v3 = v3;
        v1_with_v3.ir_version = 1;
        CHECK(uses_v3_features(v1_with_v3));

        const std::string j1 = encode_json(v1_with_v3);
        const auto dj1 = decode_json(j1);
        CHECK(dj1.ok);
        CHECK(dj1.value == v1_with_v3);

        const auto l3_1 = encode_lite3(v1_with_v3);
        CHECK(l3_1.ok);
        const auto dl3_1 = decode_lite3(l3_1.value);
        CHECK(dl3_1.ok);
        CHECK(dl3_1.value == v1_with_v3);

        const std::string sx1 = encode_sexpr(v1_with_v3);
        CHECK(sx1.find("(ir_version 1)") != std::string::npos);
        const auto dsx1 = decode_sexpr(sx1);
        CHECK(dsx1.ok);
        CHECK(dsx1.value == v1_with_v3);
        CHECK(encode_sexpr(dsx1.value) == sx1);

        TelosModule v3_plain = make_hello_world_module();
        v3_plain.ir_version = 3;
        CHECK(!uses_v3_features(v3_plain));

        const auto dj3 = decode_json(encode_json(v3_plain));
        CHECK(dj3.ok);
        CHECK(dj3.value == v3_plain);

        const auto l3_3 = encode_lite3(v3_plain);
        CHECK(l3_3.ok);
        const auto dl3_3 = decode_lite3(l3_3.value);
        CHECK(dl3_3.ok);
        CHECK(dl3_3.value == v3_plain);

        const std::string sx3 = encode_sexpr(v3_plain);
        CHECK(sx3.find("(ir_version 3)") != std::string::npos);
        const auto dsx3 = decode_sexpr(sx3);
        CHECK(dsx3.ok);
        CHECK(dsx3.value == v3_plain);
        CHECK(encode_sexpr(dsx3.value) == sx3);
    }

    // 5. OkExpr / ErrExpr inner type_depth == 1 boundary:
    //    15 own wrappers inside Result<ok_type, i32> -> max depth 16 (accepted);
    //    16 own wrappers inside Result<ok_type, i32> -> depth 17 > kMaxTypeDepth (rejected).
    {
        auto make_ok_depth_mod = [](uint32_t own_layers) {
            TelosType inner{TypeKind::I32};
            for (uint32_t i = 0; i < own_layers; ++i) {
                inner = TelosType::make_own(std::move(inner));
            }
            TelosModule mod;
            mod.ir_version = 3;
            mod.module_name = "ok_depth_test";
            FuncDecl f;
            f.id = "fn:ok_d";
            f.name = "ok_d";
            f.params = {ParamDecl{"v", inner}};
            f.ret_type = TelosType::make_result(inner, TelosType{TypeKind::I32});
            f.body.push_back(Stmt::Return{
                Expr::make_ok(inner, TelosType{TypeKind::I32}, Expr::make_var("v")),
            });
            mod.functions.push_back(std::move(f));
            return mod;
        };

        // 15 wrappers -> Result(own^15(i32), i32) hits depth 16 == kMaxTypeDepth -> PASSES
        const TelosModule ok_max = make_ok_depth_mod(kMaxTypeDepth - 1);
        CHECK(decode_json(encode_json(ok_max)).ok);
        CHECK(decode_sexpr(encode_sexpr(ok_max)).ok);
        const auto el3_ok = encode_lite3(ok_max);
        CHECK(el3_ok.ok);
        if (el3_ok.ok) {
            CHECK(decode_lite3(el3_ok.value).ok);
        }
        CHECK(TelosTypeChecker{}.check(ok_max).ok);

        // 16 wrappers -> Result(own^16(i32), i32) hits depth 17 > kMaxTypeDepth -> REJECTED
        // Use a simple i32 param & ret_type so only OkExpr::ok_type exceeds kMaxTypeDepth!
        TelosType inner16{TypeKind::I32};
        for (uint32_t i = 0; i < kMaxTypeDepth; ++i) {
            inner16 = TelosType::make_own(std::move(inner16));
        }
        TelosModule ok_over;
        ok_over.ir_version = 3;
        ok_over.module_name = "ok_depth_over";
        FuncDecl fo;
        fo.id = "fn:ok_over";
        fo.name = "ok_over";
        fo.ret_type = TelosType{TypeKind::Void};
        fo.body.push_back(Stmt::ExprStmt{
            Expr::make_ok(inner16, TelosType{TypeKind::I32}, Expr::make_i32(0)),
        });
        fo.body.push_back(Stmt::Return{std::nullopt});
        ok_over.functions.push_back(std::move(fo));

        const auto dj_over = decode_json(encode_json(ok_over));
        CHECK(!dj_over.ok);
        CHECK(!dj_over.diagnostics.empty());
        CHECK(dj_over.diagnostics[0].code == "DepthLimitExceeded");

        const auto dsx_over = decode_sexpr(encode_sexpr(ok_over));
        CHECK(!dsx_over.ok);
        CHECK(!dsx_over.diagnostics.empty());
        CHECK(dsx_over.diagnostics[0].code == "DepthLimitExceeded");

        const auto el3_over = encode_lite3(ok_over);
        CHECK(!el3_over.ok);
        CHECK(!el3_over.diagnostics.empty());
        CHECK(el3_over.diagnostics[0].code == "DepthLimitExceeded");

        const auto tc_over = TelosTypeChecker{}.check(ok_over);
        CHECK(!tc_over.ok);
        bool saw_depth_tc = false;
        for (const auto& d : tc_over.diagnostics) {
            if (d.code == "DepthLimitExceeded") {
                saw_depth_tc = true;
            }
        }
        CHECK(saw_depth_tc);
    }

    // 6. Non-canonical S-expr `(taint none)` and `(typestate none)` rejected
    {
        const std::string bad_taint =
            "(module \"bad_taint\" "
            "(fn \"fn:f\" (name \"f\") (params) (ret void) (taint none) (body (ret))))";
        const auto r1 = decode_sexpr(bad_taint);
        CHECK(!r1.ok);
        CHECK(!r1.diagnostics.empty());
        CHECK(r1.diagnostics[0].code == "UnknownTaintRole");

        const std::string bad_ts =
            "(module \"bad_ts\" "
            "(extern \"extern:e\" (c_name \"e\") (params) (ret void) (effects ffi) (typestate none)))";
        const auto r2 = decode_sexpr(bad_ts);
        CHECK(!r2.ok);
        CHECK(!r2.diagnostics.empty());
        CHECK(r2.diagnostics[0].code == "UnknownTypestateOp");
    }
}

void test_typecheck_deep_struct_chain_and_cycle() {
    using namespace telos;

    constexpr size_t kChainLen = 200;
    TelosModule mod;
    mod.ir_version = 3;
    mod.module_name = "deep_struct_chain";

    for (size_t i = 0; i < kChainLen; ++i) {
        StructDecl s;
        s.name = "S" + std::to_string(i);
        if (i + 1 < kChainLen) {
            s.fields.push_back(
                FieldDecl{"next", TelosType::make_struct("S" + std::to_string(i + 1))});
        } else {
            s.fields.push_back(FieldDecl{"val", TelosType{TypeKind::I32}});
        }
        mod.structs.push_back(std::move(s));
    }

    FuncDecl fn;
    fn.id = "fn:main";
    fn.name = "main";
    fn.export_c = true;
    fn.ret_type = TelosType{TypeKind::I32};
    fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
    mod.functions.push_back(std::move(fn));

    // Acyclic 200-struct chain S0 -> S1 -> ... -> S199 must pass cleanly without stack overflow
    const auto res_ok = TelosTypeChecker{}.check(mod);
    CHECK(res_ok.ok);
    CHECK(res_ok.diagnostics.empty());

    // Closing the cycle S199 -> S0 must be caught as RecursiveType
    mod.structs.back().fields.push_back(FieldDecl{"back", TelosType::make_struct("S0")});
    const auto res_cycle = TelosTypeChecker{}.check(mod);
    CHECK(!res_cycle.ok);
    bool saw_recursive_type = false;
    for (const auto& d : res_cycle.diagnostics) {
        if (d.code == "RecursiveType") {
            saw_recursive_type = true;
            CHECK(d.json_path == "$.structs[199]");
            CHECK(d.actual == "S199 -> S0");
        }
    }
    CHECK(saw_recursive_type);

    // Diamond DAG (Root -> {Left, Right} -> Leaf) exercises color == 2 re-visit and passes cleanly
    {
        TelosModule dag;
        dag.ir_version = 3;
        dag.module_name = "diamond_dag";
        dag.structs.push_back(StructDecl{
            "Root",
            {FieldDecl{"l", TelosType::make_struct("Left")},
             FieldDecl{"r", TelosType::make_struct("Right")}},
        });
        dag.structs.push_back(StructDecl{"Left", {FieldDecl{"leaf", TelosType::make_struct("Leaf")}}});
        dag.structs.push_back(StructDecl{"Right", {FieldDecl{"leaf", TelosType::make_struct("Leaf")}}});
        dag.structs.push_back(StructDecl{"Leaf", {FieldDecl{"v", TelosType{TypeKind::I32}}}});

        FuncDecl f;
        f.id = "fn:main";
        f.name = "main";
        f.export_c = true;
        f.ret_type = TelosType{TypeKind::I32};
        f.body.push_back(Stmt::Return{Expr::make_i32(0)});
        dag.functions.push_back(std::move(f));

        const auto res_dag = TelosTypeChecker{}.check(dag);
        CHECK(res_dag.ok);
        CHECK(res_dag.diagnostics.empty());
    }

    // Mutual Struct -> Enum -> Struct cycle must be caught as RecursiveType
    {
        TelosModule mutual;
        mutual.ir_version = 3;
        mutual.module_name = "mutual_struct_enum_cycle";
        mutual.structs.push_back(StructDecl{"Node", {FieldDecl{"next", TelosType::make_enum("Next")}}});
        mutual.enums.push_back(EnumDecl{
            "Next",
            {VariantDecl{"None", std::nullopt},
             VariantDecl{"Wrap", TelosType::make_struct("Node")}},
        });

        FuncDecl f;
        f.id = "fn:main";
        f.name = "main";
        f.export_c = true;
        f.ret_type = TelosType{TypeKind::I32};
        f.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mutual.functions.push_back(std::move(f));

        const auto res_mut = TelosTypeChecker{}.check(mutual);
        CHECK(!res_mut.ok);
        bool saw_mut_cycle = false;
        for (const auto& d : res_mut.diagnostics) {
            if (d.code == "RecursiveType") {
                saw_mut_cycle = true;
                CHECK(d.actual == "Next -> Node");
            }
        }
        CHECK(saw_mut_cycle);
    }
}

void test_v4_tri_format_bijection_and_patch_globals() {
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 4;
    mod.module_name = "v4_full_bijection";

    // Recursive struct through Box<Self> (valid pointer indirection!)
    mod.structs.push_back(StructDecl{
        "Node",
        {
            FieldDecl{"val", TelosType{TypeKind::I32}},
            FieldDecl{
                "next",
                TelosType::make_result(TelosType::make_box(TelosType::make_struct("Node")),
                                       TelosType{TypeKind::I32}),
            },
        },
    });

    // GlobalDecl: Mutex<I64> and Atomic<U64>
    mod.globals.push_back(GlobalDecl{
        "global:cnt",
        "g_cnt",
        TelosType::make_mutex(TelosType{TypeKind::I64}),
        Expr::make_i64(0),
    });
    mod.globals.push_back(GlobalDecl{
        "global:flags",
        "g_flags",
        TelosType::make_atomic(TelosType{TypeKind::U64}),
        Expr::make_u64(std::numeric_limits<uint64_t>::max()),
    });

    // Helper taking mut_slice<i32>
    FuncDecl fill_fn;
    fill_fn.id = "fn:fill";
    fill_fn.name = "fill";
    fill_fn.params = {ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})}};
    fill_fn.ret_type = TelosType{TypeKind::I64};
    fill_fn.effects = EffectBits::WriteMem;
    fill_fn.body.push_back(Stmt::make_slice_set("s", Expr::make_i64(0), Expr::make_i32(7)));
    fill_fn.body.push_back(Stmt::Return{Expr::make_slice_len(Expr::make_var("s"))});
    mod.functions.push_back(std::move(fill_fn));

    // Worker spawned on a thread
    FuncDecl worker;
    worker.id = "fn:worker";
    worker.name = "worker";
    worker.params = {
        ParamDecl{"m", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))},
        ParamDecl{"a", TelosType::make_ref(TelosType::make_atomic(TelosType{TypeKind::U64}))},
        ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})},
    };
    worker.ret_type = TelosType{TypeKind::I64};
    worker.effects = EffectBits::Lock;
    worker.body.push_back(Stmt::make_with_lock(
        Expr::make_var("m"),
        "g",
        {
            Stmt::make_deref_assign(
                "g",
                Expr::make_binary(BinaryOp::Add,
                                  Expr::make_deref(Expr::make_var("g")),
                                  Expr::make_slice_len(Expr::make_var("s")))),
        }));
    worker.body.push_back(Stmt::make_atomic_store(
        Expr::make_var("a"), Expr::make_u64(1ULL), MemoryOrder::Release));
    worker.body.push_back(Stmt::Let{
        "prev",
        TelosType{TypeKind::U64},
        Expr::make_atomic_fetch_add(Expr::make_var("a"), Expr::make_u64(2ULL), MemoryOrder::AcqRel),
    });
    worker.body.push_back(Stmt::Let{
        "swapped",
        TelosType{TypeKind::Bool},
        Expr::make_atomic_cas(Expr::make_var("a"),
                              Expr::make_u64(3ULL),
                              Expr::make_u64(4ULL),
                              MemoryOrder::SeqCst,
                              MemoryOrder::Acquire),
    });
    worker.body.push_back(Stmt::Let{
        "loaded",
        TelosType{TypeKind::U64},
        Expr::make_atomic_load(Expr::make_var("a"), MemoryOrder::Relaxed),
    });
    worker.body.push_back(Stmt::Return{Expr::make_cast(
        TelosType{TypeKind::I64},
        Expr::make_binary(BinaryOp::Add, Expr::make_var("prev"), Expr::make_var("loaded")))});
    mod.functions.push_back(std::move(worker));

    // Main exercising all v4 numeric literals (including -0.0, NaN, +/-Inf), bitwise ops, box/buf, concurrency
    FuncDecl main_fn;
    main_fn.id = "fn:main";
    main_fn.name = "main";
    main_fn.export_c = true;
    main_fn.ret_type = TelosType{TypeKind::I32};
    main_fn.effects = EffectBits::Alloc | EffectBits::Lock | EffectBits::Thread | EffectBits::WriteMem;

    main_fn.body.push_back(Stmt::Let{"u32_v", TelosType{TypeKind::U32}, Expr::make_u32(std::numeric_limits<uint32_t>::max())});
    main_fn.body.push_back(Stmt::Let{"u32_not", TelosType{TypeKind::U32}, Expr::make_unary(UnaryOp::BitNot, Expr::make_var("u32_v"))});
    main_fn.body.push_back(Stmt::Let{
        "u32_ops",
        TelosType{TypeKind::U32},
        Expr::make_binary(
            BinaryOp::Shr,
            Expr::make_binary(
                BinaryOp::Shl,
                Expr::make_binary(
                    BinaryOp::BitXor,
                    Expr::make_binary(
                        BinaryOp::BitOr,
                        Expr::make_binary(BinaryOp::BitAnd, Expr::make_var("u32_not"), Expr::make_u32(255U)),
                        Expr::make_u32(15U)),
                    Expr::make_u32(3U)),
                Expr::make_u32(1U)),
            Expr::make_binary(BinaryOp::Rem, Expr::make_u32(5U), Expr::make_u32(3U))),
    });
    main_fn.body.push_back(Stmt::Let{"f32_neg0", TelosType{TypeKind::F32}, Expr::make_f32(-0.0f)});
    main_fn.body.push_back(Stmt::Let{"f32_frac", TelosType{TypeKind::F32}, Expr::make_f32(0.1f)});
    main_fn.body.push_back(Stmt::Let{"f32_nan", TelosType{TypeKind::F32}, Expr::make_f32(std::numeric_limits<float>::quiet_NaN())});
    main_fn.body.push_back(Stmt::Let{"f32_inf", TelosType{TypeKind::F32}, Expr::make_f32(std::numeric_limits<float>::infinity())});
    main_fn.body.push_back(Stmt::Let{"f64_neg0", TelosType{TypeKind::F64}, Expr::make_f64(-0.0)});
    main_fn.body.push_back(Stmt::Let{"f64_pi", TelosType{TypeKind::F64}, Expr::make_f64(3.141592653589793)});
    main_fn.body.push_back(Stmt::Let{"f64_ninf", TelosType{TypeKind::F64}, Expr::make_f64(-std::numeric_limits<double>::infinity())});
    main_fn.body.push_back(Stmt::Let{"f64_nan", TelosType{TypeKind::F64}, Expr::make_f64(std::numeric_limits<double>::quiet_NaN())});

    main_fn.body.push_back(Stmt::Let{
        "b_res",
        TelosType::make_result(TelosType::make_box(TelosType{TypeKind::I32}), TelosType{TypeKind::I32}),
        Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(99)),
    });
    main_fn.body.push_back(Stmt::Let{
        "buf_res",
        TelosType::make_result(TelosType::make_buf(TelosType{TypeKind::I32}), TelosType{TypeKind::I32}),
        Expr::make_buf_alloc(TelosType{TypeKind::I32}, Expr::make_i64(4)),
    });
    main_fn.body.push_back(Stmt::Let{
        "loc_m",
        TelosType::make_mutex(TelosType{TypeKind::I64}),
        Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0)),
    });
    main_fn.body.push_back(Stmt::Let{
        "loc_a",
        TelosType::make_atomic(TelosType{TypeKind::U64}),
        Expr::make_atomic_new(TelosType{TypeKind::U64}, Expr::make_u64(0ULL)),
    });
    main_fn.body.push_back(Stmt::make_match(
        Expr::make_var("buf_res"),
        {
            MatchArm{
                "Ok",
                "buf_val",
                {
                    Stmt::Let{"n", TelosType{TypeKind::I64}, Expr::make_buf_len(Expr::make_var("buf_val"))},
                    Stmt::ExprStmt{Expr::make_call("fn:fill", {Expr::make_buf_as_mut_slice("buf_val")})},
                    Stmt::Let{
                        "th",
                        TelosType::make_thread_handle(TelosType{TypeKind::I64}),
                        Expr::make_spawn(
                            "fn:worker",
                            {Expr::make_borrow("loc_m"),
                             Expr::make_borrow("loc_a"),
                             Expr::make_buf_as_slice("buf_val")}),
                    },
                    Stmt::Let{"joined", TelosType{TypeKind::I64}, Expr::make_join("th")},
                    Stmt::Return{Expr::make_cast(
                        TelosType{TypeKind::I32},
                        Expr::make_binary(BinaryOp::Add, Expr::make_var("n"), Expr::make_var("joined")))},
                },
            },
            MatchArm{
                "Err",
                "e",
                {Stmt::Return{Expr::make_var("e")}},
            },
        }));
    mod.functions.push_back(std::move(main_fn));

    CHECK(uses_v4_features(mod));
    CHECK(!uses_v4_features(make_hello_world_module()));

    // Type-check valid v4 module
    const auto tc = TelosTypeChecker{}.check(mod);
    CHECK(tc.ok);
    if (!tc.ok) {
        for (const auto& d : tc.diagnostics) {
            std::cerr << "  v4 tc diag: [" << d.code << "] " << d.json_path << ": " << d.message << "\n";
        }
    }

    // 1. JSON round-trip
    const std::string json_str = encode_json(mod);
    const auto from_json = decode_json(json_str);
    CHECK(from_json.ok);
    CHECK(from_json.value == mod);

    // 2. Direct Lite3 round-trip
    const auto l3_enc = encode_lite3(mod);
    CHECK(l3_enc.ok);
    const auto from_l3 = decode_lite3(l3_enc.value);
    CHECK(from_l3.ok);
    CHECK(from_l3.value == mod);

    // 3. Canonical S-expr round-trip
    const std::string sexpr_str = encode_sexpr(mod);
    CHECK(sexpr_str.find("(global \"global:cnt\" \"g_cnt\" (mutex i64) (i64 0))") != std::string::npos);
    CHECK(sexpr_str.find("(f32 -0.0)") != std::string::npos);
    CHECK(sexpr_str.find("(f64 -0.0)") != std::string::npos);
    CHECK(sexpr_str.find("(~ ") != std::string::npos);
    CHECK(sexpr_str.find("(% ") != std::string::npos);
    CHECK(sexpr_str.find("(& ") != std::string::npos);
    CHECK(sexpr_str.find("(| ") != std::string::npos);
    CHECK(sexpr_str.find("(^ ") != std::string::npos);
    CHECK(sexpr_str.find("(<< ") != std::string::npos);
    CHECK(sexpr_str.find("(>> ") != std::string::npos);
    CHECK(sexpr_str.find("(box_new ") != std::string::npos);
    CHECK(sexpr_str.find("(buf_alloc ") != std::string::npos);
    CHECK(sexpr_str.find("(buf_len ") != std::string::npos);
    CHECK(sexpr_str.find("(buf_as_slice ") != std::string::npos);
    CHECK(sexpr_str.find("(buf_as_mut_slice ") != std::string::npos);
    CHECK(sexpr_str.find("(slice_set ") != std::string::npos);
    CHECK(sexpr_str.find("(mutex_new ") != std::string::npos);
    CHECK(sexpr_str.find("(atomic_new ") != std::string::npos);
    CHECK(sexpr_str.find("(atomic_load ") != std::string::npos);
    CHECK(sexpr_str.find("(atomic_store ") != std::string::npos);
    CHECK(sexpr_str.find("(atomic_fetch_add ") != std::string::npos);
    CHECK(sexpr_str.find("(atomic_cas ") != std::string::npos);
    CHECK(sexpr_str.find("(with_lock ") != std::string::npos);
    CHECK(sexpr_str.find("(spawn ") != std::string::npos);
    CHECK(sexpr_str.find("(join ") != std::string::npos);
    CHECK(sexpr_str.find("(mut_slice ") != std::string::npos);
    CHECK(sexpr_str.find("(thread_handle ") != std::string::npos);

    const auto from_sexpr = decode_sexpr(sexpr_str);
    CHECK(from_sexpr.ok);
    CHECK(from_sexpr.value == mod);

    // Full tri-format ring: S-expr -> JSON -> Lite3 -> S-expr
    CHECK(encode_sexpr(from_l3.value) == sexpr_str);
    CHECK(encode_json(from_sexpr.value) == json_str);

    // TelosPatch globals JSON round-trip
    TelosPatch patch;
    patch.upsert_globals.push_back(GlobalDecl{
        "global:new_mtx",
        "g_new",
        TelosType::make_mutex(TelosType{TypeKind::I32}),
        Expr::make_i32(42),
    });
    patch.remove_global_ids = {"global:cnt"};
    const std::string pjson = encode_patch_json(patch);
    const auto pdec = decode_patch_json(pjson);
    CHECK(pdec.ok);
    CHECK(pdec.value == patch);

    // S-expr grammar spec mentions v4 constructs
    const std::string grammar = sexpr_grammar_spec();
    CHECK(grammar.find("global") != std::string::npos);
    CHECK(grammar.find("mut_slice") != std::string::npos);
    CHECK(grammar.find("with_lock") != std::string::npos);
    CHECK(grammar.find("spawn") != std::string::npos);
}

void test_typecheck_v4_rules() {
    using namespace telos;

    auto has_code = [](const TypeCheckResult& r, std::string_view code) {
        for (const auto& d : r.diagnostics) {
            if (d.code == code) return true;
        }
        return false;
    };

    // 1. Bare non-mutex/non-atomic GlobalDecl rejected
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "bad_global";
        mod.globals.push_back(GlobalDecl{"global:x", "g_x", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        CHECK(has_code(tc, "InvalidGlobalType"));
    }

    // 2. Non-constant GlobalDecl init rejected
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "bad_global_init";
        mod.globals.push_back(GlobalDecl{
            "global:m", "g_m", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_var("x")});
        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        CHECK(has_code(tc, "NonConstantGlobalInit"));
    }

    // 3. MutSlice in Let / Return / Struct rejected
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "bad_mut_slice";
        mod.structs.push_back(StructDecl{
            "Bad", {FieldDecl{"ms", TelosType::make_mut_slice(TelosType{TypeKind::I32})}}});
        FuncDecl fn;
        fn.id = "fn:bad";
        fn.name = "bad";
        fn.ret_type = TelosType::make_mut_slice(TelosType{TypeKind::I32});
        fn.body.push_back(Stmt::Let{"local_ms", TelosType::make_mut_slice(TelosType{TypeKind::I32}), std::nullopt});
        fn.body.push_back(Stmt::Return{Expr::make_var("local_ms")});
        mod.functions.push_back(std::move(fn));
        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        CHECK(has_code(tc, "BorrowInAggregate"));
        CHECK(has_code(tc, "EscapingBorrow"));
    }

    // 4. Spawn passing MutRef or MutSlice rejected with DataRaceHazard
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "spawn_race";

        FuncDecl w1;
        w1.id = "fn:w_mutref";
        w1.name = "w_mutref";
        w1.params = {ParamDecl{"p", TelosType::make_mut_ref(TelosType{TypeKind::I32})}};
        w1.ret_type = TelosType{TypeKind::Void};
        w1.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(w1));

        FuncDecl w2;
        w2.id = "fn:w_mutslice";
        w2.name = "w_mutslice";
        w2.params = {ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})}};
        w2.ret_type = TelosType{TypeKind::Void};
        w2.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(w2));

        FuncDecl spawner;
        spawner.id = "fn:spawner";
        spawner.name = "spawner";
        spawner.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::I32})}};
        spawner.ret_type = TelosType{TypeKind::Void};
        spawner.effects = EffectBits::Thread;
        spawner.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(1)});
        spawner.body.push_back(Stmt::Let{
            "t1",
            TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:w_mutref", {Expr::make_borrow_mut("x")}),
        });
        spawner.body.push_back(Stmt::Let{
            "t2",
            TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:w_mutslice", {Expr::make_buf_as_mut_slice("b")}),
        });
        spawner.body.push_back(Stmt::ExprStmt{Expr::make_join("t1")});
        spawner.body.push_back(Stmt::ExprStmt{Expr::make_join("t2")});
        spawner.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(spawner));

        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        size_t race_count = 0;
        for (const auto& d : tc.diagnostics) {
            if (d.code == "DataRaceHazard") ++race_count;
        }
        CHECK(race_count == 2);
    }

    // 5. Invalid AtomicCas / AtomicLoad / AtomicStore memory orderings rejected with InvalidMemoryOrder
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "bad_atomic_order";
        mod.globals.push_back(GlobalDecl{
            "global:a", "g_a", TelosType::make_atomic(TelosType{TypeKind::I64}), Expr::make_i64(0)});

        FuncDecl fn;
        fn.id = "fn:bad_ord";
        fn.name = "bad_ord";
        fn.ret_type = TelosType{TypeKind::I64};
        fn.effects = EffectBits::Lock;
        fn.body.push_back(Stmt::Let{
            "v1", TelosType{TypeKind::I64},
            Expr::make_atomic_load(Expr::make_var("g_a"), MemoryOrder::Release),
        });
        fn.body.push_back(Stmt::make_atomic_store(
            Expr::make_var("g_a"), Expr::make_i64(1), MemoryOrder::Acquire));
        fn.body.push_back(Stmt::Let{
            "c1", TelosType{TypeKind::Bool},
            Expr::make_atomic_cas(Expr::make_var("g_a"), Expr::make_i64(0), Expr::make_i64(1),
                                  MemoryOrder::SeqCst, MemoryOrder::Release),
        });
        fn.body.push_back(Stmt::Let{
            "c2", TelosType{TypeKind::Bool},
            Expr::make_atomic_cas(Expr::make_var("g_a"), Expr::make_i64(0), Expr::make_i64(1),
                                  MemoryOrder::Relaxed, MemoryOrder::Acquire),
        });
        fn.body.push_back(Stmt::Return{Expr::make_var("v1")});
        mod.functions.push_back(std::move(fn));

        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        size_t ord_count = 0;
        for (const auto& d : tc.diagnostics) {
            if (d.code == "InvalidMemoryOrder") ++ord_count;
        }
        CHECK(ord_count == 4);
    }

    // 6. ThreadHandle forbidden in Return, params, Struct
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "bad_thread_handle";
        mod.structs.push_back(StructDecl{
            "Holder", {FieldDecl{"th", TelosType::make_thread_handle(TelosType{TypeKind::I32})}}});
        FuncDecl fn;
        fn.id = "fn:bad_th";
        fn.name = "bad_th";
        fn.params = {ParamDecl{"p", TelosType::make_thread_handle(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType::make_thread_handle(TelosType{TypeKind::I32});
        fn.body.push_back(Stmt::Return{Expr::make_var("p")});
        mod.functions.push_back(std::move(fn));
        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        CHECK(has_code(tc, "InvalidThreadHandleUsage"));
    }

    // 7. Unary Neg on U32 and bitwise/rem on F64 rejected
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "bad_numeric_ops";
        FuncDecl fn;
        fn.id = "fn:bad_ops";
        fn.name = "bad_ops";
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::ExprStmt{Expr::make_unary(UnaryOp::Neg, Expr::make_u32(5))});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_binary(BinaryOp::Rem, Expr::make_f64(5.0), Expr::make_f64(2.0))});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_binary(BinaryOp::BitAnd, Expr::make_f32(1.0f), Expr::make_f32(2.0f))});
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));
        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        CHECK(tc.diagnostics.size() >= 3);
    }
}

void test_v4_review_regressions() {
    using namespace telos;
    auto has_code = [](const auto& diags, std::string_view code) {
        for (const auto& d : diags) {
            if (d.code == code) return true;
        }
        return false;
    };

    // 1. BufAsSlice second-class borrow: rejected in Let/Return/StructInit, allowed in Call/Spawn/SliceLen/SliceIndex
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "buf_as_slice_escape_tc";
        mod.structs.push_back(StructDecl{
            "SliceBox", {FieldDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}}});

        FuncDecl fn_let;
        fn_let.id = "fn:esc_let";
        fn_let.name = "esc_let";
        fn_let.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::I32})}};
        fn_let.ret_type = TelosType{TypeKind::Void};
        fn_let.body.push_back(Stmt::Let{
            "s", TelosType::make_slice(TelosType{TypeKind::I32}), Expr::make_buf_as_slice("b")});
        fn_let.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn_let));

        FuncDecl fn_ret;
        fn_ret.id = "fn:esc_ret";
        fn_ret.name = "esc_ret";
        fn_ret.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::I32})}};
        fn_ret.ret_type = TelosType::make_slice(TelosType{TypeKind::I32});
        fn_ret.body.push_back(Stmt::Return{Expr::make_buf_as_slice("b")});
        mod.functions.push_back(std::move(fn_ret));

        FuncDecl fn_struct;
        fn_struct.id = "fn:esc_struct";
        fn_struct.name = "esc_struct";
        fn_struct.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::I32})}};
        fn_struct.ret_type = TelosType::make_struct("SliceBox");
        fn_struct.body.push_back(Stmt::Return{
            Expr::make_struct_init("SliceBox", {Expr::make_buf_as_slice("b")})});
        mod.functions.push_back(std::move(fn_struct));

        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        size_t esc_count = 0;
        for (const auto& d : tc.diagnostics) {
            if (d.code == "EscapingBorrow") ++esc_count;
        }
        CHECK(esc_count >= 3);

        // Direct Call/Spawn/SliceLen/SliceIndex with BufAsSlice still passes
        TelosModule ok_mod;
        ok_mod.ir_version = 4;
        ok_mod.module_name = "buf_as_slice_direct_ok";
        FuncDecl reader;
        reader.id = "fn:reader";
        reader.name = "reader";
        reader.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
        reader.ret_type = TelosType{TypeKind::I64};
        reader.body.push_back(Stmt::Return{Expr::make_slice_len(Expr::make_var("s"))});
        ok_mod.functions.push_back(std::move(reader));

        FuncDecl caller;
        caller.id = "fn:caller";
        caller.name = "caller";
        caller.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::I32})}};
        caller.ret_type = TelosType{TypeKind::I64};
        caller.effects = EffectBits::Thread;
        caller.body.push_back(Stmt::Let{
            "n1", TelosType{TypeKind::I64}, Expr::make_slice_len(Expr::make_buf_as_slice("b"))});
        caller.body.push_back(Stmt::Let{
            "v0", TelosType{TypeKind::I32},
            Expr::make_slice_index(Expr::make_buf_as_slice("b"), Expr::make_i64(0))});
        caller.body.push_back(Stmt::Let{
            "n2", TelosType{TypeKind::I64},
            Expr::make_call("fn:reader", {Expr::make_buf_as_slice("b")})});
        caller.body.push_back(Stmt::Let{
            "th", TelosType::make_thread_handle(TelosType{TypeKind::I64}),
            Expr::make_spawn("fn:reader", {Expr::make_buf_as_slice("b")})});
        caller.body.push_back(Stmt::Let{
            "n3", TelosType{TypeKind::I64}, Expr::make_join("th")});
        caller.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("n1"),
                              Expr::make_binary(BinaryOp::Add, Expr::make_var("n2"), Expr::make_var("n3")))});
        ok_mod.functions.push_back(std::move(caller));

        const auto tc_ok = TelosTypeChecker{}.check(ok_mod);
        CHECK(tc_ok.ok);
        CHECK(tc_ok.diagnostics.empty());
    }

    // 2. Stmt::SliceSet on with_lock guard of mutex<buf<i32>> with EffectBits::Lock only -> passes!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "slice_set_with_lock_guard";
        FuncDecl fn;
        fn.id = "fn:write_locked_buf";
        fn.name = "write_locked_buf";
        fn.params = {ParamDecl{"m", TelosType::make_ref(TelosType::make_mutex(
                                        TelosType::make_buf(TelosType{TypeKind::I32})))}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Lock;  // Lock ONLY, no WriteMem!
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m"), "guard",
            {Stmt::make_slice_set("guard", Expr::make_i64(0), Expr::make_i32(42))}));
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(tc.ok);
        CHECK(tc.diagnostics.empty());
    }

    // 3. BoxNew & BufAlloc kMaxTypeDepth boundary (elem_type depth 14 accepted, depth 15 rejected)
    {
        auto make_nested_box = [](size_t depth) {
            TelosType t{TypeKind::I32};
            for (size_t i = 0; i < depth; ++i) {
                t = TelosType::make_box(std::move(t));
            }
            return t;
        };

        auto make_buf_alloc_mod = [&](size_t elem_depth) {
            TelosModule m;
            m.ir_version = 4;
            m.module_name = "depth_boundary";
            FuncDecl fn;
            fn.id = "fn:alloc_d";
            fn.name = "alloc_d";
            fn.ret_type = TelosType{TypeKind::Void};
            fn.effects = EffectBits::Alloc;
            fn.body.push_back(Stmt::ExprStmt{
                Expr::make_buf_alloc(make_nested_box(elem_depth), Expr::make_i64(1))});
            fn.body.push_back(Stmt::Return{std::nullopt});
            m.functions.push_back(std::move(fn));
            return m;
        };

        // Depth 14: Result<Buf<14x Box<i32>>, i32> -> leaf i32 at depth 2 + 14 = 16 <= kMaxTypeDepth
        const TelosModule mod14 = make_buf_alloc_mod(14);
        CHECK(TelosTypeChecker{}.check(mod14).ok);
        const std::string j14 = encode_json(mod14);
        CHECK(decode_json(j14).ok);
        const auto l14 = encode_lite3(mod14);
        CHECK(l14.ok);
        if (l14.ok) {
            CHECK(decode_lite3(l14.value).ok);
        }
        const std::string s14 = encode_sexpr(mod14);
        CHECK(decode_sexpr(s14).ok);

        // Depth 15: Result<Buf<15x Box<i32>>, i32> -> leaf i32 at depth 2 + 15 = 17 > kMaxTypeDepth
        const TelosModule mod15 = make_buf_alloc_mod(15);
        const auto tc15 = TelosTypeChecker{}.check(mod15);
        CHECK(!tc15.ok);
        CHECK(has_code(tc15.diagnostics, "DepthLimitExceeded"));
        const std::string j15 = encode_json(mod15);
        const auto rj15 = decode_json(j15);
        CHECK(!rj15.ok);
        CHECK(has_code(rj15.diagnostics, "DepthLimitExceeded"));
        const auto l15 = encode_lite3(mod15);
        CHECK(!l15.ok);
        CHECK(has_code(l15.diagnostics, "DepthLimitExceeded"));
        const std::string s15 = encode_sexpr(mod15);
        const auto rs15 = decode_sexpr(s15);
        CHECK(!rs15.ok);
        CHECK(has_code(rs15.diagnostics, "DepthLimitExceeded"));

        // Same boundary on BoxNew (depth 15 rejected in JSON/Lite3/S-expr/TypeChecker)
        TelosModule box15;
        box15.ir_version = 4;
        box15.module_name = "box_depth_15";
        {
            FuncDecl fn;
            fn.id = "fn:b15";
            fn.name = "b15";
            fn.ret_type = TelosType{TypeKind::Void};
            fn.effects = EffectBits::Alloc;
            fn.body.push_back(Stmt::ExprStmt{
                Expr::make_box_new(make_nested_box(15), Expr::make_i32(0))});
            fn.body.push_back(Stmt::Return{std::nullopt});
            box15.functions.push_back(std::move(fn));
        }
        CHECK(!TelosTypeChecker{}.check(box15).ok);
        CHECK(has_code(TelosTypeChecker{}.check(box15).diagnostics, "DepthLimitExceeded"));
        CHECK(!decode_json(encode_json(box15)).ok);
        CHECK(!encode_lite3(box15).ok);
        CHECK(!decode_sexpr(encode_sexpr(box15)).ok);
    }

    // 4. Codec edge cases: subnormals, nan:0x... payloads, negative u64, f32 overflow, raw non-finite Lite3 f64
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "float_bit_edge_cases";
        FuncDecl fn;
        fn.id = "fn:floats";
        fn.name = "floats";
        fn.ret_type = TelosType{TypeKind::Void};

        const float f32_sub = std::numeric_limits<float>::denorm_min();
        const double f64_sub = std::numeric_limits<double>::denorm_min();
        const float f32_nan_payload = std::bit_cast<float>(uint32_t{0x7fc12345u});
        const double f64_nan_payload = std::bit_cast<double>(uint64_t{0xfff8000012345678ull});

        fn.body.push_back(Stmt::ExprStmt{Expr::make_f32(f32_sub)});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_f64(f64_sub)});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_f32(f32_nan_payload)});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_f64(f64_nan_payload)});
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        const auto dj = decode_json(encode_json(mod));
        CHECK(dj.ok);
        if (dj.ok) CHECK(dj.value == mod);

        const auto el = encode_lite3(mod);
        CHECK(el.ok);
        if (el.ok) {
            const auto dl = decode_lite3(el.value);
            CHECK(dl.ok);
            if (dl.ok) CHECK(dl.value == mod);
        }

        const auto ds = decode_sexpr(encode_sexpr(mod));
        CHECK(ds.ok);
        if (ds.ok) CHECK(ds.value == mod);

        // Negative u64 rejected in JSON and S-expr
        const std::string bad_u64_json =
            R"({"ir_version":4,"module_name":"m","functions":[{"id":"fn:f","name":"f","ret_type":"void","body":[{"kind":"expr","expr":{"kind":"lit_u64","value":-1}}]}]})";
        CHECK(!decode_json(bad_u64_json).ok);
        const std::string bad_u64_sexpr =
            R"((module "m" (ir_version 4) (fn "fn:f" "f" () void (expr (u64 -1)))))";
        CHECK(!decode_sexpr(bad_u64_sexpr).ok);

        // f32 finite overflow (1e300) rejected in JSON, Lite3, and S-expr
        const std::string bad_f32_json =
            R"({"ir_version":4,"module_name":"m","functions":[{"id":"fn:f","name":"f","ret_type":"void","body":[{"kind":"expr","expr":{"kind":"lit_f32","value":1e300}}]}]})";
        CHECK(!decode_json(bad_f32_json).ok);
        const std::string bad_f32_sexpr =
            R"((module "m" (ir_version 4) (fn "fn:f" "f" () void (expr (f32 1e300)))))";
        CHECK(!decode_sexpr(bad_f32_sexpr).ok);

        // Raw Lite3 f32 overflow (1e300) & raw non-finite Float64 rejected with InvalidFloat
        auto make_raw_float_l3 = [](std::string_view kind, double v) {
            lite3cpp::Buffer raw_buf(4096);
            raw_buf.init_object();
            raw_buf.set_i64(0, "ir_version", 4);
            raw_buf.set_str(0, "module_name", "raw_float");
            const size_t fns_ofs = raw_buf.set_arr(0, "functions");
            const size_t fn_ofs = raw_buf.arr_append_obj(fns_ofs);
            raw_buf.set_str(fn_ofs, "id", "fn:f");
            raw_buf.set_str(fn_ofs, "name", "f");
            raw_buf.set_str(fn_ofs, "ret_type", "void");
            const size_t body_ofs = raw_buf.set_arr(fn_ofs, "body");
            const size_t st_ofs = raw_buf.arr_append_obj(body_ofs);
            raw_buf.set_str(st_ofs, "kind", "expr");
            const size_t ex_ofs = raw_buf.set_obj(st_ofs, "expr");
            raw_buf.set_str(ex_ofs, "kind", std::string(kind));
            raw_buf.set_f64(ex_ofs, "value", v);
            return std::vector<uint8_t>(raw_buf.data(), raw_buf.data() + raw_buf.size());
        };
        const auto raw_f32_ovf = decode_lite3(make_raw_float_l3("lit_f32", 1e300));
        CHECK(!raw_f32_ovf.ok);
        const auto raw_res = decode_lite3(make_raw_float_l3("lit_f64", std::numeric_limits<double>::quiet_NaN()));
        CHECK(!raw_res.ok);
        CHECK(has_code(raw_res.diagnostics, "InvalidFloat"));
        const auto raw_inf = decode_lite3(make_raw_float_l3("lit_f64", std::numeric_limits<double>::infinity()));
        CHECK(!raw_inf.ok);
        CHECK(has_code(raw_inf.diagnostics, "InvalidFloat"));
    }

    // 5. Typechecker edge cases: GlobalDecl ID collision, SpawnExternForbidden, AtomicFetchAdd on bool, illegal Cast target
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "v4_tc_edge_cases";
        mod.structs.push_back(StructDecl{"Pt", {FieldDecl{"x", TelosType{TypeKind::I32}}}});
        mod.globals.push_back(GlobalDecl{
            "global:dup", "g_a", TelosType::make_atomic(TelosType{TypeKind::Bool}), Expr::make_bool(false)});
        mod.globals.push_back(GlobalDecl{
            "global:dup", "g_b", TelosType::make_atomic(TelosType{TypeKind::I32}), Expr::make_i32(0)});
        ExternFuncDecl ext;
        ext.id = "extern:c_worker";
        ext.c_name = "c_worker";
        ext.ret_type = TelosType{TypeKind::I32};
        ext.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(ext));

        FuncDecl fn;
        fn.id = "fn:bad_edges";
        fn.name = "bad_edges";
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Thread | EffectBits::Lock | EffectBits::Ffi;
        fn.body.push_back(Stmt::Let{
            "th", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
            Expr::make_spawn("extern:c_worker", {})});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("th")});
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_atomic_fetch_add(Expr::make_var("g_a"), Expr::make_bool(true), MemoryOrder::SeqCst)});
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_cast(TelosType{TypeKind::StrZ}, Expr::make_i32(1))});
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_cast(TelosType::make_struct("Pt"), Expr::make_i32(1))});
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        CHECK(has_code(tc.diagnostics, "DuplicateSymbolId"));
        CHECK(has_code(tc.diagnostics, "SpawnExternForbidden"));
        CHECK(has_code(tc.diagnostics, "TypeMismatch"));
    }
}

void test_v5_tri_format_bijection_and_backward_compat() {
    using namespace telos;

    // 1. Visibility & QualifiedName helpers
    CHECK(visibility_to_string(Visibility::Private) == "private");
    CHECK(visibility_to_string(Visibility::Public) == "public");
    CHECK(string_to_visibility("private") == Visibility::Private);
    CHECK(string_to_visibility("public") == Visibility::Public);
    CHECK(!string_to_visibility("internal").has_value());

    {
        const auto q1 = split_qualified_name("m::fn:add_i32");
        CHECK(q1.has_value());
        if (q1.has_value()) {
            CHECK(q1->alias == "m");
            CHECK(q1->local == "fn:add_i32");
        }
        const auto q2 = split_qualified_name("math::Pair");
        CHECK(q2.has_value() && q2->alias == "math" && q2->local == "Pair");
        const auto q3 = split_qualified_name("m::g:mtx");
        CHECK(q3.has_value() && q3->alias == "m" && q3->local == "g:mtx");
        CHECK(!split_qualified_name("plain").has_value());
        CHECK(!split_qualified_name("::Foo").has_value());
        CHECK(!split_qualified_name("m::").has_value());
        CHECK(!split_qualified_name("a::b::c").has_value());
        CHECK(!split_qualified_name("a::b::fn:c").has_value());
        CHECK(!split_qualified_name("a:::b").has_value());
    }

    // 2. Qualified type string_to_type / type_to_string
    {
        const auto t_s = string_to_type("struct:m::Pair");
        CHECK(t_s.has_value() && t_s->kind == TypeKind::Struct && t_s->name == "m::Pair");
        if (t_s.has_value()) {
            CHECK(type_to_string(*t_s) == "struct:m::Pair");
        }
        const auto t_e = string_to_type("enum:m::Status");
        CHECK(t_e.has_value() && t_e->kind == TypeKind::Enum && t_e->name == "m::Status");
        if (t_e.has_value()) {
            CHECK(type_to_string(*t_e) == "enum:m::Status");
        }
        const auto t_sl = string_to_type("slice<m::Bar>");
        CHECK(t_sl.has_value() && t_sl->kind == TypeKind::Slice && t_sl->elem &&
              t_sl->elem->kind == TypeKind::Struct && t_sl->elem->name == "m::Bar");
        const auto t_ref = string_to_type("ref<m::Bar>");
        CHECK(t_ref.has_value() && t_ref->kind == TypeKind::Ref && t_ref->elem &&
              t_ref->elem->name == "m::Bar");
        const auto t_res = string_to_type("result<m::Bar, i32>");
        CHECK(t_res.has_value() && t_res->kind == TypeKind::Result && t_res->elem &&
              t_res->elem->name == "m::Bar" && t_res->err_type &&
              t_res->err_type->kind == TypeKind::I32);
        CHECK(!string_to_type("a::b::c").has_value());
        CHECK(!string_to_type("struct:a::b::c").has_value());
        CHECK(!string_to_type("slice<a::b::c>").has_value());
    }

    // 3. v1-v4 byte-identical backward compatibility (no vis / imports emitted)
    {
        const TelosModule hello = make_hello_world_module();
        CHECK(!uses_v5_features(hello));
        const std::string j = encode_json(hello);
        const std::string sx = encode_sexpr(hello);
        CHECK(j.find("visibility") == std::string::npos);
        CHECK(j.find("imports") == std::string::npos);
        CHECK(sx.find("(vis ") == std::string::npos);
        CHECK(sx.find("(import ") == std::string::npos);
    }

    // 4. Full v0.5 tri-format JSON <-> Lite3 <-> S-expr round-trip
    {
        TelosModule mod;
        mod.ir_version = 5;
        mod.module_name = "app_v5";
        mod.imports.push_back(ImportDecl{"core", "", {}});
        mod.imports.push_back(ImportDecl{"math", "m", {"fn:add_i32", "struct:Pair", "g:mtx"}});

        StructDecl s_pub;
        s_pub.name = "LocalPub";
        s_pub.fields = {FieldDecl{"p", TelosType::make_struct("m::Pair")}};
        s_pub.visibility = Visibility::Public;
        mod.structs.push_back(std::move(s_pub));

        StructDecl s_priv;
        s_priv.name = "LocalPriv";
        s_priv.fields = {FieldDecl{"x", TelosType{TypeKind::I32}}};
        s_priv.visibility = Visibility::Private;
        mod.structs.push_back(std::move(s_priv));

        EnumDecl e_pub;
        e_pub.name = "AppState";
        e_pub.variants = {VariantDecl{"Idle", std::nullopt}, VariantDecl{"Busy", TelosType{TypeKind::I32}}};
        e_pub.visibility = Visibility::Public;
        mod.enums.push_back(std::move(e_pub));

        GlobalDecl g_pub;
        g_pub.id = "g:app_lock";
        g_pub.name = "app_lock";
        g_pub.type = TelosType::make_mutex(TelosType{TypeKind::I64});
        g_pub.init = Expr::make_i64(0);
        g_pub.visibility = Visibility::Public;
        mod.globals.push_back(std::move(g_pub));

        FuncDecl fn_pub;
        fn_pub.id = "fn:compute";
        fn_pub.name = "compute";
        fn_pub.export_c = true;
        fn_pub.visibility = Visibility::Public;
        fn_pub.params = {ParamDecl{"p", TelosType::make_struct("m::Pair")}};
        fn_pub.ret_type = TelosType{TypeKind::I32};
        fn_pub.effects = EffectBits::Lock;
        fn_pub.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m::g:mtx"), "g",
            {Stmt::make_deref_assign("g", Expr::make_i64(1))}));
        fn_pub.body.push_back(Stmt::Return{
            Expr::make_call("m::fn:add_i32", {
                Expr::make_field_get(Expr::make_var("p"), "a"),
                Expr::make_field_get(Expr::make_var("p"), "b"),
            }),
        });
        mod.functions.push_back(std::move(fn_pub));

        FuncDecl fn_priv;
        fn_priv.id = "fn:helper";
        fn_priv.name = "helper";
        fn_priv.export_c = false;
        fn_priv.visibility = Visibility::Private;
        fn_priv.ret_type = TelosType{TypeKind::I32};
        fn_priv.body.push_back(Stmt::Return{Expr::make_i32(7)});
        mod.functions.push_back(std::move(fn_priv));

        CHECK(uses_v5_features(mod));

        const std::string json = encode_json(mod);
        const auto dec_json = decode_json(json);
        CHECK(dec_json.ok);
        CHECK(dec_json.value == mod);

        const auto enc_l3 = encode_lite3(mod);
        CHECK(enc_l3.ok);
        const auto dec_l3 = decode_lite3(enc_l3.value);
        CHECK(dec_l3.ok);
        CHECK(dec_l3.value == mod);

        const std::string sexpr = encode_sexpr(mod);
        CHECK(sexpr.find("(import \"core\")") != std::string::npos);
        CHECK(sexpr.find("(import \"math\" (as \"m\") (symbols \"fn:add_i32\" \"struct:Pair\" \"g:mtx\"))") != std::string::npos);
        CHECK(sexpr.find("(vis public)") != std::string::npos);
        const auto dec_sexpr = decode_sexpr(sexpr);
        CHECK(dec_sexpr.ok);
        CHECK(dec_sexpr.value == mod);
        CHECK(encode_sexpr(dec_sexpr.value) == sexpr);
    }

    // 5. export_c visibility default vs explicit Private in v5 S-expr and JSON
    {
        const std::string sx_default_pub = R"((module "v5_exp_default"
  (ir_version 5)
  (fn "fn:api" (name "api") (export_c true) (params) (ret i32) (effects)
    (body (ret (i32 1))))))";
        const auto d1 = decode_sexpr(sx_default_pub);
        CHECK(d1.ok);
        CHECK(d1.value.functions.size() == 1);
        if (d1.value.functions.size() == 1) {
            CHECK(d1.value.functions[0].visibility == Visibility::Public);
        }

        const std::string sx_explicit_priv = R"((module "v5_exp_priv"
  (ir_version 5)
  (fn "fn:api" (name "api") (export_c true) (vis private) (params) (ret i32) (effects)
    (body (ret (i32 1))))))";
        const auto d2 = decode_sexpr(sx_explicit_priv);
        CHECK(d2.ok);
        if (d2.value.functions.size() == 1) {
            CHECK(d2.value.functions[0].visibility == Visibility::Private);
        }
        const auto tc2 = TelosTypeChecker{}.check(d2.value);
        CHECK(!tc2.ok);
        CHECK(has_diag_code(tc2.diagnostics, "VisibilityViolation"));

        // JSON export_c=true with omitted visibility defaults to Public in v5
        const std::string j_default_pub = R"({
            "ir_version": 5, "module_name": "v5_j",
            "externs": [],
            "functions": [{
                "id": "fn:api", "name": "api", "export_c": true,
                "params": [], "ret_type": "i32", "effects": [],
                "requires": [], "ensures": [],
                "body": [{"kind": "return", "value": {"kind": "lit_i32", "value": 1}}]
            }]
        })";
        const auto dj1 = decode_json(j_default_pub);
        CHECK(dj1.ok);
        if (dj1.value.functions.size() == 1) {
            CHECK(dj1.value.functions[0].visibility == Visibility::Public);
        }
    }

    // 6. Reject nested a::b::c in codecs
    {
        const std::string bad_sx = R"((module "bad_qual"
  (ir_version 5)
  (fn "fn:f" (name "f") (export_c false) (params (x (struct "a::b::C"))) (ret i32) (effects)
    (body (ret (i32 0))))))";
        const auto d = decode_sexpr(bad_sx);
        CHECK(!d.ok);
        CHECK(has_diag_code(d.diagnostics, "InvalidQualifiedName"));
    }

    // 7. TelosPatch upsert_imports / remove_import_modules JSON round-trip
    {
        TelosPatch p;
        p.upsert_imports.push_back(ImportDecl{"math", "m", {"fn:add"}});
        p.remove_import_modules.push_back("legacy_mod");
        const std::string pj = encode_patch_json(p);
        const auto dp = decode_patch_json(pj);
        CHECK(dp.ok);
        CHECK(dp.value == p);
    }

    // 8. Regression: v5 module with only a private non-export_c function preserves ir_version=5
    //    across JSON -> Lite3 -> S-expr -> AST round-trips!
    {
        TelosModule priv_v5;
        priv_v5.ir_version = 5;
        priv_v5.module_name = "priv_only_v5";
        FuncDecl f;
        f.id = "fn:hidden";
        f.name = "hidden";
        f.export_c = false;
        f.visibility = Visibility::Private;
        f.ret_type = TelosType{TypeKind::I32};
        f.body.push_back(Stmt::Return{Expr::make_i32(7)});
        priv_v5.functions.push_back(std::move(f));

        const auto dj = decode_json(encode_json(priv_v5));
        CHECK(dj.ok);
        CHECK(dj.value == priv_v5);

        const auto l3 = encode_lite3(dj.value);
        CHECK(l3.ok);
        const auto dl3 = decode_lite3(l3.value);
        CHECK(dl3.ok);
        CHECK(dl3.value == priv_v5);

        const std::string sx = encode_sexpr(dl3.value);
        CHECK(sx.find("(ir_version 5)") != std::string::npos);
        const auto dsx = decode_sexpr(sx);
        CHECK(dsx.ok);
        CHECK(dsx.value.ir_version == 5U);
        CHECK(dsx.value == priv_v5);
    }
}

void test_v5_module_index_hashing_and_toposort() {
    using namespace telos;

    // 1. interface_sha256 invariants
    {
        TelosModule m;
        m.ir_version = 5;
        m.module_name = "math";

        StructDecl pair;
        pair.name = "Pair";
        pair.fields = {FieldDecl{"a", TelosType{TypeKind::I32}}, FieldDecl{"b", TelosType{TypeKind::I32}}};
        pair.visibility = Visibility::Public;
        m.structs.push_back(pair);

        FuncDecl pub_fn;
        pub_fn.id = "fn:add";
        pub_fn.name = "add";
        pub_fn.visibility = Visibility::Public;
        pub_fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}, ParamDecl{"y", TelosType{TypeKind::I32}}};
        pub_fn.ret_type = TelosType{TypeKind::I32};
        pub_fn.requires_exprs.push_back(Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)));
        pub_fn.body.push_back(Stmt::Return{Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_var("y"))});
        m.functions.push_back(pub_fn);

        FuncDecl priv_fn;
        priv_fn.id = "fn:secret";
        priv_fn.name = "secret";
        priv_fn.visibility = Visibility::Private;
        priv_fn.ret_type = TelosType{TypeKind::I32};
        priv_fn.body.push_back(Stmt::Return{Expr::make_i32(1)});
        m.functions.push_back(priv_fn);

        const std::string iface_0 = compute_interface_sha256(m);
        const std::string mod_0 = compute_module_sha256(m);
        CHECK(iface_0.size() == 64);
        CHECK(mod_0.size() == 64);

        // Editing Public function body MUST NOT change interface_sha256, MUST change module_sha256
        TelosModule m_body_edit = m;
        m_body_edit.functions[0].body.clear();
        m_body_edit.functions[0].body.push_back(Stmt::Return{Expr::make_i32(42)});
        CHECK(compute_interface_sha256(m_body_edit) == iface_0);
        CHECK(compute_module_sha256(m_body_edit) != mod_0);

        // Editing Private function MUST NOT change interface_sha256
        TelosModule m_priv_edit = m;
        m_priv_edit.functions[1].ret_type = TelosType{TypeKind::I64};
        CHECK(compute_interface_sha256(m_priv_edit) == iface_0);

        // Changing Public requires MUST change interface_sha256
        TelosModule m_req_edit = m;
        m_req_edit.functions[0].requires_exprs.clear();
        CHECK(compute_interface_sha256(m_req_edit) != iface_0);

        // Changing Public effects MUST change interface_sha256
        TelosModule m_eff_edit = m;
        m_eff_edit.functions[0].effects = EffectBits::Io;
        CHECK(compute_interface_sha256(m_eff_edit) != iface_0);

        // Changing Public -> Private MUST change interface_sha256
        TelosModule m_vis_edit = m;
        m_vis_edit.functions[0].visibility = Visibility::Private;
        CHECK(compute_interface_sha256(m_vis_edit) != iface_0);
    }

    // 2. resolve_topological_order: diamond DAG & cycles
    {
        TelosModule core; core.ir_version = 5; core.module_name = "core";
        TelosModule a; a.ir_version = 5; a.module_name = "a"; a.imports.push_back({"core", "", {}});
        TelosModule b; b.ir_version = 5; b.module_name = "b"; b.imports.push_back({"core", "", {}});
        TelosModule app; app.ir_version = 5; app.module_name = "app";
        app.imports.push_back({"a", "", {}});
        app.imports.push_back({"b", "", {}});

        const auto topo = resolve_topological_order({app, b, a, core});
        CHECK(topo.ok);
        CHECK(topo.ordered_module_names.size() == 4);
        if (topo.ordered_module_names.size() == 4) {
            CHECK(topo.ordered_module_names.front() == "core");
            CHECK(topo.ordered_module_names.back() == "app");
        }

        // Cycle a -> b -> a
        TelosModule cyc_a; cyc_a.ir_version = 5; cyc_a.module_name = "a";
        cyc_a.imports.push_back({"b", "", {}});
        TelosModule cyc_b; cyc_b.ir_version = 5; cyc_b.module_name = "b";
        cyc_b.imports.push_back({"a", "", {}});
        const auto bad_topo = resolve_topological_order({cyc_a, cyc_b});
        CHECK(!bad_topo.ok);
        CHECK(has_diag_code(bad_topo.diagnostics, "CircularModuleImport"));
        bool has_cycle_str = false;
        for (const auto& d : bad_topo.diagnostics) {
            if (d.code == "CircularModuleImport" &&
                (d.message.find("a -> b -> a") != std::string::npos ||
                 d.message.find("b -> a -> b") != std::string::npos)) {
                has_cycle_str = true;
            }
        }
        CHECK(has_cycle_str);

        // UnknownImportModule
        TelosModule orphan; orphan.ir_version = 5; orphan.module_name = "orphan";
        orphan.imports.push_back({"missing_mod", "", {}});
        const auto unk_topo = resolve_topological_order({orphan, core});
        CHECK(!unk_topo.ok);
        CHECK(has_diag_code(unk_topo.diagnostics, "UnknownImportModule"));
    }

    // 3. build_imported_symbol_table error diagnostics
    {
        TelosModule math;
        math.ir_version = 5;
        math.module_name = "math";
        FuncDecl pub_add;
        pub_add.id = "fn:add_i32"; pub_add.name = "add_i32"; pub_add.visibility = Visibility::Public;
        pub_add.ret_type = TelosType{TypeKind::I32};
        pub_add.body.push_back(Stmt::Return{Expr::make_i32(0)});
        math.functions.push_back(pub_add);

        FuncDecl priv_sub;
        priv_sub.id = "fn:sub_priv"; priv_sub.name = "sub_priv"; priv_sub.visibility = Visibility::Private;
        priv_sub.ret_type = TelosType{TypeKind::I32};
        priv_sub.body.push_back(Stmt::Return{Expr::make_i32(0)});
        math.functions.push_back(priv_sub);

        std::unordered_map<std::string, const TelosModule*> avail = {{"math", &math}};

        // Private symbol import -> VisibilityViolation
        TelosModule c1; c1.ir_version = 5; c1.module_name = "c1";
        c1.imports.push_back({"math", "m", {"fn:sub_priv"}});
        const auto r1 = build_imported_symbol_table(c1, avail);
        CHECK(!r1.ok);
        CHECK(has_diag_code(r1.diagnostics, "VisibilityViolation"));

        // Unknown symbol -> UnknownImportedSymbol with edit-distance suggestion
        TelosModule c2; c2.ir_version = 5; c2.module_name = "c2";
        c2.imports.push_back({"math", "m", {"fn:add_i3"}});
        const auto r2 = build_imported_symbol_table(c2, avail);
        CHECK(!r2.ok);
        CHECK(has_diag_code(r2.diagnostics, "UnknownImportedSymbol"));
        bool has_cand = false;
        for (const auto& d : r2.diagnostics) {
            if (d.code == "UnknownImportedSymbol") {
                for (const auto& c : d.candidates) {
                    if (c == "fn:add_i32") has_cand = true;
                }
            }
        }
        CHECK(has_cand);

        // DuplicateImportAlias
        TelosModule c3; c3.ir_version = 5; c3.module_name = "c3";
        c3.imports.push_back({"math", "m", {}});
        c3.imports.push_back({"math", "m", {}});
        const auto r3 = build_imported_symbol_table(c3, avail);
        CHECK(!r3.ok);
        CHECK(has_diag_code(r3.diagnostics, "DuplicateImportAlias"));

        // UnknownImportModule
        TelosModule c4; c4.ir_version = 5; c4.module_name = "c4";
        c4.imports.push_back({"nope", "n", {}});
        const auto r4 = build_imported_symbol_table(c4, avail);
        CHECK(!r4.ok);
        CHECK(has_diag_code(r4.diagnostics, "UnknownImportModule"));

        // Selective import of GlobalDecl whose id starts with "global:"
        GlobalDecl pub_glob;
        pub_glob.id = "global:counter";
        pub_glob.name = "g_cnt";
        pub_glob.type = TelosType::make_atomic(TelosType{TypeKind::I64});
        pub_glob.init = Expr::make_i64(0);
        pub_glob.visibility = Visibility::Public;
        math.globals.push_back(pub_glob);

        TelosModule c5; c5.ir_version = 5; c5.module_name = "c5";
        c5.imports.push_back({"math", "m", {"global:counter"}});
        const auto r5 = build_imported_symbol_table(c5, avail);
        CHECK(r5.ok);
        CHECK(r5.table.find_global("m::g_cnt") != nullptr);
        CHECK(r5.table.find_global("m::global:counter") != nullptr);
    }
}

void test_v5_cross_module_typecheck() {
    using namespace telos;

    // Build shared library module `lib`
    TelosModule lib;
    lib.ir_version = 5;
    lib.module_name = "lib";

    StructDecl pair;
    pair.name = "Pair";
    pair.fields = {FieldDecl{"a", TelosType{TypeKind::I32}}, FieldDecl{"b", TelosType{TypeKind::I32}}};
    pair.visibility = Visibility::Public;
    lib.structs.push_back(pair);

    EnumDecl color;
    color.name = "Color";
    color.variants = {VariantDecl{"Red", std::nullopt}, VariantDecl{"Rgb", TelosType{TypeKind::I32}}};
    color.visibility = Visibility::Public;
    lib.enums.push_back(color);

    GlobalDecl mtx;
    mtx.id = "g:mtx";
    mtx.name = "g_mtx";
    mtx.type = TelosType::make_mutex(TelosType{TypeKind::I64});
    mtx.init = Expr::make_i64(0);
    mtx.visibility = Visibility::Public;
    lib.globals.push_back(mtx);

    FuncDecl make_pair;
    make_pair.id = "fn:make_pair";
    make_pair.name = "make_pair";
    make_pair.visibility = Visibility::Public;
    make_pair.params = {ParamDecl{"x", TelosType{TypeKind::I32}}, ParamDecl{"y", TelosType{TypeKind::I32}}};
    make_pair.ret_type = TelosType::make_struct("Pair");
    make_pair.body.push_back(Stmt::Return{Expr::make_struct_init("Pair", {Expr::make_var("x"), Expr::make_var("y")})});
    lib.functions.push_back(make_pair);

    FuncDecl io_fn;
    io_fn.id = "fn:log_val";
    io_fn.name = "log_val";
    io_fn.visibility = Visibility::Public;
    io_fn.params = {ParamDecl{"v", TelosType{TypeKind::I32}}};
    io_fn.ret_type = TelosType{TypeKind::Void};
    io_fn.effects = EffectBits::Io;
    io_fn.body.push_back(Stmt::Return{std::nullopt});
    lib.functions.push_back(io_fn);

    FuncDecl worker;
    worker.id = "fn:worker";
    worker.name = "worker";
    worker.visibility = Visibility::Public;
    worker.params = {ParamDecl{"p", TelosType::make_mut_ref(TelosType{TypeKind::I32})}};
    worker.ret_type = TelosType{TypeKind::I32};
    worker.effects = EffectBits::WriteMem;
    worker.body.push_back(Stmt::Return{Expr::make_deref(Expr::make_var("p"))});
    lib.functions.push_back(worker);

    CHECK(TelosTypeChecker{}.check(lib).ok);

    std::unordered_map<std::string, const TelosModule*> avail = {{"lib", &lib}};

    // 1. Valid cross-module calls, structs, enums, globals -> PASS
    {
        TelosModule app;
        app.ir_version = 5;
        app.module_name = "app";
        app.imports.push_back({"lib", "l", {}});

        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.visibility = Visibility::Public;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.effects = EffectBits::Lock | EffectBits::Io;
        main_fn.body.push_back(Stmt::Let{
            "p", TelosType::make_struct("l::Pair"),
            Expr::make_call("l::fn:make_pair", {Expr::make_i32(3), Expr::make_i32(4)})});
        main_fn.body.push_back(Stmt::Let{
            "c", TelosType::make_enum("l::Color"),
            Expr::make_enum_init("l::Color", "Rgb", Expr::make_i32(255))});
        main_fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("l::g_mtx"), "g",
            {Stmt::make_deref_assign("g", Expr::make_i64(9))}));
        main_fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("l::fn:log_val", {Expr::make_field_get(Expr::make_var("p"), "a")})});
        main_fn.body.push_back(Stmt::Return{Expr::make_field_get(Expr::make_var("p"), "b")});
        app.functions.push_back(std::move(main_fn));

        const auto imp = build_imported_symbol_table(app, avail);
        CHECK(imp.ok);
        const auto tc = TelosTypeChecker{}.check(app, &imp.table);
        CHECK(tc.ok);
    }

    // 2. Public function exposing Private local struct -> VisibilityViolation
    {
        TelosModule bad_vis;
        bad_vis.ir_version = 5;
        bad_vis.module_name = "bad_vis";
        StructDecl secret;
        secret.name = "Secret";
        secret.fields = {FieldDecl{"k", TelosType{TypeKind::I32}}};
        secret.visibility = Visibility::Private;
        bad_vis.structs.push_back(secret);

        FuncDecl leaky;
        leaky.id = "fn:leak";
        leaky.name = "leak";
        leaky.visibility = Visibility::Public;
        leaky.params = {ParamDecl{"s", TelosType::make_struct("Secret")}};
        leaky.ret_type = TelosType{TypeKind::I32};
        leaky.body.push_back(Stmt::Return{Expr::make_field_get(Expr::make_var("s"), "k")});
        bad_vis.functions.push_back(leaky);

        const auto tc = TelosTypeChecker{}.check(bad_vis);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "VisibilityViolation"));
    }

    // 3. Cross-module EffectViolation & Spawn DataRaceHazard & UnknownImportedSymbol
    {
        TelosModule app;
        app.ir_version = 5;
        app.module_name = "bad_app";
        app.imports.push_back({"lib", "l", {}});

        FuncDecl pure_caller;
        pure_caller.id = "fn:pure_caller";
        pure_caller.name = "pure_caller";
        pure_caller.ret_type = TelosType{TypeKind::Void};
        pure_caller.effects = EffectBits::Pure;
        pure_caller.body.push_back(Stmt::ExprStmt{
            Expr::make_call("l::fn:log_val", {Expr::make_i32(1)})});
        pure_caller.body.push_back(Stmt::ExprStmt{
            Expr::make_call("l::fn:nonexistent", {})});
        pure_caller.body.push_back(Stmt::Return{std::nullopt});
        app.functions.push_back(pure_caller);

        FuncDecl race_caller;
        race_caller.id = "fn:race";
        race_caller.name = "race";
        race_caller.ret_type = TelosType{TypeKind::I32};
        race_caller.effects = EffectBits::Thread | EffectBits::WriteMem;
        race_caller.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        race_caller.body.push_back(Stmt::Let{
            "th", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
            Expr::make_spawn("l::fn:worker", {Expr::make_borrow_mut("x")})});
        race_caller.body.push_back(Stmt::Return{Expr::make_join("th")});
        app.functions.push_back(race_caller);

        const auto imp = build_imported_symbol_table(app, avail);
        CHECK(imp.ok);
        const auto tc = TelosTypeChecker{}.check(app, &imp.table);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "EffectViolation"));
        CHECK(has_diag_code(tc.diagnostics, "UnknownImportedSymbol"));
        CHECK(has_diag_code(tc.diagnostics, "DataRaceHazard"));
    }

    // 4. Public global exposing private local struct & TestDecl targeting imported function
    {
        TelosModule bad_g;
        bad_g.ir_version = 5;
        bad_g.module_name = "bad_g";
        StructDecl priv_s;
        priv_s.name = "Hidden";
        priv_s.fields = {FieldDecl{"v", TelosType{TypeKind::I32}}};
        priv_s.visibility = Visibility::Private;
        bad_g.structs.push_back(priv_s);

        GlobalDecl pub_g;
        pub_g.id = "g:leaky";
        pub_g.name = "leaky";
        pub_g.type = TelosType::make_mutex(TelosType::make_struct("Hidden"));
        pub_g.init = Expr::make_struct_init("Hidden", {Expr::make_i32(1)});
        pub_g.visibility = Visibility::Public;
        bad_g.globals.push_back(pub_g);

        const auto tc_g = TelosTypeChecker{}.check(bad_g);
        CHECK(!tc_g.ok);
        CHECK(has_diag_code(tc_g.diagnostics, "VisibilityViolation"));

        // Valid TestDecl targeting imported function
        TelosModule test_app;
        test_app.ir_version = 5;
        test_app.module_name = "test_app";
        test_app.imports.push_back({"lib", "l", {}});
        TestDecl td;
        td.id = "test:log";
        td.target_fn_id = "l::fn:log_val";
        td.args = {Expr::make_i32(7)};
        test_app.tests.push_back(td);

        const auto imp = build_imported_symbol_table(test_app, avail);
        CHECK(imp.ok);
        const auto tc_t = TelosTypeChecker{}.check(test_app, &imp.table);
        CHECK(tc_t.ok);
    }
}

void test_v5_stage2_quality_regressions() {
    using namespace telos;
    // 1. 3-module transitive DAG (core -> mid -> app) canonical type identity,
    //    dual aliases, colliding alias names, and transitive slice escape.
    {
        TelosModule core;
        core.ir_version = 5;
        core.module_name = "core";
        StructDecl tok;
        tok.name = "Token";
        tok.fields = {FieldDecl{"id", TelosType{TypeKind::I32}}};
        tok.visibility = Visibility::Public;
        core.structs.push_back(tok);

        StructDecl cbox;
        cbox.name = "CoreBox";
        cbox.fields = {FieldDecl{"b", TelosType::make_box(TelosType{TypeKind::I32})}};
        cbox.visibility = Visibility::Public;
        core.structs.push_back(cbox);

        StructDecl cview;
        cview.name = "CoreView";
        cview.fields = {FieldDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
        cview.visibility = Visibility::Public;
        core.structs.push_back(cview);

        TelosModule other;
        other.ir_version = 5;
        other.module_name = "other";
        StructDecl other_tok;
        other_tok.name = "Token";
        other_tok.fields = {FieldDecl{"id", TelosType{TypeKind::I32}}};
        other_tok.visibility = Visibility::Public;
        other.structs.push_back(other_tok);

        TelosModule mid;
        mid.ir_version = 5;
        mid.module_name = "mid";
        mid.imports.push_back({"core", "c", {}});

        StructDecl holder;
        holder.name = "Holder";
        holder.fields = {FieldDecl{"box_f", TelosType::make_struct("c::CoreBox")}};
        holder.visibility = Visibility::Public;
        mid.structs.push_back(holder);

        StructDecl vwrap;
        vwrap.name = "ViewWrap";
        vwrap.fields = {FieldDecl{"v", TelosType::make_struct("c::CoreView")}};
        vwrap.visibility = Visibility::Public;
        mid.structs.push_back(vwrap);

        FuncDecl take_tok;
        take_tok.id = "fn:take_token";
        take_tok.name = "take_token";
        take_tok.visibility = Visibility::Public;
        take_tok.params = {ParamDecl{"x", TelosType::make_struct("c::Token")}};
        take_tok.ret_type = TelosType{TypeKind::I32};
        take_tok.body.push_back(Stmt::Return{Expr::make_field_get(Expr::make_var("x"), "id")});
        mid.functions.push_back(take_tok);

        std::unordered_map<std::string, const TelosModule*> avail = {
            {"core", &core},
            {"other", &other},
            {"mid", &mid},
        };

        // 1a. Differing aliases (core as k vs mid's c) + dual aliases (core as k, core as k2) UNIFY!
        {
            TelosModule app;
            app.ir_version = 5;
            app.module_name = "app_ok";
            app.imports.push_back({"core", "k", {}});
            app.imports.push_back({"core", "k2", {}});
            app.imports.push_back({"mid", "m", {}});

            FuncDecl f;
            f.id = "fn:run";
            f.name = "run";
            f.params = {ParamDecl{"t", TelosType::make_struct("k::Token")}};
            f.ret_type = TelosType{TypeKind::I32};
            f.body.push_back(Stmt::Let{"t2", TelosType::make_struct("k2::Token"), Expr::make_var("t")});
            f.body.push_back(Stmt::Return{Expr::make_call("m::fn:take_token", {Expr::make_var("t2")})});
            app.functions.push_back(f);

            const auto imp = build_imported_symbol_table(app, avail);
            CHECK(imp.ok);
            CHECK(imp.table.resolve_canonical_type_key("k::Token") == std::optional<std::string>("core::Token"));
            CHECK(imp.table.resolve_canonical_type_key("k2::Token") == std::optional<std::string>("core::Token"));
            CHECK(imp.table.resolve_canonical_struct("k::Token") != nullptr);
            CHECK(TelosTypeChecker{}.check(app, &imp.table).ok);
        }

        // 1b. Colliding alias name: app imports other as c -> c::Token != core::Token (REJECTED!)
        {
            TelosModule app;
            app.ir_version = 5;
            app.module_name = "app_collide_c";
            app.imports.push_back({"other", "c", {}});
            app.imports.push_back({"mid", "m", {}});

            FuncDecl f;
            f.id = "fn:bad";
            f.name = "bad";
            f.params = {ParamDecl{"t", TelosType::make_struct("c::Token")}};
            f.ret_type = TelosType{TypeKind::I32};
            f.body.push_back(Stmt::Return{Expr::make_call("m::fn:take_token", {Expr::make_var("t")})});
            app.functions.push_back(f);

            const auto imp = build_imported_symbol_table(app, avail);
            CHECK(imp.ok);
            const auto tc = TelosTypeChecker{}.check(app, &imp.table);
            CHECK(!tc.ok);
            CHECK(has_diag_code(tc.diagnostics, "TypeMismatch"));
        }

        // 1c. Alias literally named "core" bound to "other": core::Token != canonical core::Token!
        {
            TelosModule app;
            app.ir_version = 5;
            app.module_name = "app_collide_core";
            app.imports.push_back({"other", "core", {}});
            app.imports.push_back({"mid", "m", {}});

            FuncDecl f;
            f.id = "fn:bad";
            f.name = "bad";
            f.params = {ParamDecl{"t", TelosType::make_struct("core::Token")}};
            f.ret_type = TelosType{TypeKind::I32};
            f.body.push_back(Stmt::Return{Expr::make_call("m::fn:take_token", {Expr::make_var("t")})});
            app.functions.push_back(f);

            const auto imp = build_imported_symbol_table(app, avail);
            CHECK(imp.ok);
            const auto tc = TelosTypeChecker{}.check(app, &imp.table);
            CHECK(!tc.ok);
            CHECK(has_diag_code(tc.diagnostics, "TypeMismatch"));
        }

        // 1d. Transitive slice-bearing struct (m::ViewWrap -> core::CoreView) rejected in return!
        {
            TelosModule app;
            app.ir_version = 5;
            app.module_name = "app_trans_slice";
            app.imports.push_back({"mid", "m", {}});

            FuncDecl f;
            f.id = "fn:bad_ret";
            f.name = "bad_ret";
            f.params = {ParamDecl{"w", TelosType::make_struct("m::ViewWrap")}};
            f.ret_type = TelosType::make_struct("m::ViewWrap");
            f.body.push_back(Stmt::Return{Expr::make_var("w")});
            app.functions.push_back(f);

            const auto imp = build_imported_symbol_table(app, avail);
            CHECK(imp.ok);
            const auto tc = TelosTypeChecker{}.check(app, &imp.table);
            CHECK(!tc.ok);
            CHECK(has_diag_code(tc.diagnostics, "EscapingBorrow"));
        }
    }

    // 2. Selective import pulls transitive same-module helper into canonical registry WITHOUT
    //    exposing it for direct naming in modules_by_alias!
    {
        TelosModule lib;
        lib.ir_version = 5;
        lib.module_name = "sel_lib";

        StructDecl inner;
        inner.name = "Inner";
        inner.fields = {FieldDecl{"v", TelosType{TypeKind::I32}}};
        inner.visibility = Visibility::Public;
        lib.structs.push_back(inner);

        StructDecl outer;
        outer.name = "Outer";
        outer.fields = {FieldDecl{"inner", TelosType::make_struct("Inner")}};
        outer.visibility = Visibility::Public;
        lib.structs.push_back(outer);

        FuncDecl id_outer;
        id_outer.id = "fn:id_outer";
        id_outer.name = "id_outer";
        id_outer.visibility = Visibility::Public;
        id_outer.params = {ParamDecl{"o", TelosType::make_struct("Outer")}};
        id_outer.ret_type = TelosType::make_struct("Outer");
        id_outer.body.push_back(Stmt::Return{Expr::make_var("o")});
        lib.functions.push_back(id_outer);

        std::unordered_map<std::string, const TelosModule*> avail = {{"sel_lib", &lib}};

        TelosModule app_ok;
        app_ok.ir_version = 5;
        app_ok.module_name = "sel_app_ok";
        app_ok.imports.push_back({"sel_lib", "l", {"struct:Outer", "fn:id_outer"}});

        FuncDecl f;
        f.id = "fn:read_nested";
        f.name = "read_nested";
        f.params = {ParamDecl{"o", TelosType::make_struct("l::Outer")}};
        f.ret_type = TelosType{TypeKind::I32};
        f.body.push_back(Stmt::Return{Expr::make_field_get(
            Expr::make_field_get(Expr::make_call("l::fn:id_outer", {Expr::make_var("o")}), "inner"),
            "v")});
        app_ok.functions.push_back(f);

        const auto imp_ok = build_imported_symbol_table(app_ok, avail);
        CHECK(imp_ok.ok);
        CHECK(imp_ok.table.find_struct("l::Inner") == nullptr);
        CHECK(imp_ok.table.canonical_structs.contains("sel_lib::Inner"));
        CHECK(TelosTypeChecker{}.check(app_ok, &imp_ok.table).ok);

        // Directly naming un-imported l::Inner must still fail!
        TelosModule app_bad = app_ok;
        FuncDecl g;
        g.id = "fn:direct_inner";
        g.name = "direct_inner";
        g.params = {ParamDecl{"x", TelosType::make_struct("l::Inner")}};
        g.ret_type = TelosType{TypeKind::Void};
        g.body.push_back(Stmt::Return{std::nullopt});
        app_bad.functions.push_back(g);

        const auto tc_bad = TelosTypeChecker{}.check(app_bad, &imp_ok.table);
        CHECK(!tc_bad.ok);
        CHECK(has_diag_code(tc_bad.diagnostics, "UnknownImportedSymbol"));
    }

    // 3. decode_lite3 round-trip with >= 16 selective import symbols in ImportDecl::symbols
    {
        TelosModule mod;
        mod.ir_version = 5;
        mod.module_name = "many_syms_mod";
        ImportDecl imp;
        imp.module_name = "big_lib";
        imp.alias = "bl";
        for (int i = 0; i < 18; ++i) {
            imp.symbols.push_back("fn:f" + std::to_string(i));
        }
        mod.imports.push_back(std::move(imp));

        const auto l3 = encode_lite3(mod);
        CHECK(l3.ok);
        const auto dec = decode_lite3(l3.value);
        CHECK(dec.ok);
        CHECK(dec.value == mod);
        CHECK(dec.value.imports.size() == 1);
        CHECK(dec.value.imports[0].symbols.size() == 18);
    }

    // 4. compute_interface_sha256: contract-only alias rebinding invalidates hash;
    //    public global init change does NOT invalidate hash.
    {
        TelosModule m1;
        m1.ir_version = 5;
        m1.module_name = "contract_hash_mod";
        m1.imports.push_back({"dep_a", "dep", {}});

        GlobalDecl g;
        g.id = "g:cnt";
        g.name = "cnt";
        g.type = TelosType::make_atomic(TelosType{TypeKind::I64});
        g.init = Expr::make_i64(0);
        g.visibility = Visibility::Public;
        m1.globals.push_back(g);

        FuncDecl f;
        f.id = "fn:guarded";
        f.name = "guarded";
        f.visibility = Visibility::Public;
        f.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        f.ret_type = TelosType{TypeKind::I32};
        f.requires_exprs.push_back(Expr::make_call("dep::fn:is_valid", {Expr::make_var("x")}));
        f.body.push_back(Stmt::Return{Expr::make_var("x")});
        m1.functions.push_back(f);

        const std::string h1 = compute_interface_sha256(m1);

        // Changing public global init body keeps interface_sha256 identical
        TelosModule m_global_init = m1;
        m_global_init.globals[0].init = Expr::make_i64(999);
        CHECK(compute_interface_sha256(m_global_init) == h1);

        // Rebinding alias used ONLY in public function's requires contract changes interface_sha256!
        TelosModule m_rebind = m1;
        m_rebind.imports[0].module_name = "dep_b";
        CHECK(compute_interface_sha256(m_rebind) != h1);
    }

    // 5. resolve_topological_order: self-cycle, 3-cycle, DuplicateModuleName, permutation determinism
    {
        // Self-cycle
        TelosModule self_m;
        self_m.ir_version = 5;
        self_m.module_name = "self_m";
        self_m.imports.push_back({"self_m", "self_m", {}});
        const auto self_topo = resolve_topological_order({self_m});
        CHECK(!self_topo.ok);
        CHECK(has_diag_code(self_topo.diagnostics, "CircularModuleImport"));
        CHECK(!self_topo.diagnostics.empty() && self_topo.diagnostics[0].actual == "self_m -> self_m");

        // 3-cycle: a -> b -> c -> a
        TelosModule ca, cb, cc;
        ca.ir_version = 5; ca.module_name = "a"; ca.imports.push_back({"b", "b", {}});
        cb.ir_version = 5; cb.module_name = "b"; cb.imports.push_back({"c", "c", {}});
        cc.ir_version = 5; cc.module_name = "c"; cc.imports.push_back({"a", "a", {}});
        const auto c3_topo = resolve_topological_order({ca, cb, cc});
        CHECK(!c3_topo.ok);
        CHECK(has_diag_code(c3_topo.diagnostics, "CircularModuleImport"));
        CHECK(!c3_topo.diagnostics.empty() &&
              c3_topo.diagnostics[0].actual == "a -> b -> c -> a");

        // DuplicateModuleName
        TelosModule d1, d2;
        d1.ir_version = 5; d1.module_name = "dup";
        d2.ir_version = 5; d2.module_name = "dup";
        const auto dup_topo = resolve_topological_order({d1, d2});
        CHECK(!dup_topo.ok);
        CHECK(has_diag_code(dup_topo.diagnostics, "DuplicateModuleName"));

        // Permutation determinism on diamond DAG (d -> {b, c} -> a)
        TelosModule pa, pb, pc, pd;
        pa.ir_version = 5; pa.module_name = "a";
        pb.ir_version = 5; pb.module_name = "b"; pb.imports.push_back({"a", "a", {}});
        pc.ir_version = 5; pc.module_name = "c"; pc.imports.push_back({"a", "a", {}});
        pd.ir_version = 5; pd.module_name = "d";
        pd.imports.push_back({"c", "c", {}});
        pd.imports.push_back({"b", "b", {}});

        const auto t1 = resolve_topological_order({pa, pb, pc, pd});
        const auto t2 = resolve_topological_order({pd, pc, pb, pa});
        const auto t3 = resolve_topological_order({pc, pa, pd, pb});
        CHECK(t1.ok && t2.ok && t3.ok);
        CHECK(t1.ordered_module_names == t2.ordered_module_names);
        CHECK(t1.ordered_module_names == t3.ordered_module_names);
        CHECK(t1.ordered_module_names.front() == "a");
        CHECK(t1.ordered_module_names.back() == "d");
    }

    // 6. Selective import exact-ID priority & ambiguity rejection
    {
        TelosModule tgt;
        tgt.ir_version = 5;
        tgt.module_name = "prio_tgt";

        FuncDecl f1;
        f1.id = "fn:alpha";
        f1.name = "beta";
        f1.visibility = Visibility::Public;
        f1.ret_type = TelosType{TypeKind::I32};
        f1.body.push_back(Stmt::Return{Expr::make_i32(1)});
        tgt.functions.push_back(f1);

        FuncDecl f2;
        f2.id = "fn:other";
        f2.name = "alpha";
        f2.visibility = Visibility::Public;
        f2.ret_type = TelosType{TypeKind::I64};
        f2.body.push_back(Stmt::Return{Expr::make_i64(2)});
        tgt.functions.push_back(f2);

        FuncDecl dup1;
        dup1.id = "fn:dup1";
        dup1.name = "same";
        dup1.visibility = Visibility::Public;
        dup1.ret_type = TelosType{TypeKind::I32};
        dup1.body.push_back(Stmt::Return{Expr::make_i32(1)});
        tgt.functions.push_back(dup1);

        FuncDecl dup2;
        dup2.id = "fn:dup2";
        dup2.name = "same";
        dup2.visibility = Visibility::Public;
        dup2.ret_type = TelosType{TypeKind::I32};
        dup2.body.push_back(Stmt::Return{Expr::make_i32(2)});
        tgt.functions.push_back(dup2);

        std::unordered_map<std::string, const TelosModule*> avail = {{"prio_tgt", &tgt}};

        TelosModule caller;
        caller.ir_version = 5;
        caller.module_name = "prio_caller";
        caller.imports.push_back({"prio_tgt", "p", {"fn:alpha"}});
        const auto imp = build_imported_symbol_table(caller, avail);
        CHECK(imp.ok);
        const auto* fv = imp.table.find_func("p::fn:alpha");
        CHECK(fv != nullptr);
        CHECK(fv != nullptr && fv->id == "fn:alpha" && fv->name == "beta");
        CHECK(imp.table.find_func("p::fn:other") == nullptr);

        TelosModule ambig;
        ambig.ir_version = 5;
        ambig.module_name = "ambig_caller";
        ambig.imports.push_back({"prio_tgt", "p", {"fn:same"}});
        const auto imp_ambig = build_imported_symbol_table(ambig, avail);
        CHECK(!imp_ambig.ok);
        CHECK(has_diag_code(imp_ambig.diagnostics, "UnknownImportedSymbol"));
    }

    // 7. Visibility enforcement completeness:
    //    - Public signature leaking Private struct in ir_version 4
    //    - Public function contracts leaking Private local fn/global/struct
    //    - Parameter shadowing Private local global in contract does NOT false-positive
    //    - Mismatched ImportedSymbolTable alias binding -> UnknownImportModule
    {
        TelosModule v4_leak;
        v4_leak.ir_version = 4;
        v4_leak.module_name = "v4_leak";
        StructDecl priv_s;
        priv_s.name = "Secret";
        priv_s.fields = {FieldDecl{"v", TelosType{TypeKind::I32}}};
        priv_s.visibility = Visibility::Private;
        v4_leak.structs.push_back(priv_s);

        FuncDecl pub_f;
        pub_f.id = "fn:pub_f";
        pub_f.name = "pub_f";
        pub_f.visibility = Visibility::Public;
        pub_f.ret_type = TelosType::make_struct("Secret");
        pub_f.body.push_back(Stmt::Return{Expr::make_struct_init("Secret", {Expr::make_i32(1)})});
        v4_leak.functions.push_back(pub_f);

        const auto tc_v4 = TelosTypeChecker{}.check(v4_leak);
        CHECK(!tc_v4.ok);
        CHECK(has_diag_code(tc_v4.diagnostics, "VisibilityViolation"));

        // Public contract referencing private function & private global & private struct
        TelosModule c_leak;
        c_leak.ir_version = 5;
        c_leak.module_name = "c_leak";
        c_leak.structs.push_back(priv_s);

        GlobalDecl priv_g;
        priv_g.id = "g:priv_g";
        priv_g.name = "priv_g";
        priv_g.type = TelosType::make_atomic(TelosType{TypeKind::I32});
        priv_g.init = Expr::make_i32(0);
        priv_g.visibility = Visibility::Private;
        c_leak.globals.push_back(priv_g);

        FuncDecl priv_fn;
        priv_fn.id = "fn:priv_pred";
        priv_fn.name = "priv_pred";
        priv_fn.visibility = Visibility::Private;
        priv_fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        priv_fn.ret_type = TelosType{TypeKind::Bool};
        priv_fn.body.push_back(Stmt::Return{Expr::make_bool(true)});
        c_leak.functions.push_back(priv_fn);

        FuncDecl bad_contract_fn;
        bad_contract_fn.id = "fn:bad_c";
        bad_contract_fn.name = "bad_c";
        bad_contract_fn.visibility = Visibility::Public;
        bad_contract_fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        bad_contract_fn.ret_type = TelosType{TypeKind::I32};
        bad_contract_fn.requires_exprs.push_back(
            Expr::make_call("fn:priv_pred", {Expr::make_var("x")}));
        bad_contract_fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte,
            Expr::make_field_get(Expr::make_struct_init("Secret", {Expr::make_var("result")}), "v"),
            Expr::make_atomic_load(Expr::make_var("priv_g"))));
        bad_contract_fn.body.push_back(Stmt::Return{Expr::make_var("x")});
        c_leak.functions.push_back(bad_contract_fn);

        const auto tc_c = TelosTypeChecker{}.check(c_leak);
        CHECK(!tc_c.ok);
        size_t vis_count = 0;
        for (const auto& d : tc_c.diagnostics) {
            if (d.code == "VisibilityViolation") ++vis_count;
        }
        CHECK(vis_count >= 3);

        // Parameter shadowing private global in contract -> allowed!
        TelosModule shadow_ok;
        shadow_ok.ir_version = 5;
        shadow_ok.module_name = "shadow_ok";
        shadow_ok.globals.push_back(priv_g);
        FuncDecl ok_fn;
        ok_fn.id = "fn:ok_shadow";
        ok_fn.name = "ok_shadow";
        ok_fn.visibility = Visibility::Public;
        ok_fn.params = {ParamDecl{"priv_g", TelosType{TypeKind::I32}}};
        ok_fn.ret_type = TelosType{TypeKind::I32};
        ok_fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("priv_g"), Expr::make_i32(0)));
        ok_fn.body.push_back(Stmt::Return{Expr::make_var("priv_g")});
        shadow_ok.functions.push_back(ok_fn);
        CHECK(TelosTypeChecker{}.check(shadow_ok).ok);

        // Mismatched ImportedSymbolTable alias binding -> UnknownImportModule
        TelosModule mismatch_mod;
        mismatch_mod.ir_version = 5;
        mismatch_mod.module_name = "mismatch_mod";
        mismatch_mod.imports.push_back({"expected_lib", "l", {}});
        ImportedSymbolTable bad_tbl;
        ImportedModuleView wrong_view;
        wrong_view.module_name = "different_lib";
        wrong_view.alias = "l";
        bad_tbl.modules_by_alias.emplace("l", std::move(wrong_view));
        const auto tc_mm = TelosTypeChecker{}.check(mismatch_mod, &bad_tbl);
        CHECK(!tc_mm.ok);
        CHECK(has_diag_code(tc_mm.diagnostics, "UnknownImportModule"));
    }

    // 8. Injective mangling non-collision & Stmt::SliceSet v5 detection
    {
        CHECK(mangle_module_func_name("foo", "bar_baz", false) !=
              mangle_module_func_name("foo_bar", "baz", false));
        CHECK(mangle_module_global_name("foo", "bar_baz") !=
              mangle_module_global_name("foo_bar", "baz"));
        CHECK(mangle_module_func_name("foo", "c_export", true) == "c_export");

        TelosModule ss_mod;
        ss_mod.ir_version = 4;
        ss_mod.module_name = "ss_mod";
        FuncDecl f;
        f.id = "fn:f";
        f.name = "f";
        f.ret_type = TelosType{TypeKind::Void};
        f.body.push_back(Stmt::make_slice_set("l::buf", Expr::make_i64(0), Expr::make_i32(1)));
        f.body.push_back(Stmt::Return{std::nullopt});
        ss_mod.functions.push_back(f);
        CHECK(uses_v5_features(ss_mod));
    }

    // 9. Iterative worklist in CanonicalClosureBuilder: 12-deep result<box<Node_i>, i32> chain
    //    must canonicalize every struct field without hitting kMaxTypeDepth and pass
    //    both TelosTypeChecker and TelosBorrowChecker.
    {
        TelosModule chain_lib;
        chain_lib.ir_version = 5;
        chain_lib.module_name = "chain_lib";

        StructDecl n0;
        n0.name = "Node0";
        n0.fields = {FieldDecl{"v", TelosType{TypeKind::I32}}};
        n0.visibility = Visibility::Public;
        chain_lib.structs.push_back(n0);

        for (int i = 1; i < 12; ++i) {
            StructDecl ni;
            ni.name = "Node" + std::to_string(i);
            ni.fields = {FieldDecl{
                "next",
                TelosType::make_result(
                    TelosType::make_box(TelosType::make_struct("Node" + std::to_string(i - 1))),
                    TelosType{TypeKind::I32})}};
            ni.visibility = Visibility::Public;
            chain_lib.structs.push_back(std::move(ni));
        }

        FuncDecl touch;
        touch.id = "fn:touch";
        touch.name = "touch";
        touch.visibility = Visibility::Public;
        touch.params = {ParamDecl{"n", TelosType::make_struct("Node11")}};
        touch.ret_type = TelosType{TypeKind::I32};
        touch.body.push_back(Stmt::Return{Expr::make_i32(42)});
        chain_lib.functions.push_back(touch);

        std::unordered_map<std::string, const TelosModule*> avail = {{"chain_lib", &chain_lib}};

        TelosModule app;
        app.ir_version = 5;
        app.module_name = "chain_app";
        app.imports.push_back({"chain_lib", "cl", {"struct:Node11", "fn:touch"}});

        FuncDecl run_fn;
        run_fn.id = "fn:run";
        run_fn.name = "run";
        run_fn.params = {ParamDecl{"n", TelosType::make_struct("cl::Node11")}};
        run_fn.ret_type = TelosType{TypeKind::I32};
        run_fn.body.push_back(Stmt::Return{Expr::make_call("cl::fn:touch", {Expr::make_var("n")})});
        app.functions.push_back(run_fn);

        const auto imp = build_imported_symbol_table(app, avail);
        CHECK(imp.ok);
        for (int i = 0; i < 12; ++i) {
            const std::string key = "chain_lib::Node" + std::to_string(i);
            CHECK(imp.table.canonical_structs.contains(key));
            if (i >= 1) {
                const auto& sd = imp.table.canonical_structs.at(key);
                CHECK(sd.fields.size() == 1);
                CHECK(sd.fields[0].type.kind == TypeKind::Result);
                CHECK(sd.fields[0].type.elem && sd.fields[0].type.elem->kind == TypeKind::Box);
                CHECK(sd.fields[0].type.elem->elem &&
                      sd.fields[0].type.elem->elem->kind == TypeKind::Struct &&
                      sd.fields[0].type.elem->elem->name ==
                          "chain_lib::Node" + std::to_string(i - 1));
            }
        }
        CHECK(TelosTypeChecker{}.check(app, &imp.table).ok);
        CHECK(TelosBorrowChecker{}.check(app, &imp.table).ok);
    }

    // 10. Unconditional alias -> module_name rewrite when transitive target is absent from
    //     available_modules: mid's c::Token (where mid imports core as c) must canonicalize
    //     to "core::Token" and NOT unify with an unrelated module literally named "c"!
    {
        TelosModule mod_c;
        mod_c.ir_version = 5;
        mod_c.module_name = "c";
        StructDecl fake_tok;
        fake_tok.name = "Token";
        fake_tok.fields = {FieldDecl{"id", TelosType{TypeKind::I32}}};
        fake_tok.visibility = Visibility::Public;
        mod_c.structs.push_back(fake_tok);

        TelosModule mid;
        mid.ir_version = 5;
        mid.module_name = "mid";
        mid.imports.push_back({"core", "c", {}});
        FuncDecl take;
        take.id = "fn:take";
        take.name = "take";
        take.visibility = Visibility::Public;
        take.params = {ParamDecl{"x", TelosType::make_struct("c::Token")}};
        take.ret_type = TelosType{TypeKind::I32};
        take.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mid.functions.push_back(take);

        // Intentionally omit "core" from available_modules!
        std::unordered_map<std::string, const TelosModule*> avail = {
            {"c", &mod_c},
            {"mid", &mid},
        };

        TelosModule app;
        app.ir_version = 5;
        app.module_name = "app_missing_core";
        app.imports.push_back({"c", "cm", {}});
        app.imports.push_back({"mid", "m", {}});

        FuncDecl bad;
        bad.id = "fn:bad";
        bad.name = "bad";
        bad.params = {ParamDecl{"t", TelosType::make_struct("cm::Token")}};
        bad.ret_type = TelosType{TypeKind::I32};
        bad.body.push_back(Stmt::Return{Expr::make_call("m::fn:take", {Expr::make_var("t")})});
        app.functions.push_back(bad);

        const auto imp = build_imported_symbol_table(app, avail);
        CHECK(imp.ok);
        const auto* fv = imp.table.find_func("m::fn:take");
        CHECK(fv != nullptr && fv->params.size() == 1);
        CHECK(fv != nullptr && fv->params[0].type.name == "core::Token");

        const auto tc = TelosTypeChecker{}.check(app, &imp.table);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "TypeMismatch"));
    }
}

void test_v5_byte_primitives_bijection_and_typecheck() {
    using namespace telos;

    // 1. Tri-format (JSON <-> Lite3 <-> S-expr) round-trip + canonical hash + grammar
    {
        TelosModule mod;
        mod.ir_version = 5;
        mod.module_name = "byte_ops_v5";

        // fn:bitcast_all(x: f64, y: f32) -> u64
        FuncDecl f_bc;
        f_bc.id = "fn:bitcast_all";
        f_bc.name = "bitcast_all";
        f_bc.visibility = Visibility::Public;
        f_bc.params = {
            ParamDecl{"x", TelosType{TypeKind::F64}},
            ParamDecl{"y", TelosType{TypeKind::F32}},
        };
        f_bc.ret_type = TelosType{TypeKind::U64};
        f_bc.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_var("result"),
            Expr::make_bitcast(
                TelosType{TypeKind::U64},
                Expr::make_bitcast(
                    TelosType{TypeKind::F64},
                    Expr::make_bitcast(TelosType{TypeKind::U64}, Expr::make_var("x"))))));
        f_bc.body.push_back(Stmt::Let{
            "u32_bits",
            TelosType{TypeKind::U32},
            Expr::make_bitcast(TelosType{TypeKind::U32}, Expr::make_var("y")),
        });
        f_bc.body.push_back(Stmt::Let{
            "f32_rt",
            TelosType{TypeKind::F32},
            Expr::make_bitcast(TelosType{TypeKind::F32}, Expr::make_var("u32_bits")),
        });
        f_bc.body.push_back(Stmt::Let{
            "u64_bits",
            TelosType{TypeKind::U64},
            Expr::make_bitcast(TelosType{TypeKind::U64}, Expr::make_var("x")),
        });
        f_bc.body.push_back(Stmt::Let{
            "f64_rt",
            TelosType{TypeKind::F64},
            Expr::make_bitcast(TelosType{TypeKind::F64}, Expr::make_var("u64_bits")),
        });
        f_bc.body.push_back(Stmt::Return{
            Expr::make_bitcast(TelosType{TypeKind::U64}, Expr::make_var("f64_rt"))});
        mod.functions.push_back(std::move(f_bc));

        // fn:sub_and_copy(dst: mut_slice<u8>, src: slice<u8>, ofs: i64, n: i64) -> i64
        FuncDecl f_sc;
        f_sc.id = "fn:sub_and_copy";
        f_sc.name = "sub_and_copy";
        f_sc.visibility = Visibility::Public;
        f_sc.effects = EffectBits::ReadMem | EffectBits::WriteMem;
        f_sc.params = {
            ParamDecl{"dst", TelosType::make_mut_slice(TelosType{TypeKind::U8})},
            ParamDecl{"src", TelosType::make_slice(TelosType{TypeKind::U8})},
            ParamDecl{"ofs", TelosType{TypeKind::I64}},
            ParamDecl{"n", TelosType{TypeKind::I64}},
        };
        f_sc.ret_type = TelosType{TypeKind::I64};
        f_sc.body.push_back(Stmt::make_slice_copy(
            Expr::make_var("dst"),
            Expr::make_var("ofs"),
            Expr::make_subslice(Expr::make_var("src"), Expr::make_var("ofs"), Expr::make_var("n")),
            Expr::make_i64(0),
            Expr::make_var("n")));
        // Intra-buffer self-copy (mut_slice -> mut_slice)
        f_sc.body.push_back(Stmt::make_slice_copy(
            Expr::make_var("dst"),
            Expr::make_i64(0),
            Expr::make_var("dst"),
            Expr::make_var("ofs"),
            Expr::make_var("n")));
        f_sc.body.push_back(Stmt::Return{Expr::make_slice_len(
            Expr::make_subslice(Expr::make_var("dst"), Expr::make_var("ofs"), Expr::make_var("n")))});
        mod.functions.push_back(std::move(f_sc));

        CHECK(uses_v5_features(mod));
        CHECK(TelosTypeChecker{}.check(mod).ok);
        CHECK(TelosBorrowChecker{}.check(mod).ok);

        // JSON round-trip
        const std::string json_str = encode_json(mod);
        CHECK(json_str.find("\"bitcast\"") != std::string::npos);
        CHECK(json_str.find("\"subslice\"") != std::string::npos);
        CHECK(json_str.find("\"slice_copy\"") != std::string::npos);
        const auto from_json = decode_json(json_str);
        CHECK(from_json.ok);
        CHECK(from_json.value == mod);

        // Lite3 binary round-trip
        const auto l3 = encode_lite3(mod);
        CHECK(l3.ok);
        const auto from_l3 = decode_lite3(l3.value);
        CHECK(from_l3.ok);
        CHECK(from_l3.value == mod);

        // S-expr round-trip + ir_version inference
        const std::string sx = encode_sexpr(mod);
        CHECK(sx.find("(bitcast ") != std::string::npos);
        CHECK(sx.find("(subslice ") != std::string::npos);
        CHECK(sx.find("(slice_copy ") != std::string::npos);
        const auto from_sx = decode_sexpr(sx);
        CHECK(from_sx.ok);
        CHECK(from_sx.value == mod);

        // Deterministic canonical hash across all 3 decoded forms
        const std::string h0 = compute_module_sha256(mod);
        CHECK(h0.size() == 64);
        CHECK(compute_module_sha256(from_json.value) == h0);
        CHECK(compute_module_sha256(from_l3.value) == h0);
        CHECK(compute_module_sha256(from_sx.value) == h0);

        // Grammar documents all 3 primitives
        const std::string g = sexpr_grammar_spec();
        CHECK(g.find("bitcast") != std::string::npos);
        CHECK(g.find("subslice") != std::string::npos);
        CHECK(g.find("slice_copy") != std::string::npos);
    }

    // 2. InvalidBitCast rejection on every disallowed pair
    auto check_invalid_bitcast = [&](TelosType src_ty, TelosType dst_ty) {
        TelosModule m;
        m.ir_version = 5;
        m.module_name = "bad_bc";
        FuncDecl fn;
        fn.id = "fn:f";
        fn.name = "f";
        fn.params = {ParamDecl{"x", src_ty}};
        fn.ret_type = dst_ty.kind == TypeKind::Slice ? TelosType{TypeKind::U64} : dst_ty;
        fn.body.push_back(Stmt::ExprStmt{Expr::make_bitcast(dst_ty, Expr::make_var("x"))});
        fn.body.push_back(Stmt::Return{Expr::make_u64(0)});
        m.functions.push_back(std::move(fn));
        const auto tc = TelosTypeChecker{}.check(m);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "InvalidBitCast"));
    };
    check_invalid_bitcast(TelosType{TypeKind::I64}, TelosType{TypeKind::F64});
    check_invalid_bitcast(TelosType{TypeKind::F64}, TelosType{TypeKind::U32});
    check_invalid_bitcast(TelosType{TypeKind::U64}, TelosType{TypeKind::U64});
    check_invalid_bitcast(TelosType{TypeKind::F32}, TelosType{TypeKind::U64});
    check_invalid_bitcast(TelosType::make_slice(TelosType{TypeKind::U8}), TelosType{TypeKind::U64});
    check_invalid_bitcast(TelosType{TypeKind::U64}, TelosType::make_slice(TelosType{TypeKind::U8}));

    // 3. Wrong-type subslice rejection (non-u8 slice, i32 start/len)
    {
        TelosModule m;
        m.ir_version = 5;
        m.module_name = "bad_subslice";
        FuncDecl fn;
        fn.id = "fn:f";
        fn.name = "f";
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Return{Expr::make_slice_len(
            Expr::make_subslice(Expr::make_var("s"), Expr::make_i32(0), Expr::make_i32(1)))});
        m.functions.push_back(std::move(fn));
        const auto tc = TelosTypeChecker{}.check(m);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "TypeMismatch"));
    }

    // 4. Wrong-type slice_copy & missing ReadMem/WriteMem -> EffectViolation
    {
        // 4a. Immutable slice<u8> as dst + non-i64 len
        TelosModule m;
        m.ir_version = 5;
        m.module_name = "bad_slice_copy_ty";
        FuncDecl fn;
        fn.id = "fn:f";
        fn.name = "f";
        fn.effects = EffectBits::ReadMem | EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"dst", TelosType::make_slice(TelosType{TypeKind::U8})},
            ParamDecl{"src", TelosType::make_slice(TelosType{TypeKind::I32})},
        };
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::make_slice_copy(
            Expr::make_var("dst"), Expr::make_i32(0), Expr::make_var("src"),
            Expr::make_i64(0), Expr::make_i32(4)));
        fn.body.push_back(Stmt::Return{std::nullopt});
        m.functions.push_back(std::move(fn));
        const auto tc = TelosTypeChecker{}.check(m);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "TypeMismatch"));
    }
    for (uint32_t eff : {EffectBits::Pure, EffectBits::ReadMem, EffectBits::WriteMem}) {
        TelosModule m;
        m.ir_version = 5;
        m.module_name = "bad_slice_copy_eff";
        FuncDecl fn;
        fn.id = "fn:f";
        fn.name = "f";
        fn.effects = eff;
        fn.params = {
            ParamDecl{"dst", TelosType::make_mut_slice(TelosType{TypeKind::U8})},
            ParamDecl{"src", TelosType::make_slice(TelosType{TypeKind::U8})},
        };
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::make_slice_copy(
            Expr::make_var("dst"), Expr::make_i64(0), Expr::make_var("src"),
            Expr::make_i64(0), Expr::make_i64(0)));
        fn.body.push_back(Stmt::Return{std::nullopt});
        m.functions.push_back(std::move(fn));
        const auto tc = TelosTypeChecker{}.check(m);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "EffectViolation"));
    }

    // 5. BorrowChecker: reject aliasing buf_as_mut_slice(b) + buf_as_slice(b) in slice_copy,
    //    but allow buf_as_mut_slice(b) + buf_as_mut_slice(b) (lowers to memmove!)
    {
        TelosModule m_bad;
        m_bad.ir_version = 5;
        m_bad.module_name = "alias_copy_bad";
        FuncDecl fn;
        fn.id = "fn:f";
        fn.name = "f";
        fn.effects = EffectBits::ReadMem | EffectBits::WriteMem;
        fn.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::U8})}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::make_slice_copy(
            Expr::make_buf_as_mut_slice("b"), Expr::make_i64(0),
            Expr::make_buf_as_slice("b"), Expr::make_i64(0), Expr::make_i64(0)));
        fn.body.push_back(Stmt::Return{std::nullopt});
        m_bad.functions.push_back(std::move(fn));
        CHECK(TelosTypeChecker{}.check(m_bad).ok);
        const auto bc_bad = TelosBorrowChecker{}.check(m_bad);
        CHECK(!bc_bad.ok);
        CHECK(has_diag_code(bc_bad.diagnostics, "BorrowConflict"));

        TelosModule m_ok = m_bad;
        std::get<Stmt::SliceCopy>(m_ok.functions[0].body[0].node).src =
            Expr::make_buf_as_mut_slice("b");
        CHECK(TelosTypeChecker{}.check(m_ok).ok);
        CHECK(TelosBorrowChecker{}.check(m_ok).ok);
    }
}

void test_v6_generics_bijection_and_monomorphization() {
    using namespace telos;
    // 1. Build a rich ir_version 6 generic module:
    //    - struct Pair<T, U> { first: T, second: U }
    //    - fn clamp_t<T>(x: T, lo: T, hi: T) -> T
    //    - fn swap_pair<T, U>(p: Pair<T, U>) -> Pair<U, T>
    //    - fn main() -> i64 using nested Pair<Pair<i32, i64>, bool>, clamp_t<i32>, clamp_t<i64>, swap_pair<i64, u32>
    TelosModule mod;
    mod.ir_version = 6;
    mod.module_name = "generics_ir";

    {
        StructDecl pair;
        pair.name = "Pair";
        pair.visibility = Visibility::Public;
        pair.type_params = {"T", "U"};
        pair.fields = {
            FieldDecl{"first", TelosType::make_type_param("T")},
            FieldDecl{"second", TelosType::make_type_param("U")},
        };
        mod.structs.push_back(std::move(pair));
    }

    {
        FuncDecl clamp_fn;
        clamp_fn.id = "fn:clamp_t";
        clamp_fn.name = "clamp_t";
        clamp_fn.export_c = false;
        clamp_fn.visibility = Visibility::Public;
        clamp_fn.visibility_explicit = true;
        clamp_fn.type_params = {"T"};
        clamp_fn.params = {
            ParamDecl{"x", TelosType::make_type_param("T")},
            ParamDecl{"lo", TelosType::make_type_param("T")},
            ParamDecl{"hi", TelosType::make_type_param("T")},
        };
        clamp_fn.ret_type = TelosType::make_type_param("T");
        clamp_fn.effects = EffectBits::Pure;
        clamp_fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("lo"), Expr::make_var("hi")));
        clamp_fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_var("lo")));
        clamp_fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("result"), Expr::make_var("hi")));
        clamp_fn.body.push_back(Stmt::If{
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_var("lo")),
            {Stmt::Return{Expr::make_var("lo")}},
            {Stmt::If{
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_var("hi")),
                {Stmt::Return{Expr::make_var("hi")}},
                {Stmt::Return{Expr::make_var("x")}},
            }},
        });
        mod.functions.push_back(std::move(clamp_fn));
    }

    {
        FuncDecl swap_fn;
        swap_fn.id = "fn:swap_pair";
        swap_fn.name = "swap_pair";
        swap_fn.export_c = false;
        swap_fn.visibility = Visibility::Public;
        swap_fn.visibility_explicit = true;
        swap_fn.type_params = {"T", "U"};
        swap_fn.params = {
            ParamDecl{"p", TelosType::make_type_app("Pair", {
                               TelosType::make_type_param("T"),
                               TelosType::make_type_param("U"),
                           })},
        };
        swap_fn.ret_type = TelosType::make_type_app("Pair", {
            TelosType::make_type_param("U"),
            TelosType::make_type_param("T"),
        });
        swap_fn.effects = EffectBits::Pure;
        swap_fn.body.push_back(Stmt::Return{
            Expr::make_struct_init(
                "Pair",
                {Expr::make_field_get(Expr::make_var("p"), "second"),
                 Expr::make_field_get(Expr::make_var("p"), "first")},
                {TelosType::make_type_param("U"), TelosType::make_type_param("T")}),
        });
        mod.functions.push_back(std::move(swap_fn));
    }

    {
        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.visibility = Visibility::Public;
        main_fn.visibility_explicit = true;
        main_fn.ret_type = TelosType{TypeKind::I64};
        main_fn.effects = EffectBits::Pure;

        // Nested TypeApp: Pair<Pair<i32, i64>, bool>
        const TelosType inner_ty =
            TelosType::make_type_app("Pair", {TelosType{TypeKind::I32}, TelosType{TypeKind::I64}});
        const TelosType nested_ty =
            TelosType::make_type_app("Pair", {inner_ty, TelosType{TypeKind::Bool}});
        main_fn.body.push_back(Stmt::Let{
            "inner",
            inner_ty,
            Expr::make_struct_init(
                "Pair",
                {Expr::make_i32(10), Expr::make_i64(20)},
                {TelosType{TypeKind::I32}, TelosType{TypeKind::I64}}),
        });
        main_fn.body.push_back(Stmt::Let{
            "nested",
            nested_ty,
            Expr::make_struct_init(
                "Pair",
                {Expr::make_var("inner"), Expr::make_bool(true)},
                {inner_ty, TelosType{TypeKind::Bool}}),
        });
        main_fn.body.push_back(Stmt::Let{
            "c32",
            TelosType{TypeKind::I32},
            Expr::make_call("fn:clamp_t",
                            {Expr::make_i32(50), Expr::make_i32(0), Expr::make_i32(30)},
                            {TelosType{TypeKind::I32}}),
        });
        main_fn.body.push_back(Stmt::Let{
            "c64",
            TelosType{TypeKind::I64},
            Expr::make_call("fn:clamp_t",
                            {Expr::make_i64(-5), Expr::make_i64(10), Expr::make_i64(100)},
                            {TelosType{TypeKind::I64}}),
        });
        main_fn.body.push_back(Stmt::Let{
            "p",
            TelosType::make_type_app("Pair", {TelosType{TypeKind::I64}, TelosType{TypeKind::U32}}),
            Expr::make_struct_init(
                "Pair",
                {Expr::make_var("c64"), Expr::make_u32(7)},
                {TelosType{TypeKind::I64}, TelosType{TypeKind::U32}}),
        });
        main_fn.body.push_back(Stmt::Let{
            "sp",
            TelosType::make_type_app("Pair", {TelosType{TypeKind::U32}, TelosType{TypeKind::I64}}),
            Expr::make_call("fn:swap_pair",
                            {Expr::make_var("p")},
                            {TelosType{TypeKind::I64}, TelosType{TypeKind::U32}}),
        });
        main_fn.body.push_back(Stmt::Return{
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_cast(TelosType{TypeKind::I64}, Expr::make_var("c32")),
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("sp"), "second"),
                    Expr::make_field_get(
                        Expr::make_field_get(Expr::make_var("nested"), "first"), "second"))),
        });
        mod.functions.push_back(std::move(main_fn));
    }

    CHECK(uses_v6_features(mod));

    // Tri-format JSON / Lite3 / S-expr round-trip & identical canonical SHA-256
    const std::string sha_orig = compute_module_sha256(mod);
    CHECK(sha_orig.size() == 64);

    const std::string json_str = encode_json(mod);
    const auto from_json = decode_json(json_str);
    CHECK(from_json.ok);
    CHECK(from_json.value == mod);
    CHECK(compute_module_sha256(from_json.value) == sha_orig);

    const auto l3_enc = encode_lite3(mod);
    CHECK(l3_enc.ok);
    const auto from_l3 = decode_lite3(l3_enc.value);
    CHECK(from_l3.ok);
    CHECK(from_l3.value == mod);
    CHECK(compute_module_sha256(from_l3.value) == sha_orig);

    const std::string sexpr_str = encode_sexpr(mod);
    CHECK(sexpr_str.find("(type_params T U)") != std::string::npos);
    CHECK(sexpr_str.find("(type_param T)") != std::string::npos);
    CHECK(sexpr_str.find("(type_app Pair (type_app Pair i32 i64) bool)") != std::string::npos);
    CHECK(sexpr_str.find("(type_args i32)") != std::string::npos);
    const auto from_sexpr = decode_sexpr(sexpr_str);
    CHECK(from_sexpr.ok);
    CHECK(from_sexpr.value.ir_version == 6);
    CHECK(from_sexpr.value == mod);
    CHECK(compute_module_sha256(from_sexpr.value) == sha_orig);

    // Qualified (type_app alias::Pair i64 u32) round-trip
    {
        TelosModule qm;
        qm.ir_version = 6;
        qm.module_name = "qual_gen";
        qm.imports.push_back(ImportDecl{"dep", "d", {}});
        FuncDecl fn;
        fn.id = "fn:f";
        fn.name = "f";
        fn.visibility = Visibility::Public;
        fn.visibility_explicit = true;
        fn.params = {ParamDecl{"p", TelosType::make_type_app("d::Pair", {TelosType{TypeKind::I64}, TelosType{TypeKind::U32}})}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Return{Expr::make_field_get(Expr::make_var("p"), "first")});
        qm.functions.push_back(std::move(fn));
        const std::string qsexpr = encode_sexpr(qm);
        CHECK(qsexpr.find("(type_app d::Pair i64 u32)") != std::string::npos);
        const auto qdec = decode_sexpr(qsexpr);
        CHECK(qdec.ok && qdec.value == qm);
        const auto qjson = decode_json(encode_json(qm));
        CHECK(qjson.ok && qjson.value == qm);
        const auto ql3_enc = encode_lite3(qm);
        CHECK(ql3_enc.ok);
        const auto ql3 = decode_lite3(ql3_enc.value);
        CHECK(ql3.ok && ql3.value == qm);
    }

    // Raw generic module reaching TypeChecker directly MUST fail closed with UnspecializedGeneric!
    {
        const auto raw_tc = TelosTypeChecker{}.check(mod);
        CHECK(!raw_tc.ok);
        CHECK(has_diag_code(raw_tc.diagnostics, "UnspecializedGeneric"));
    }

    // Positive Monomorphization -> concrete IR passes TypeChecker & BorrowChecker!
    {
        const auto mono = TelosMonomorphizer::monomorphize(mod);
        CHECK(mono.ok);
        CHECK(!uses_v6_features(mono.module));
        // Concrete structs: Pair__i32__i64, Pair__S14_Pair__i32__i64__bool, Pair__i64__u32, Pair__u32__i64
        CHECK(mono.module.structs.size() == 4);
        // Concrete functions: fn:main, fn:clamp_t__i32, fn:clamp_t__i64, fn:swap_pair__i64__u32
        CHECK(mono.module.functions.size() == 4);
        const auto tc = TelosTypeChecker{}.check(mono.module);
        CHECK(tc.ok);
        const auto bc = TelosBorrowChecker{}.check(mono.module);
        CHECK(bc.ok);
    }

    // Monomorphic recursive generic function terminates cleanly!
    {
        TelosModule rec_mod;
        rec_mod.ir_version = 6;
        rec_mod.module_name = "mono_rec";
        FuncDecl countdown;
        countdown.id = "fn:countdown";
        countdown.name = "countdown";
        countdown.type_params = {"T"};
        countdown.params = {ParamDecl{"n", TelosType::make_type_param("T")}};
        countdown.ret_type = TelosType::make_type_param("T");
        countdown.body.push_back(Stmt::If{
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"),
                              Expr::make_cast(TelosType::make_type_param("T"), Expr::make_i32(0))),
            {Stmt::Return{Expr::make_var("n")}},
            {Stmt::Return{Expr::make_call(
                "fn:countdown",
                {Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"),
                                   Expr::make_cast(TelosType::make_type_param("T"), Expr::make_i32(1)))},
                {TelosType::make_type_param("T")})}},
        });
        rec_mod.functions.push_back(std::move(countdown));
        FuncDecl entry;
        entry.id = "fn:main";
        entry.name = "main";
        entry.export_c = true;
        entry.visibility = Visibility::Public;
        entry.ret_type = TelosType{TypeKind::I64};
        entry.body.push_back(Stmt::Return{
            Expr::make_call("fn:countdown", {Expr::make_i64(5)}, {TelosType{TypeKind::I64}})});
        rec_mod.functions.push_back(std::move(entry));

        const auto mono = TelosMonomorphizer::monomorphize(rec_mod);
        CHECK(mono.ok);
        CHECK(TelosTypeChecker{}.check(mono.module).ok);
    }

    // Negative 1: ir_version < 6 rejected
    {
        TelosModule bad = mod;
        bad.ir_version = 5;
        const auto mono = TelosMonomorphizer::monomorphize(bad);
        CHECK(!mono.ok);
        CHECK(has_diag_code(mono.diagnostics, "InvalidIrVersion"));
    }

    // Negative 2: export_c == true on generic function -> GenericExportCNotAllowed
    {
        TelosModule bad = mod;
        bad.functions[0].export_c = true;
        const auto mono = TelosMonomorphizer::monomorphize(bad);
        CHECK(!mono.ok);
        CHECK(has_diag_code(mono.diagnostics, "GenericExportCNotAllowed"));
    }

    // Negative 3: TypeArgCountMismatch (wrong arity on call, struct_init, type_app, non-generic call)
    {
        TelosModule bad = mod;
        // Pass 2 type_args to 1-param clamp_t
        auto& main_let = std::get<Stmt::Let>(bad.functions[2].body[2].node);
        std::get<Expr::Call>(main_let.init->node).type_args.push_back(TelosType{TypeKind::I64});
        const auto mono = TelosMonomorphizer::monomorphize(bad);
        CHECK(!mono.ok);
        CHECK(has_diag_code(mono.diagnostics, "TypeArgCountMismatch"));
    }
    {
        TelosModule bad = mod;
        // Omit type_args on generic call
        auto& main_let = std::get<Stmt::Let>(bad.functions[2].body[2].node);
        std::get<Expr::Call>(main_let.init->node).type_args.clear();
        const auto mono = TelosMonomorphizer::monomorphize(bad);
        CHECK(!mono.ok);
        CHECK(has_diag_code(mono.diagnostics, "TypeArgCountMismatch"));
    }
    {
        TelosModule bad = mod;
        // Wrong arity on Pair TypeApp
        bad.functions[2].body[0] = Stmt::Let{
            "bad_p",
            TelosType::make_type_app("Pair", {TelosType{TypeKind::I32}}),
            std::nullopt,
        };
        const auto mono = TelosMonomorphizer::monomorphize(bad);
        CHECK(!mono.ok);
        CHECK(has_diag_code(mono.diagnostics, "TypeArgCountMismatch"));
    }

    // Negative 4: UnknownTypeParam
    {
        TelosModule bad;
        bad.ir_version = 6;
        bad.module_name = "bad_tp";
        FuncDecl fn;
        fn.id = "fn:f";
        fn.name = "f";
        fn.params = {ParamDecl{"x", TelosType::make_type_param("UndeclaredT")}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
        bad.functions.push_back(std::move(fn));
        const auto mono = TelosMonomorphizer::monomorphize(bad);
        CHECK(!mono.ok);
        CHECK(has_diag_code(mono.diagnostics, "UnknownTypeParam"));
    }

    // Negative 5: InvalidTypeParam (duplicate, primitive name, invalid ident)
    {
        TelosModule bad;
        bad.ir_version = 6;
        bad.module_name = "bad_tparam";
        StructDecl s;
        s.name = "Dup";
        s.type_params = {"T", "T"};
        s.fields = {FieldDecl{"a", TelosType::make_type_param("T")}};
        bad.structs.push_back(std::move(s));
        const auto mono = TelosMonomorphizer::monomorphize(bad);
        CHECK(!mono.ok);
        CHECK(has_diag_code(mono.diagnostics, "InvalidTypeParam"));
    }
    {
        TelosModule bad;
        bad.ir_version = 6;
        bad.module_name = "bad_tparam_prim";
        StructDecl s;
        s.name = "PrimName";
        s.type_params = {"i64"};
        s.fields = {FieldDecl{"a", TelosType::make_type_param("i64")}};
        bad.structs.push_back(std::move(s));
        const auto mono = TelosMonomorphizer::monomorphize(bad);
        CHECK(!mono.ok);
        CHECK(has_diag_code(mono.diagnostics, "InvalidTypeParam"));
    }

    // Negative 6: Polymorphic recursion -> MonomorphizationCycle
    {
        TelosModule cyc;
        cyc.ir_version = 6;
        cyc.module_name = "poly_rec_cycle";
        StructDecl pair;
        pair.name = "Pair";
        pair.type_params = {"T", "U"};
        pair.fields = {
            FieldDecl{"a", TelosType::make_type_param("T")},
            FieldDecl{"b", TelosType::make_type_param("U")},
        };
        cyc.structs.push_back(std::move(pair));

        FuncDecl prec;
        prec.id = "fn:blowup";
        prec.name = "blowup";
        prec.type_params = {"T"};
        prec.params = {ParamDecl{"x", TelosType::make_type_param("T")}};
        prec.ret_type = TelosType{TypeKind::I32};
        const TelosType ptt = TelosType::make_type_app(
            "Pair", {TelosType::make_type_param("T"), TelosType::make_type_param("T")});
        prec.body.push_back(Stmt::Let{
            "p",
            ptt,
            Expr::make_struct_init(
                "Pair",
                {Expr::make_var("x"), Expr::make_var("x")},
                {TelosType::make_type_param("T"), TelosType::make_type_param("T")}),
        });
        prec.body.push_back(Stmt::Return{
            Expr::make_call("fn:blowup", {Expr::make_var("p")}, {ptt}),
        });
        cyc.functions.push_back(std::move(prec));

        FuncDecl entry;
        entry.id = "fn:main";
        entry.name = "main";
        entry.export_c = true;
        entry.visibility = Visibility::Public;
        entry.ret_type = TelosType{TypeKind::I32};
        entry.body.push_back(Stmt::Return{
            Expr::make_call("fn:blowup", {Expr::make_i32(1)}, {TelosType{TypeKind::I32}})});
        cyc.functions.push_back(std::move(entry));

        const auto mono = TelosMonomorphizer::monomorphize(cyc);
        CHECK(!mono.ok);
        CHECK(has_diag_code(mono.diagnostics, "MonomorphizationCycle"));
    }

    // Negative 7: hand-written declarations can no longer forge specialization names:
    // the old `Pair__i32__i64` spelling is now an ordinary distinct struct, and any identifier using
    // the reserved `__tg` prefix is rejected (ReservedIdentifier).
    {
        TelosModule col;
        col.ir_version = 6;
        col.module_name = "mono_col";
        StructDecl gen_pair;
        gen_pair.name = "Pair";
        gen_pair.type_params = {"T", "U"};
        gen_pair.fields = {
            FieldDecl{"a", TelosType::make_type_param("T")},
            FieldDecl{"b", TelosType::make_type_param("U")},
        };
        col.structs.push_back(std::move(gen_pair));
        StructDecl colliding;
        colliding.name = "Pair__i32__i64";
        colliding.fields = {FieldDecl{"z", TelosType{TypeKind::I32}}};
        col.structs.push_back(std::move(colliding));
        FuncDecl entry;
        entry.id = "fn:main";
        entry.name = "main";
        entry.export_c = true;
        entry.visibility = Visibility::Public;
        entry.ret_type = TelosType{TypeKind::I32};
        entry.body.push_back(Stmt::Let{
            "p",
            TelosType::make_type_app("Pair", {TelosType{TypeKind::I32}, TelosType{TypeKind::I64}}),
            Expr::make_struct_init(
                "Pair", {Expr::make_i32(1), Expr::make_i64(2)},
                {TelosType{TypeKind::I32}, TelosType{TypeKind::I64}}),
        });
        entry.body.push_back(Stmt::Return{Expr::make_field_get(Expr::make_var("p"), "a")});
        col.functions.push_back(std::move(entry));
        const auto mono = TelosMonomorphizer::monomorphize(col);
        CHECK(mono.ok);
        CHECK(mono.module.structs.size() == 2);

        TelosModule forged = col;
        forged.structs[1].name = "__tgS8_mono__col4_Pair2_i32_i64";
        const auto mono_forged = TelosMonomorphizer::monomorphize(forged);
        CHECK(!mono_forged.ok);
        CHECK(has_diag_code(mono_forged.diagnostics, "ReservedIdentifier"));
    }
}

// Monomorphize `app` against a single dependency `lib` (template = original, available = concrete).
telos::MonomorphizeOutcome mono_app_against_lib(const telos::TelosModule& lib,
                                                const telos::TelosModule& app,
                                                bool* imports_ok = nullptr) {
    using namespace telos;
    const auto lib_mono = TelosMonomorphizer::monomorphize(lib);
    CHECK(lib_mono.ok);
    std::unordered_map<std::string, const TelosModule*> avail{{lib.module_name, &lib_mono.module}};
    std::unordered_map<std::string, const TelosModule*> tmpl{{lib.module_name, &lib}};
    const auto imp = build_imported_symbol_table(app, avail, &tmpl);
    if (imports_ok != nullptr) {
        *imports_ok = imp.ok;
    }
    return TelosMonomorphizer::monomorphize(app, &imp.table);
}

const telos::FuncDecl* find_fn_by_prefix(const telos::TelosModule& m, std::string_view prefix) {
    for (const auto& fn : m.functions) {
        if (fn.id.starts_with(prefix)) {
            return &fn;
        }
    }
    return nullptr;
}

void test_v6_review_owner_scoped_generics_and_limits() {
    using namespace telos;

    // C1: bare names inside an imported template resolve in the OWNER module, never the importer.
    {
        const auto lib = decode_sexpr(R"sexpr((module "lib"
  (global "g:cnt" "cnt" (vis public) (atomic i64) (i64 5))
  (global "g:secret" "secret" (vis private) (atomic i64) (i64 9))
  (fn "fn:helper" (name "helper") (export_c false) (vis private) (params) (ret i64) (effects pure)
    (body (ret (i64 1))))
  (fn "fn:pub_helper" (name "pub_helper") (export_c false) (vis public) (params) (ret i64) (effects pure)
    (body (ret (i64 1))))
  (fn "fn:f_priv" (name "f_priv") (export_c false) (vis public) (type_params T) (params (x (type_param T)))
    (ret i64) (effects pure) (body (ret (call "fn:helper"))))
  (fn "fn:f_pub" (name "f_pub") (export_c false) (vis public) (type_params T) (params (x (type_param T)))
    (ret i64) (effects pure) (body (ret (call "fn:pub_helper"))))
  (fn "fn:g_pub" (name "g_pub") (export_c false) (vis public) (type_params T) (params (x (type_param T)))
    (ret i64) (effects lock) (body (ret (atomic_load acquire (var cnt)))))
  (fn "fn:g_priv" (name "g_priv") (export_c false) (vis public) (type_params T) (params (x (type_param T)))
    (ret i64) (effects lock) (body (ret (atomic_load acquire (var secret)))))
  (fn "fn:g_local" (name "g_local") (export_c false) (vis public) (type_params T) (params (cnt (type_param T)))
    (ret (type_param T)) (effects pure) (body (ret (var cnt)))))
)sexpr");
        CHECK(lib.ok);
        const auto make_app = [](const std::string& callee) {
            return decode_sexpr(R"sexpr((module "app"
  (import "lib")
  (global "g:cnt" "cnt" (vis private) (atomic i64) (i64 77))
  (global "g:secret" "secret" (vis private) (atomic i64) (i64 78))
  (fn "fn:helper" (name "helper") (export_c false) (vis private) (params) (ret i64) (effects pure)
    (body (ret (i64 2))))
  (fn "fn:main" (name "main") (export_c true) (vis public) (params) (ret i64) (effects lock)
    (body (ret (call ")sexpr" + callee + R"sexpr(" (type_args i64) (i64 0))))))
)sexpr");
        };
        if (lib.ok) {
            // Private helper of owner -> fail closed (never binds to app's own fn:helper).
            {
                const auto app = make_app("lib::fn:f_priv");
                CHECK(app.ok);
                const auto mono = mono_app_against_lib(lib.value, app.value);
                CHECK(!mono.ok);
                CHECK(has_diag_code(mono.diagnostics, "GenericBodyReferencesPrivateSymbol"));
            }
            // Public helper of owner -> qualified with root alias of the owner.
            {
                const auto app = make_app("lib::fn:f_pub");
                const auto mono = mono_app_against_lib(lib.value, app.value);
                CHECK(mono.ok);
                const auto* spec = find_fn_by_prefix(mono.module, "fn:__tgF");
                CHECK(spec != nullptr);
                if (spec != nullptr) {
                    const auto& ret = std::get<Stmt::Return>(spec->body[0].node);
                    CHECK(std::get<Expr::Call>(ret.value->node).callee_id == "lib::fn:pub_helper");
                }
            }
            // Bare global reference: public owner global -> `lib::cnt` (never app's `cnt`).
            {
                const auto app = make_app("lib::fn:g_pub");
                const auto mono = mono_app_against_lib(lib.value, app.value);
                CHECK(mono.ok);
                const auto* spec = find_fn_by_prefix(mono.module, "fn:__tgF");
                CHECK(spec != nullptr);
                if (spec != nullptr) {
                    const auto& ret = std::get<Stmt::Return>(spec->body[0].node);
                    const auto& load = std::get<Expr::AtomicLoad>(ret.value->node);
                    CHECK(std::get<Expr::Var>(load.target->node).name == "lib::cnt");
                }
            }
            // Private owner global -> fail closed.
            {
                const auto app = make_app("lib::fn:g_priv");
                const auto mono = mono_app_against_lib(lib.value, app.value);
                CHECK(!mono.ok);
                CHECK(has_diag_code(mono.diagnostics, "GenericBodyReferencesPrivateSymbol"));
            }
            // A local binder shadowing an owner global name stays a local reference.
            {
                const auto app = make_app("lib::fn:g_local");
                const auto mono = mono_app_against_lib(lib.value, app.value);
                CHECK(mono.ok);
                const auto* spec = find_fn_by_prefix(mono.module, "fn:__tgF");
                CHECK(spec != nullptr);
                if (spec != nullptr) {
                    const auto& ret = std::get<Stmt::Return>(spec->body[0].node);
                    CHECK(std::get<Expr::Var>(ret.value->node).name == "cnt");
                }
            }
        }
    }

    // C1 / I4: transitive A -> B -> C where A does not import C fails closed (never emits `c::x`).
    {
        const auto c = decode_sexpr(R"sexpr((module "c"
  (fn "fn:base" (name "base") (export_c false) (vis public) (params) (ret i64) (effects pure)
    (body (ret (i64 3)))))
)sexpr");
        const auto b = decode_sexpr(R"sexpr((module "b"
  (import "c" (as "cc"))
  (fn "fn:f" (name "f") (export_c false) (vis public) (type_params T) (params (x (type_param T)))
    (ret i64) (effects pure) (body (ret (call "cc::fn:base")))))
)sexpr");
        const auto a = decode_sexpr(R"sexpr((module "a"
  (import "b")
  (fn "fn:main" (name "main") (export_c true) (vis public) (params) (ret i64) (effects pure)
    (body (ret (call "b::fn:f" (type_args i64) (i64 0))))))
)sexpr");
        CHECK(c.ok && b.ok && a.ok);
        if (c.ok && b.ok && a.ok) {
            const auto c_m = TelosMonomorphizer::monomorphize(c.value);
            std::unordered_map<std::string, const TelosModule*> b_avail{{"c", &c_m.module}};
            const auto b_imp = build_imported_symbol_table(b.value, b_avail);
            const auto b_m = TelosMonomorphizer::monomorphize(b.value, &b_imp.table);
            CHECK(b_m.ok);
            std::unordered_map<std::string, const TelosModule*> a_avail{{"c", &c_m.module}, {"b", &b_m.module}};
            std::unordered_map<std::string, const TelosModule*> a_tmpl{{"c", &c.value}, {"b", &b.value}};
            const auto a_imp = build_imported_symbol_table(a.value, a_avail, &a_tmpl);
            CHECK(a_imp.ok);
            const auto a_m = TelosMonomorphizer::monomorphize(a.value, &a_imp.table);
            CHECK(!a_m.ok);
            CHECK(has_diag_code(a_m.diagnostics, "GenericBodyReferencesUnreachableSymbol"));

            // Once A imports C (under any alias), the reference is re-qualified with A's alias.
            TelosModule a2 = a.value;
            a2.imports.push_back(ImportDecl{"c", "zz", {}});
            const auto a2_imp = build_imported_symbol_table(a2, a_avail, &a_tmpl);
            CHECK(a2_imp.ok);
            const auto a2_m = TelosMonomorphizer::monomorphize(a2, &a2_imp.table);
            CHECK(a2_m.ok);
            const auto* spec = find_fn_by_prefix(a2_m.module, "fn:__tgF");
            CHECK(spec != nullptr);
            if (spec != nullptr) {
                const auto& ret = std::get<Stmt::Return>(spec->body[0].node);
                CHECK(std::get<Expr::Call>(ret.value->node).callee_id == "zz::fn:base");
            }
        }
    }

    // C2: canonical owner-scoped type identities for specialization reuse.
    {
        const auto lib = decode_sexpr(R"sexpr((module "lib"
  (struct "Point" (vis public) (field x i64))
  (struct "Pair" (vis public) (type_params T) (field a (type_param T)) (field b (type_param T)))
  (fn "fn:use_pair" (name "use_pair") (export_c false) (vis public)
    (params (p (type_app Pair (struct "Point")))) (ret i64) (effects pure)
    (body (ret (field (field (var p) a) x)))))
)sexpr");
        const auto app = decode_sexpr(R"sexpr((module "app"
  (import "lib")
  (struct "Point" (vis public) (field x i64))
  (fn "fn:main" (name "main") (export_c true) (vis public) (params) (ret i64) (effects pure)
    (body
      (let mine (type_app lib::Pair (struct "Point"))
        (struct_init "lib::Pair" (type_args (struct "Point"))
          (struct_init "Point" (i64 1)) (struct_init "Point" (i64 2))))
      (let theirs (type_app lib::Pair (struct "lib::Point"))
        (struct_init "lib::Pair" (type_args (struct "lib::Point"))
          (struct_init "lib::Point" (i64 3)) (struct_init "lib::Point" (i64 4))))
      (ret (add (field (field (var mine) a) x) (call "lib::fn:use_pair" (var theirs)))))))
)sexpr");
        CHECK(lib.ok && app.ok);
        if (lib.ok && app.ok) {
            const auto mono = mono_app_against_lib(lib.value, app.value);
            CHECK(mono.ok);
            const auto& body = mono.module.functions[0].body;
            const auto& mine = std::get<Stmt::Let>(body[0].node);
            const auto& theirs = std::get<Stmt::Let>(body[1].node);
            // lib::Pair<lib::Point> reuses lib's own specialization; lib::Pair<app::Point> does not.
            CHECK(theirs.type.name.starts_with("lib::__tgS"));
            CHECK(!mine.type.name.starts_with("lib::"));
            CHECK(mine.type.name.starts_with("__tgS"));
            CHECK(mine.type.name != theirs.type.name.substr(5));
        }
    }

    // I3 / M3: injective specialization names (fn:a<i32,i64> vs fn:a__i32<i64>).
    {
        const auto m = decode_sexpr(R"sexpr((module "inj"
  (fn "fn:a" (name "a") (export_c false) (vis private) (type_params T U)
    (params (x (type_param T)) (y (type_param U))) (ret i64) (effects pure) (body (ret (i64 1))))
  (fn "fn:a__i32" (name "a__i32") (export_c false) (vis private) (type_params U)
    (params (y (type_param U))) (ret i64) (effects pure) (body (ret (i64 2))))
  (fn "fn:main" (name "main") (export_c true) (vis public) (params) (ret i64) (effects pure)
    (body (ret (add (call "fn:a" (type_args i32 i64) (i32 0) (i64 0))
                    (call "fn:a__i32" (type_args i64) (i64 0)))))))
)sexpr");
        CHECK(m.ok);
        if (m.ok) {
            const auto mono = TelosMonomorphizer::monomorphize(m.value);
            CHECK(mono.ok);
            CHECK(mono.module.functions.size() == 3);
            if (mono.module.functions.size() == 3) {
                CHECK(mono.module.functions[1].id != mono.module.functions[2].id);
                CHECK(mono.module.functions[1].name != mono.module.functions[2].name);
            }
            CHECK(TelosTypeChecker{}.check(mono.module).ok);
        }
    }

    // I1: 4-ary nested TypeApp blow-up is bounded -> MonomorphizationLimitExceeded, quickly.
    {
        const auto m = decode_sexpr(R"sexpr((module "blow4"
  (struct "P" (type_params A B C D) (field a (type_param A)) (field b (type_param B))
    (field c (type_param C)) (field d (type_param D)))
  (struct "S" (type_params T) (field f (box (type_app S (type_app P (type_param T) (type_param T) (type_param T) (type_param T))))))
  (fn "fn:f" (name "f") (export_c false) (vis private) (type_params T) (params) (ret i32) (effects pure)
    (body (ret (call "fn:f" (type_args (type_app P (type_param T) (type_param T) (type_param T) (type_param T)))))))
  (fn "fn:main" (name "main") (export_c true) (vis public) (params) (ret i32) (effects pure)
    (body (ret (call "fn:f" (type_args i64))))))
)sexpr");
        CHECK(m.ok);
        if (m.ok) {
            const auto t0 = std::chrono::steady_clock::now();
            const auto mono = TelosMonomorphizer::monomorphize(m.value);
            const auto elapsed = std::chrono::steady_clock::now() - t0;
            CHECK(!mono.ok);
            CHECK(has_diag_code(mono.diagnostics, "MonomorphizationLimitExceeded"));
            CHECK(elapsed < std::chrono::seconds(5));

            TelosModule s_only = m.value;
            s_only.functions[1].body = {Stmt::Let{"s", TelosType::make_type_app("S", {TelosType{TypeKind::I64}}),
                                                  std::nullopt},
                                        Stmt::Return{Expr::make_i32(0)}};
            const auto t1 = std::chrono::steady_clock::now();
            const auto mono_s = TelosMonomorphizer::monomorphize(s_only);
            CHECK(!mono_s.ok);
            CHECK(has_diag_code(mono_s.diagnostics, "MonomorphizationLimitExceeded"));
            CHECK(std::chrono::steady_clock::now() - t1 < std::chrono::seconds(5));
        }
    }

    // I2: deep-type substitution never truncates -> explicit MonomorphizationDepthExceeded.
    {
        TelosType deep_i32{TypeKind::I32};
        TelosType deep_i64{TypeKind::I64};
        for (uint32_t i = 0; i < kMaxTypeDepth; ++i) {
            deep_i32 = TelosType::make_box(std::move(deep_i32));
            deep_i64 = TelosType::make_box(std::move(deep_i64));
        }
        TelosModule m;
        m.ir_version = 6;
        m.module_name = "deep";
        FuncDecl g;
        g.id = "fn:g";
        g.name = "g";
        g.type_params = {"U"};
        g.ret_type = TelosType{TypeKind::I32};
        g.body.push_back(Stmt::Return{Expr::make_i32(0)});
        m.functions.push_back(std::move(g));
        FuncDecl f;
        f.id = "fn:f";
        f.name = "f";
        f.type_params = {"T"};
        f.ret_type = TelosType{TypeKind::I32};
        f.body.push_back(Stmt::Return{Expr::make_call(
            "fn:g", {}, {TelosType::make_box(TelosType::make_type_param("T"))})});
        m.functions.push_back(std::move(f));
        FuncDecl entry;
        entry.id = "fn:main";
        entry.name = "main";
        entry.export_c = true;
        entry.visibility = Visibility::Public;
        entry.ret_type = TelosType{TypeKind::I32};
        entry.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add, Expr::make_call("fn:f", {}, {deep_i32}),
            Expr::make_call("fn:f", {}, {deep_i64}))});
        m.functions.push_back(std::move(entry));
        const auto mono = TelosMonomorphizer::monomorphize(m);
        CHECK(!mono.ok);
        CHECK(has_diag_code(mono.diagnostics, "MonomorphizationDepthExceeded"));
    }

    // M2: dedicated diagnostics for generic test/spawn targets.
    {
        const auto m = decode_sexpr(R"sexpr((module "m2codes"
  (fn "fn:id" (name "id") (export_c false) (vis private) (type_params T) (params (x (type_param T)))
    (ret (type_param T)) (effects pure) (body (ret (var x))))
  (test "test:bad" (target "fn:id") (args (i64 1)) (expect (i64 1))))
)sexpr");
        CHECK(m.ok);
        if (m.ok) {
            const auto mono = TelosMonomorphizer::monomorphize(m.value);
            CHECK(!mono.ok);
            CHECK(has_diag_code(mono.diagnostics, "GenericTestTarget"));
            TelosModule sp = m.value;
            sp.tests.clear();
            FuncDecl runner;
            runner.id = "fn:runner";
            runner.name = "runner";
            runner.ret_type = TelosType{TypeKind::I32};
            runner.body.push_back(Stmt::ExprStmt{Expr::make_spawn("fn:id", {Expr::make_i64(1)})});
            runner.body.push_back(Stmt::Return{Expr::make_i32(0)});
            sp.functions.push_back(std::move(runner));
            const auto mono_sp = TelosMonomorphizer::monomorphize(sp);
            CHECK(!mono_sp.ok);
            CHECK(has_diag_code(mono_sp.diagnostics, "GenericSpawnTarget"));
        }
    }

    // M6: JSON codec bounds nested type_app depth; ir_version < 6 generics rejected by the verifier
    // pipeline stages (monomorphizer + TypeChecker UnspecializedGeneric guard).
    {
        std::string deep = "\"i64\"";
        for (int i = 0; i < 20; ++i) {
            deep = R"({"kind":"type_app","name":"Pair","type_args":[)" + deep + "]}";
        }
        const std::string json = R"({"ir_version":6,"module_name":"deepjson","functions":[{"id":"fn:f","name":"f","export_c":false,"params":[{"name":"x","type":)" +
                                 deep + R"(}],"ret_type":"i32","effects":[],"body":[]}]})";
        const auto dec = decode_json(json);
        CHECK(!dec.ok);
        CHECK(has_diag_code(dec.diagnostics, "DepthLimitExceeded"));

        const auto v5 = decode_sexpr(R"sexpr((module "v5gen" (ir_version 5)
  (fn "fn:id" (name "id") (export_c false) (vis private) (type_params T) (params (x (type_param T)))
    (ret (type_param T)) (effects pure) (body (ret (var x))))))sexpr");
        if (v5.ok) {
            CHECK(v5.value.ir_version == 5);
            const auto mono = TelosMonomorphizer::monomorphize(v5.value);
            CHECK(!mono.ok && has_diag_code(mono.diagnostics, "InvalidIrVersion"));
            const auto tc = TelosTypeChecker{}.check(v5.value);
            CHECK(!tc.ok && has_diag_code(tc.diagnostics, "UnspecializedGeneric"));
        }
    }
}

void test_v8_ir_tri_format_bijection() {
    using namespace telos;
    const std::string src = R"lisp(
(module "v8_roundtrip"
  (ir_version 8)
  (struct "VTable" (vis public)
    (field cb (fn_ptr (params i64 i64) (ret i64) (effects pure))))
  (fn "fn:add" (name "add") (export_c false) (vis public)
    (params (a i64) (b i64))
    (ret i64)
    (effects pure)
    (body (ret (add (var a) (var b)))))
  (fn "fn:demo" (name "demo") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects read_mem write_mem alloc lock io)
    (body
      (let fp (fn_ptr (params i64 i64) (ret i64) (effects pure)) (fn_addr "fn:add"))
      (let nf (fn_ptr (params i64 i64) (ret i64) (effects pure))
        (fn_ptr_null (fn_ptr (params i64 i64) (ret i64) (effects pure))))
      (let is_n bool (fn_ptr_is_null (var nf)))
      (let sum i64 (call_indirect (var fp) (i64 20) (i64 22)))
      (let cv condvar (condvar_new))
      (let mtx (mutex i64) (mutex_new i64 (var sum)))
      (let rw (rwlock i64) (rwlock_new i64 (i64 7)))
      (let a (arc i64) (arc_new i64 (i64 99)))
      (let a2 (arc i64) (arc_clone (var a)))
      (let sc i64 (arc_strong_count (var a)))
      (let r (ref i64) (arc_deref (var a2)))
      (let t0 i64 (clock_monotonic_ns))
      (let t1 i64 (clock_realtime_ns))
      (with_lock (var mtx) g
        (condvar_wait (var cv) (var mtx))
        (let woken bool (condvar_wait_timeout (var cv) (var mtx) (i64 1000)))
        (if (or (var is_n) (var woken)) (then) (else)))
      (condvar_notify_one (var cv))
      (condvar_notify_all (var cv))
      (with_read_lock (var rw) rg
        (let rv i64 (deref (var rg)))
        (if (gt (var rv) (i64 0)) (then) (else)))
      (with_write_lock (var rw) wg
        (deref_set wg (i64 11)))
      (ret (add (add (var sc) (deref (var r))) (sub (var t1) (var t0))))))
)
)lisp";

    const auto d_s = decode_sexpr(src);
    CHECK(d_s.ok);
    CHECK(d_s.value.ir_version == 8);
    CHECK(uses_v8_features(d_s.value));

    const std::string re_sexpr = encode_sexpr(d_s.value);
    const auto d_s2 = decode_sexpr(re_sexpr);
    CHECK(d_s2.ok);
    CHECK(d_s2.value == d_s.value);

    const std::string j = encode_json(d_s.value);
    const auto d_j = decode_json(j);
    CHECK(d_j.ok);
    CHECK(d_j.value == d_s.value);

    const auto l3 = encode_lite3(d_s.value);
    CHECK(l3.ok);
    const auto d_l3 = decode_lite3(l3.value);
    CHECK(d_l3.ok);
    CHECK(d_l3.value == d_s.value);
}

void test_v12_struct_refinement_invariants() {
    using namespace telos;

    auto has_diag = [](const std::vector<dendron::synth::RepairDiagnostic>& diags,
                       std::string_view code,
                       std::string_view path = {}) {
        for (const auto& d : diags) {
            if (d.code == code && (path.empty() || d.json_path == path)) {
                return true;
            }
        }
        return false;
    };

    // 1. Bijective S-expr <-> JSON <-> Lite3 round-trip of ir_version 12 struct with (invariant ...)
    {
        const std::string src = R"lisp(
(module "v12_refinements"
  (struct "Range" (vis public)
    (field lo i64)
    (field hi i64)
    (invariant (gte (var lo) (i64 0)) (lte (var lo) (var hi))))
  (struct "MultiClause" (vis private)
    (field n i32)
    (invariant (gt (var n) (i32 0)))
    (invariant (lt (var n) (i32 100))))
)
)lisp";

        const auto d_s = decode_sexpr(src);
        CHECK(d_s.ok);
        CHECK(d_s.value.ir_version == 12);
        CHECK(uses_v12_features(d_s.value));
        CHECK(d_s.value.structs.size() == 2);
        if (d_s.value.structs.size() == 2) {
            CHECK(d_s.value.structs[0].invariants.size() == 2);
            CHECK(d_s.value.structs[1].invariants.size() == 2);
        }

        // S-expr round-trip
        const std::string re_sexpr = encode_sexpr(d_s.value);
        CHECK(re_sexpr.find("(invariant ") != std::string::npos);
        const auto d_s2 = decode_sexpr(re_sexpr);
        CHECK(d_s2.ok);
        CHECK(d_s2.value == d_s.value);

        // JSON round-trip
        const std::string j = encode_json(d_s.value);
        CHECK(j.find("\"invariants\"") != std::string::npos);
        const auto d_j = decode_json(j);
        CHECK(d_j.ok);
        CHECK(d_j.value == d_s.value);

        // Lite3 round-trip
        const auto l3 = encode_lite3(d_s.value);
        CHECK(l3.ok);
        const auto d_l3 = decode_lite3(l3.value);
        CHECK(d_l3.ok);
        CHECK(d_l3.value == d_s.value);

        // Typechecker accepts valid ir_version 12 module
        const auto tc = TelosTypeChecker{}.check(d_s.value);
        CHECK(tc.ok);
    }

    // 2. ir_version <= 11 wire compatibility (structs without invariants serialize identically)
    {
        const std::string v11_src = R"lisp(
(module "v11_compat"
  (ir_version 11)
  (struct "Plain" (vis public) (repr c)
    (field a i32)
    (field b i64))
)
)lisp";
        const auto d_v11 = decode_sexpr(v11_src);
        CHECK(d_v11.ok);
        CHECK(d_v11.value.ir_version == 11);
        CHECK(!uses_v12_features(d_v11.value));

        const std::string sexpr_out = encode_sexpr(d_v11.value);
        CHECK(sexpr_out.find("invariant") == std::string::npos);
        const std::string json_out = encode_json(d_v11.value);
        CHECK(json_out.find("\"invariants\"") == std::string::npos);

        const auto d_j = decode_json(json_out);
        CHECK(d_j.ok);
        CHECK(d_j.value == d_v11.value);

        const auto l3 = encode_lite3(d_v11.value);
        CHECK(l3.ok);
        const auto d_l3 = decode_lite3(l3.value);
        CHECK(d_l3.ok);
        CHECK(d_l3.value == d_v11.value);
    }

    // 3. Reject struct (invariant ...) when ir_version < 12
    {
        const std::string bad_ver_src = R"lisp(
(module "v11_with_inv"
  (ir_version 11)
  (struct "Pos"
    (field x i64)
    (invariant (gt (var x) (i64 0))))
)
)lisp";
        const auto d = decode_sexpr(bad_ver_src);
        CHECK(d.ok);
        CHECK(d.value.ir_version == 11);
        const auto tc = TelosTypeChecker{}.check(d.value);
        CHECK(!tc.ok);
        CHECK(has_diag(tc.diagnostics, "InvalidIrVersion", "$.ir_version"));
    }

    // 4. Typechecker accepts valid bool invariants referencing struct fields
    //    (gte, lte, and, slice_len, vec_len, nested field, pure & read_mem helper calls)
    {
        const std::string valid_src = R"lisp(
(module "v12_valid_invs"
  (ir_version 12)
  (fn "fn:check_len" (name "check_len") (export_c false) (vis public)
    (params (s (slice u8)))
    (ret bool)
    (effects read_mem)
    (body (ret (gt (slice_len (var s)) (i64 0)))))
  (struct "Bounds" (vis public)
    (field lo i64)
    (field hi i64)
    (invariant (and (gte (var lo) (i64 0)) (lte (var lo) (var hi)))))
  (struct "Window" (vis public)
    (field bounds (struct "Bounds"))
    (field data (slice u8))
    (field items (vec i64))
    (invariant
      (and (lte (field (var bounds) hi) (slice_len (var data)))
           (gte (vec_len (var items)) (i64 0)))
      (call "fn:check_len" (var data))))
)
)lisp";
        const auto d = decode_sexpr(valid_src);
        CHECK(d.ok);
        const auto tc = TelosTypeChecker{}.check(d.value);
        CHECK(tc.ok);
    }

    // 5. Typechecker rejects non-bool invariant (TypeMismatch), unknown field (UndefinedSymbol with suggestions),
    //    and side-effecting call / alloc / IO expression (EffectViolation) inside struct invariant
    {
        const std::string bad_src = R"lisp(
(module "v12_bad_invs"
  (ir_version 12)
  (extern "extern:puts"
    (c_name "puts")
    (params (s str_z))
    (ret i32)
    (effects ffi io))
  (fn "fn:impure_check" (name "impure_check") (export_c false) (vis private)
    (params (x i64))
    (ret bool)
    (effects io)
    (body
      (expr (call "extern:puts" (str_z "side-effect")))
      (ret (gt (var x) (i64 0)))))
  (struct "BadStruct"
    (field lo i64)
    (field hi i64)
    (invariant
      (var lo)
      (gt (var hix) (i64 0))
      (call "fn:impure_check" (var lo))
      (gt (clock_monotonic_ns) (i64 0))))
)
)lisp";
        const auto d = decode_sexpr(bad_src);
        CHECK(d.ok);
        const auto tc = TelosTypeChecker{}.check(d.value);
        CHECK(!tc.ok);
        CHECK(has_diag(tc.diagnostics, "TypeMismatch", "$.structs[0].invariants[0]"));
        CHECK(has_diag(tc.diagnostics, "UndefinedSymbol", "$.structs[0].invariants[1].lhs.name"));
        CHECK(has_diag(tc.diagnostics, "EffectViolation", "$.structs[0].invariants[2]"));
        CHECK(has_diag(tc.diagnostics, "EffectViolation", "$.structs[0].invariants[3].lhs"));

        // Verify edit-distance suggestion for unknown field "hix" -> suggests "hi"
        bool found_hi_candidate = false;
        for (const auto& diag : tc.diagnostics) {
            if (diag.code == "UndefinedSymbol" &&
                diag.json_path == "$.structs[0].invariants[1].lhs.name") {
                for (const auto& c : diag.candidates) {
                    if (c == "hi") {
                        found_hi_candidate = true;
                    }
                }
            }
        }
        CHECK(found_hi_candidate);
    }

    // 6. Generic struct monomorphization preserves & substitutes invariants
    {
        const std::string gen_src = R"lisp(
(module "v12_generic_inv"
  (ir_version 12)
  (struct "NonEmptyVec" (vis public) (type_params T)
    (field items (vec (type_param T)))
    (field min_count i64)
    (invariant
      (gte (vec_len (var items)) (var min_count))
      (gt (sizeof_type (type_param T)) (u64 0))))
  (fn "fn:use_it" (name "use_it") (export_c false) (vis public)
    (params (v (type_app "NonEmptyVec" i64)))
    (ret i64)
    (effects pure)
    (body (ret (field (var v) min_count))))
)
)lisp";
        const auto d = decode_sexpr(gen_src);
        CHECK(d.ok);
        const auto mono = TelosMonomorphizer::monomorphize(d.value);
        CHECK(mono.ok);
        CHECK(mono.module.ir_version == 12);
        CHECK(mono.module.structs.size() == 1);
        if (mono.module.structs.size() == 1) {
            const auto& spec = mono.module.structs[0];
            CHECK(spec.type_params.empty());
            CHECK(spec.invariants.size() == 2);
            // Verify (type_param T) inside invariant[1] was substituted with i64
            if (spec.invariants.size() == 2) {
                const auto* bin = std::get_if<Expr::Binary>(&spec.invariants[1].node);
                CHECK(bin != nullptr);
                if (bin != nullptr && bin->lhs) {
                    const auto* sz = std::get_if<Expr::SizeofType>(&bin->lhs->node);
                    CHECK(sz != nullptr);
                    if (sz != nullptr) {
                        CHECK(sz->target_type == TelosType{TypeKind::I64});
                    }
                }
            }
        }
        const auto tc = TelosTypeChecker{}.check(mono.module);
        CHECK(tc.ok);
    }

    // 7. interface_sha256 changes when a public struct's invariants change
    {
        const std::string mod_a_src = R"lisp(
(module "iface_inv"
  (ir_version 12)
  (struct "Port" (vis public)
    (field num i32)
    (invariant (and (gte (var num) (i32 1)) (lte (var num) (i32 65535)))))
)
)lisp";
        const std::string mod_b_src = R"lisp(
(module "iface_inv"
  (ir_version 12)
  (struct "Port" (vis public)
    (field num i32)
    (invariant (and (gte (var num) (i32 1024)) (lte (var num) (i32 65535)))))
)
)lisp";
        const std::string mod_c_src = R"lisp(
(module "iface_inv"
  (ir_version 12)
  (struct "Port" (vis public)
    (field num i32))
)
)lisp";
        const auto a = decode_sexpr(mod_a_src);
        const auto b = decode_sexpr(mod_b_src);
        const auto c = decode_sexpr(mod_c_src);
        CHECK(a.ok && b.ok && c.ok);
        const std::string hash_a = compute_interface_sha256(a.value);
        const std::string hash_b = compute_interface_sha256(b.value);
        const std::string hash_c = compute_interface_sha256(c.value);
        CHECK(!hash_a.empty());
        CHECK(hash_a != hash_b);
        CHECK(hash_a != hash_c);
        CHECK(hash_b != hash_c);
    }
}

void test_v13_constant_time_and_secret_params() {
    using namespace telos;

    auto has_diag = [](const std::vector<dendron::synth::RepairDiagnostic>& diags,
                       std::string_view code,
                       std::string_view path_substr = {}) {
        for (const auto& d : diags) {
            if (d.code == code &&
                (path_substr.empty() || d.json_path.find(path_substr) != std::string::npos)) {
                return true;
            }
        }
        return false;
    };

    // (a) Bijective S-expr <-> JSON <-> Lite3 round-trip of ir_version 13 module with
    //     (constant_time true) and (a (slice u8) (secret true)) + (n i64).
    {
        const std::string src = R"lisp(
(module "v13_ct_crypto"
  (extern "extern:wipe" (c_name "wipe_mem")
    (params (buf (slice u8) (secret true)) (len i64))
    (ret void)
    (effects write_mem ffi))
  (fn "fn:ct_eq" (name "ct_eq") (export_c false) (constant_time true) (vis public)
    (params (a (slice u8) (secret true)) (n i64))
    (ret bool)
    (effects read_mem)
    (body
      (ret (eq (slice_len (var a)) (var n)))))
  (fn "fn:plain" (name "plain") (export_c false) (constant_time false)
    (params (x i64 (secret false)))
    (ret i64)
    (effects pure)
    (body
      (ret (var x))))
)
)lisp";
        const auto d_s = decode_sexpr(src);
        CHECK(d_s.ok);
        CHECK(d_s.value.ir_version == 13);
        CHECK(uses_v13_features(d_s.value));
        CHECK(d_s.value.externs.size() == 1);
        if (d_s.value.externs.size() == 1 && d_s.value.externs[0].params.size() == 2) {
            CHECK(d_s.value.externs[0].params[0].secret == true);
            CHECK(d_s.value.externs[0].params[1].secret == false);
        }
        CHECK(d_s.value.functions.size() == 2);
        if (d_s.value.functions.size() == 2) {
            CHECK(d_s.value.functions[0].constant_time == true);
            CHECK(d_s.value.functions[0].params.size() == 2);
            if (d_s.value.functions[0].params.size() == 2) {
                CHECK(d_s.value.functions[0].params[0].secret == true);
                CHECK(d_s.value.functions[0].params[1].secret == false);
            }
            CHECK(d_s.value.functions[1].constant_time == false);
            CHECK(d_s.value.functions[1].params.size() == 1);
            if (d_s.value.functions[1].params.size() == 1) {
                CHECK(d_s.value.functions[1].params[0].secret == false);
            }
        }

        // S-expr round-trip
        const std::string re_sexpr = encode_sexpr(d_s.value);
        CHECK(re_sexpr.find("(constant_time true)") != std::string::npos);
        CHECK(re_sexpr.find("(constant_time false)") == std::string::npos);
        CHECK(re_sexpr.find("(a (slice u8) (secret true))") != std::string::npos);
        CHECK(re_sexpr.find("(n i64)") != std::string::npos);
        CHECK(re_sexpr.find("(secret false)") == std::string::npos);
        const auto d_s2 = decode_sexpr(re_sexpr);
        CHECK(d_s2.ok);
        CHECK(d_s2.value == d_s.value);

        // JSON round-trip
        const std::string j = encode_json(d_s.value);
        CHECK(j.find("\"constant_time\":true") != std::string::npos);
        CHECK(j.find("\"secret\":true") != std::string::npos);
        const auto d_j = decode_json(j);
        CHECK(d_j.ok);
        CHECK(d_j.value == d_s.value);

        // Lite3 round-trip
        const auto l3 = encode_lite3(d_s.value);
        CHECK(l3.ok);
        const auto d_l3 = decode_lite3(l3.value);
        CHECK(d_l3.ok);
        CHECK(d_l3.value == d_s.value);

        // Typechecker accepts valid ir_version 13 module
        const auto tc = TelosTypeChecker{}.check(d_s.value);
        CHECK(tc.ok);

        // ImportedFuncView propagates constant_time and param.secret
        const std::string consumer_src = R"lisp(
(module "consumer"
  (ir_version 13)
  (import "v13_ct_crypto" (as "crypto"))
  (fn "fn:main" (name "main") (export_c false)
    (params)
    (ret i32)
    (effects pure)
    (body (ret (i32 0))))
)
)lisp";
        const auto d_cons = decode_sexpr(consumer_src);
        CHECK(d_cons.ok);
        std::unordered_map<std::string, const TelosModule*> avail;
        avail.emplace(d_s.value.module_name, &d_s.value);
        const auto imp_res = build_imported_symbol_table(d_cons.value, avail);
        CHECK(imp_res.ok);
        const auto* fv = imp_res.table.find_func("crypto::fn:ct_eq");
        CHECK(fv != nullptr);
        if (fv != nullptr) {
            CHECK(fv->constant_time == true);
            CHECK(fv->params.size() == 2);
            if (fv->params.size() == 2) {
                CHECK(fv->params[0].secret == true);
                CHECK(fv->params[1].secret == false);
            }
        }
    }

    // (b) ir_version 12 module setting constant_time = true or param.secret = true
    //     is rejected by TelosTypeChecker with IrVersionFeatureUnsupported.
    {
        const std::string v12_ct = R"lisp(
(module "v12_bad_ct"
  (ir_version 12)
  (fn "fn:f" (name "f") (export_c false) (constant_time true)
    (params (x i64))
    (ret i64)
    (effects pure)
    (body (ret (var x))))
)
)lisp";
        const auto d1 = decode_sexpr(v12_ct);
        CHECK(d1.ok);
        CHECK(d1.value.ir_version == 12);
        const auto tc1 = TelosTypeChecker{}.check(d1.value);
        CHECK(!tc1.ok);
        CHECK(has_diag(tc1.diagnostics, "IrVersionFeatureUnsupported", "$.ir_version"));

        const std::string v12_sec_fn = R"lisp(
(module "v12_bad_sec_fn"
  (ir_version 12)
  (fn "fn:f" (name "f") (export_c false)
    (params (k i64 (secret true)))
    (ret i64)
    (effects pure)
    (body (ret (var k))))
)
)lisp";
        const auto d2 = decode_sexpr(v12_sec_fn);
        CHECK(d2.ok);
        const auto tc2 = TelosTypeChecker{}.check(d2.value);
        CHECK(!tc2.ok);
        CHECK(has_diag(tc2.diagnostics, "IrVersionFeatureUnsupported", "$.ir_version"));

        const std::string v12_sec_ext = R"lisp(
(module "v12_bad_sec_ext"
  (ir_version 12)
  (extern "extern:e" (c_name "c_e")
    (params (k i64 (secret true)))
    (ret void)
    (effects ffi))
)
)lisp";
        const auto d3 = decode_sexpr(v12_sec_ext);
        CHECK(d3.ok);
        const auto tc3 = TelosTypeChecker{}.check(d3.value);
        CHECK(!tc3.ok);
        CHECK(has_diag(tc3.diagnostics, "IrVersionFeatureUnsupported", "$.ir_version"));
    }

    // (c) compute_interface_sha256 changes when constant_time or param.secret changes,
    //     and ir_version <= 12 modules where both are false remain byte-identical.
    {
        const std::string base_v12_src = R"lisp(
(module "iface_v13"
  (ir_version 12)
  (fn "fn:op" (name "op") (export_c false) (vis public)
    (params (a i64) (b i64))
    (ret i64)
    (effects pure)
    (body (ret (add (var a) (var b)))))
)
)lisp";
        const std::string ct_src = R"lisp(
(module "iface_v13"
  (ir_version 13)
  (fn "fn:op" (name "op") (export_c false) (constant_time true) (vis public)
    (params (a i64) (b i64))
    (ret i64)
    (effects pure)
    (body (ret (add (var a) (var b)))))
)
)lisp";
        const std::string sec_src = R"lisp(
(module "iface_v13"
  (ir_version 13)
  (fn "fn:op" (name "op") (export_c false) (vis public)
    (params (a i64 (secret true)) (b i64))
    (ret i64)
    (effects pure)
    (body (ret (add (var a) (var b)))))
)
)lisp";
        const std::string both_src = R"lisp(
(module "iface_v13"
  (ir_version 13)
  (fn "fn:op" (name "op") (export_c false) (constant_time true) (vis public)
    (params (a i64 (secret true)) (b i64))
    (ret i64)
    (effects pure)
    (body (ret (add (var a) (var b)))))
)
)lisp";
        const auto m_base = decode_sexpr(base_v12_src);
        const auto m_ct = decode_sexpr(ct_src);
        const auto m_sec = decode_sexpr(sec_src);
        const auto m_both = decode_sexpr(both_src);
        CHECK(m_base.ok && m_ct.ok && m_sec.ok && m_both.ok);

        // Backward-compatibility: v12 module with false flags omits constant_time and secret
        CHECK(!uses_v13_features(m_base.value));
        const std::string base_sexpr = encode_sexpr(m_base.value);
        CHECK(base_sexpr.find("constant_time") == std::string::npos);
        CHECK(base_sexpr.find("secret") == std::string::npos);
        const std::string base_json = encode_json(m_base.value);
        CHECK(base_json.find("constant_time") == std::string::npos);
        CHECK(base_json.find("secret") == std::string::npos);

        // Identical module at ir_version 13 with both false has same interface_sha256 as v12
        TelosModule m_base_v13 = m_base.value;
        m_base_v13.ir_version = 13;
        const std::string h_base = compute_interface_sha256(m_base.value);
        const std::string h_base_v13 = compute_interface_sha256(m_base_v13);
        const std::string h_ct = compute_interface_sha256(m_ct.value);
        const std::string h_sec = compute_interface_sha256(m_sec.value);
        const std::string h_both = compute_interface_sha256(m_both.value);
        CHECK(!h_base.empty());
        CHECK(h_base == h_base_v13);
        CHECK(h_base != h_ct);
        CHECK(h_base != h_sec);
        CHECK(h_base != h_both);
        CHECK(h_ct != h_sec);
        CHECK(h_ct != h_both);
        CHECK(h_sec != h_both);
    }

    // (d) Monomorphizing a generic (constant_time true) function with a (secret true) param
    //     preserves both flags on the concrete specialization.
    {
        const std::string gen_src = R"lisp(
(module "v13_mono_ct"
  (ir_version 13)
  (fn "fn:ct_id" (name "ct_id") (export_c false) (constant_time true) (vis public)
    (type_params T)
    (params (k (type_param T) (secret true)) (tag i64))
    (ret (type_param T))
    (effects pure)
    (body
      (ret (var k))))
  (fn "fn:caller" (name "caller") (export_c false) (vis public)
    (params (x i64 (secret true)))
    (ret i64)
    (effects pure)
    (body
      (ret (call "fn:ct_id" (type_args i64) (var x) (i64 1)))))
)
)lisp";
        const auto d_gen = decode_sexpr(gen_src);
        CHECK(d_gen.ok);
        const auto mono = TelosMonomorphizer{}.monomorphize(d_gen.value);
        CHECK(mono.ok);
        CHECK(mono.module.functions.size() == 2);
        const FuncDecl* spec = nullptr;
        for (const auto& fn : mono.module.functions) {
            if (fn.id != "fn:caller") {
                spec = &fn;
                break;
            }
        }
        CHECK(spec != nullptr);
        if (spec != nullptr) {
            CHECK(spec->constant_time == true);
            CHECK(spec->params.size() == 2);
            if (spec->params.size() == 2) {
                CHECK(spec->params[0].secret == true);
                CHECK(spec->params[1].secret == false);
            }
        }
        const auto tc = TelosTypeChecker{}.check(mono.module);
        CHECK(tc.ok);
    }

    // (e) Malformed (constant_time maybe), duplicate constant_time, malformed (secret nope),
    //     unknown 3rd param form, >3 param items, and non-bool JSON fields are cleanly rejected.
    {
        const auto bad_ct = decode_sexpr(R"lisp(
(module "bad_ct"
  (ir_version 13)
  (fn "fn:f" (name "f") (export_c false) (constant_time maybe)
    (params) (ret void) (effects pure) (body (ret)))
)
)lisp");
        CHECK(!bad_ct.ok);
        CHECK(has_diag(bad_ct.diagnostics, "InvalidBool", ".constant_time"));

        const auto dup_ct = decode_sexpr(R"lisp(
(module "dup_ct"
  (ir_version 13)
  (fn "fn:f" (name "f") (export_c false) (constant_time true) (constant_time false)
    (params) (ret void) (effects pure) (body (ret)))
)
)lisp");
        CHECK(!dup_ct.ok);
        CHECK(has_diag(dup_ct.diagnostics, "InvalidClause", ".constant_time"));

        const auto bad_sec = decode_sexpr(R"lisp(
(module "bad_sec"
  (ir_version 13)
  (fn "fn:f" (name "f") (export_c false)
    (params (x i64 (secret nope)))
    (ret void) (effects pure) (body (ret)))
)
)lisp");
        CHECK(!bad_sec.ok);
        CHECK(has_diag(bad_sec.diagnostics, "InvalidBool", ".params[0].secret"));

        const auto bad_attr = decode_sexpr(R"lisp(
(module "bad_attr"
  (ir_version 13)
  (fn "fn:f" (name "f") (export_c false)
    (params (x i64 (unknown true)))
    (ret void) (effects pure) (body (ret)))
)
)lisp");
        CHECK(!bad_attr.ok);
        CHECK(has_diag(bad_attr.diagnostics, "InvalidParamAttr", ".params[0]"));

        const auto too_many = decode_sexpr(R"lisp(
(module "too_many"
  (ir_version 13)
  (fn "fn:f" (name "f") (export_c false)
    (params (x i64 (secret true) extra))
    (ret void) (effects pure) (body (ret)))
)
)lisp");
        CHECK(!too_many.ok);
        CHECK(has_diag(too_many.diagnostics, "InvalidParam", ".params[0]"));

        const auto bad_json_ct = decode_json(R"({
          "ir_version": 13,
          "module_name": "bad_j",
          "externs": [],
          "functions": [{
            "id": "fn:f",
            "name": "f",
            "export_c": false,
            "constant_time": "yes",
            "params": [{"name": "x", "type": "i64", "secret": 123}],
            "ret_type": "void",
            "effects": [],
            "requires": [],
            "ensures": [],
            "body": [{"kind": "return"}]
          }]
        })");
        CHECK(!bad_json_ct.ok);
        CHECK(has_diag(bad_json_ct.diagnostics, "TypeMismatch", ".constant_time"));
        CHECK(has_diag(bad_json_ct.diagnostics, "TypeMismatch", ".params[0].secret"));
    }
}

}  // namespace

int main() {
    test_conversion_helpers();
    test_hello_world_json_roundtrip();
    test_hello_world_lite3_roundtrip();
    test_hello_world_sexpr_roundtrip();
    test_complex_control_flow_and_origin_bijection();
    test_depth_limit_and_malformed_diagnostics();
    test_depth_boundaries_and_bijection();
    test_oversized_wire_bytes_and_comment_auto_decode();
    test_validation_and_edge_cases();
    test_patch_json_roundtrip();
    test_typecheck_hello_world_ok();
    test_typecheck_effect_violation();
    test_typecheck_transitive_effect_violation();
    test_typecheck_unknown_callee_candidates();
    test_typecheck_unknown_variable_candidates();
    test_typecheck_missing_return();
    test_typecheck_if_non_bool_cond();
    test_typecheck_static_div_by_zero();
    test_typecheck_duplicate_symbols();
    test_typecheck_scoping_and_uninit_let();
    test_typecheck_identifier_validation();
    test_v2_while_extern_contracts_and_tests_bijection();
    test_v2_patch_tests_json_roundtrip();
    test_typecheck_while_and_tests();
    test_v3_tri_format_bijection_and_type_depth_limit();
    test_typecheck_deep_struct_chain_and_cycle();
    test_v4_tri_format_bijection_and_patch_globals();
    test_typecheck_v4_rules();
    test_v4_review_regressions();
    test_v5_tri_format_bijection_and_backward_compat();
    test_v5_module_index_hashing_and_toposort();
    test_v5_cross_module_typecheck();
    test_v5_stage2_quality_regressions();
    test_v5_byte_primitives_bijection_and_typecheck();
    test_v6_generics_bijection_and_monomorphization();
    test_v6_review_owner_scoped_generics_and_limits();
    test_v8_ir_tri_format_bijection();
    test_v12_struct_refinement_invariants();
    test_v13_constant_time_and_secret_params();

    std::cout << "test_telos_ir: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
