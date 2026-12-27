#include "telos/codec.hpp"
#include "telos/invariant_synth.hpp"
#include "telos/ir.hpp"
#include "telos/vc_prover.hpp"
#include "telos/verifier.hpp"

#include <z3++.h>

#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

namespace {

int g_failures = 0;

void check_impl(bool cond, const char* expr, int line) {
    if (!cond) {
        std::cerr << "[FAIL] test_telos_invariant_synth.cpp:" << line
                  << " assertion failed: " << expr << "\n";
        ++g_failures;
    }
}

#define CHECK(expr) check_impl(static_cast<bool>(expr), #expr, __LINE__)

using namespace telos;

TelosModule make_sum_bytes_module(bool use_i64_acc = false) {
    TelosModule mod;
    mod.ir_version = 6;
    mod.module_name = "synth_sum_bytes";

    FuncDecl fn;
    fn.id = "fn:sum_bytes";
    fn.name = "sum_bytes";
    fn.export_c = true;
    fn.visibility = Visibility::Public;
    fn.effects = EffectBits::ReadMem;
    fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::U8})}};

    if (!use_i64_acc) {
        fn.ret_type = TelosType{TypeKind::U64};
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::U64}, Expr::make_u64(0)});
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt,
                Expr::make_var("i"),
                Expr::make_slice_len(Expr::make_var("s"))),
            /*invariants=*/{},  // ZERO hand-written invariants!
            Expr::make_binary(
                BinaryOp::Sub,
                Expr::make_slice_len(Expr::make_var("s")),
                Expr::make_var("i")),
            {
                Stmt::Let{
                    "b",
                    TelosType{TypeKind::U64},
                    Expr::make_cast(
                        TelosType{TypeKind::U64},
                        Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i")))},
                Stmt::Assign{
                    "acc",
                    Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_var("b"))},
                Stmt::Assign{
                    "i",
                    Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))},
            }));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
    } else {
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte,
            Expr::make_slice_len(Expr::make_var("s")),
            Expr::make_i64(1000000)));
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt,
                Expr::make_var("i"),
                Expr::make_slice_len(Expr::make_var("s"))),
            /*invariants=*/{},  // ZERO hand-written invariants!
            Expr::make_binary(
                BinaryOp::Sub,
                Expr::make_slice_len(Expr::make_var("s")),
                Expr::make_var("i")),
            {
                Stmt::Let{
                    "b",
                    TelosType{TypeKind::I64},
                    Expr::make_cast(
                        TelosType{TypeKind::I64},
                        Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i")))},
                Stmt::Assign{
                    "acc",
                    Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_var("b"))},
                Stmt::Assign{
                    "i",
                    Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))},
            }));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
    }

    mod.functions.push_back(std::move(fn));
    return mod;
}

TelosModule make_double_loop_module(int64_t ensures_multiplier) {
    TelosModule mod;
    mod.ir_version = 6;
    mod.module_name = "synth_double_loop";

    FuncDecl fn;
    fn.id = "fn:double_n";
    fn.name = "double_n";
    fn.export_c = true;
    fn.visibility = Visibility::Public;
    fn.effects = EffectBits::Pure;
    fn.params = {ParamDecl{"n", TelosType{TypeKind::I64}}};
    fn.ret_type = TelosType{TypeKind::I64};
    fn.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i64(0)),
        Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i64(1000))));
    fn.ensures_exprs.push_back(Expr::make_binary(
        BinaryOp::Eq,
        Expr::make_var("result"),
        Expr::make_binary(BinaryOp::Mul, Expr::make_var("n"), Expr::make_i64(ensures_multiplier))));

    fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
    fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I64}, Expr::make_i64(0)});
    fn.body.push_back(Stmt::make_while(
        Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
        /*invariants=*/{},  // ZERO hand-written invariants!
        Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
        {
            Stmt::Assign{
                "acc",
                Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i64(2))},
            Stmt::Assign{
                "i",
                Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))},
        }));
    fn.body.push_back(Stmt::Return{Expr::make_var("acc")});

    mod.functions.push_back(std::move(fn));
    return mod;
}

TelosModule make_countdown_module() {
    TelosModule mod;
    mod.ir_version = 6;
    mod.module_name = "synth_countdown";

    FuncDecl fn;
    fn.id = "fn:countdown";
    fn.name = "countdown";
    fn.export_c = true;
    fn.visibility = Visibility::Public;
    fn.effects = EffectBits::Pure;
    fn.params = {ParamDecl{"n", TelosType{TypeKind::I64}}};
    fn.ret_type = TelosType{TypeKind::I64};
    fn.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i64(0)),
        Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i64(1000))));
    fn.ensures_exprs.push_back(Expr::make_binary(
        BinaryOp::Eq, Expr::make_var("result"), Expr::make_i64(0)));

    fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
    fn.body.push_back(Stmt::Let{"j", TelosType{TypeKind::I64}, Expr::make_var("n")});
    fn.body.push_back(Stmt::make_while(
        Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
        /*invariants=*/{},  // ZERO hand-written invariants!
        Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
        {
            Stmt::Assign{
                "i",
                Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))},
            Stmt::Assign{
                "j",
                Expr::make_binary(BinaryOp::Sub, Expr::make_var("j"), Expr::make_i64(1))},
        }));
    fn.body.push_back(Stmt::Return{Expr::make_var("j")});

    mod.functions.push_back(std::move(fn));
    return mod;
}

// 1. Houdini slice-bounds synthesis (ZERO hand-written invariants)
void test_houdini_slice_bounds() {
    // 1a. u64 wrapping accumulator over (s (slice u8))
    {
        const TelosModule mod = make_sum_bytes_module(/*use_i64_acc=*/false);
        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        if (!out.ok) {
            for (const auto& d : out.diagnostics) {
                std::cerr << "  [1a diag] " << d.code << " @ " << d.json_path << ": " << d.message << "\n";
            }
        }
        CHECK(out.ok);
        CHECK(out.verified.has_value());
        CHECK(out.diagnostics.empty());
        CHECK(out.report.loops_proved == 1);
        CHECK(out.report.slice_bounds_proved >= 1);
        CHECK(out.report.synthesized_invariants.size() == 1);
        if (!out.report.synthesized_invariants.empty()) {
            const auto& si = out.report.synthesized_invariants[0];
            CHECK(si.function_id == "fn:sum_bytes");
            CHECK(si.loop_json_path == "$.functions[0].body[2]");
            CHECK(si.engine == "houdini");
            CHECK(!si.invariants.empty());
            CHECK(si.invariants.size() == si.invariants_sexpr.size());
        }
    }

    // 1b. Signed i64 accumulator over (s (slice u8)) with length bound -> Houdini proves bounds + overflow!
    {
        const TelosModule mod = make_sum_bytes_module(/*use_i64_acc=*/true);
        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        if (!out.ok) {
            for (const auto& d : out.diagnostics) {
                std::cerr << "  [1b diag] " << d.code << " @ " << d.json_path << ": " << d.message << "\n";
            }
        }
        CHECK(out.ok);
        CHECK(out.diagnostics.empty());
        CHECK(out.report.loops_proved == 1);
        CHECK(out.report.slice_bounds_proved >= 1);
        CHECK(out.report.synthesized_invariants.size() == 1);
        if (!out.report.synthesized_invariants.empty()) {
            CHECK(out.report.synthesized_invariants[0].engine == "houdini");
        }
    }

    // 1c. Partial user invariant (user wrote only `i <= slice_len(s)`, missing `i >= 0`!):
    //     without synthesis `slice_index(s, i)` fails (`i` could be negative);
    //     synthesis augments without duplicating or dropping the user's invariant!
    {
        TelosModule mod = make_sum_bytes_module(/*use_i64_acc=*/false);
        auto* w = std::get_if<Stmt::While>(&mod.functions[0].body[2].node);
        CHECK(w != nullptr);
        const Expr user_inv = Expr::make_binary(
            BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")));
        if (w != nullptr) {
            w->invariants.push_back(user_inv.clone());
        }

        // Confirm it genuinely fails without synthesis
        TelosVerifyOptions no_synth;
        no_synth.auto_synth_invariants = false;
        CHECK(!TelosVerifier::verify(mod, no_synth).ok);

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.diagnostics.empty());
        CHECK(out.report.loops_proved == 1);
        CHECK(out.report.synthesized_invariants.size() == 1);
        if (!out.report.synthesized_invariants.empty()) {
            const auto& si = out.report.synthesized_invariants[0];
            CHECK(si.engine == "houdini");
            // User's existing invariant must NOT be duplicated in synthesized list
            const std::string user_sx = encode_expr_sexpr(user_inv);
            for (const auto& sx : si.invariants_sexpr) {
                CHECK(sx != user_sx);
            }
            const TelosModule mat = InvariantSynthesizer::apply_synthesized_invariants(
                mod, out.report.synthesized_invariants);
            const auto* mw = std::get_if<Stmt::While>(&mat.functions[0].body[2].node);
            CHECK(mw != nullptr);
            if (mw != nullptr) {
                CHECK(mw->invariants.size() >= 2);
                CHECK(mw->invariants[0] == user_inv);
            }
        }
    }
}

// 2. Opt-out (`auto_synth_invariants = false`) + proof key invalidation
void test_houdini_opt_out_and_proof_key() {
    const TelosModule mod = make_sum_bytes_module(/*use_i64_acc=*/false);

    TelosVerifyOptions opts;
    opts.auto_synth_invariants = false;
    const TelosVerifyOutcome out = TelosVerifier::verify(mod, opts);
    CHECK(!out.ok);
    CHECK(!out.verified.has_value());
    CHECK(out.report.synthesized_invariants.empty());
    bool found_missing_inv = false;
    for (const auto& d : out.diagnostics) {
        if (d.code == "MissingLoopInvariant") {
            found_missing_inv = true;
        }
    }
    CHECK(found_missing_inv);

    // Proof key MUST differ when auto_synth_invariants is toggled!
    VcProofOptions vc_on;
    vc_on.auto_synth_invariants = true;
    VcProofOptions vc_off;
    vc_off.auto_synth_invariants = false;
    const std::string k_on = compute_fn_proof_key(mod, mod.functions[0], vc_on);
    const std::string k_off = compute_fn_proof_key(mod, mod.functions[0], vc_off);
    CHECK(k_on != k_off);
}

// 3. Z3 Spacer CHC relational invariant synthesis
void test_spacer_relational_invariants() {
    // 3a. acc = acc + 2; i = i + 1; ret acc; ensures (result == n * 2) with NO invariants!
    {
        const TelosModule mod = make_double_loop_module(2);
        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        if (!out.ok) {
            for (const auto& d : out.diagnostics) {
                std::cerr << "  [3a diag] " << d.code << " @ " << d.json_path << ": " << d.message << "\n";
            }
        }
        CHECK(out.ok);
        CHECK(out.verified.has_value());
        CHECK(out.diagnostics.empty());
        CHECK(out.report.loops_proved == 1);
        CHECK(out.report.synthesized_invariants.size() == 1);
        if (!out.report.synthesized_invariants.empty()) {
            const auto& si = out.report.synthesized_invariants[0];
            CHECK(si.function_id == "fn:double_n");
            CHECK(si.loop_json_path == "$.functions[0].body[2]");
            CHECK(si.engine == "spacer" || si.engine == "hybrid");
            CHECK(!si.invariants.empty());
            CHECK(si.invariants.size() == si.invariants_sexpr.size());
        }
    }

    // 3b. Two-variable countdown i = 0; j = n; while (i < n) { i += 1; j -= 1; } ret j; ensures (result == 0)
    {
        const TelosModule mod = make_countdown_module();

        // First test Spacer directly on the countdown loop context!
        const FuncDecl& fn = mod.functions[0];
        const auto* w = std::get_if<Stmt::While>(&fn.body[2].node);
        CHECK(w != nullptr);
        if (w != nullptr) {
            LoopSynthContext lctx;
            lctx.fn = &fn;
            lctx.loop = w;
            lctx.loop_json_path = "$.functions[0].body[2]";
            lctx.var_types = {
                {"n", TelosType{TypeKind::I64}},
                {"i", TelosType{TypeKind::I64}},
                {"j", TelosType{TypeKind::I64}},
            };
            lctx.pre_stmts.push_back(fn.body[0].clone());
            lctx.pre_stmts.push_back(fn.body[1].clone());
            lctx.post_stmts.push_back(fn.body[3].clone());
            lctx.synth_timeout_ms = 2000;

            const LoopSynthResult sr = InvariantSynthesizer::synthesize_spacer(lctx);
            if (!sr.ok) {
                std::cerr << "  [3b direct spacer diag] " << sr.diagnostic << "\n";
            }
            CHECK(sr.ok);
            CHECK(sr.engine == "spacer");
            CHECK(!sr.synthesized_invariants.empty());
        }

        // Full end-to-end verification with NO hand-written invariants
        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        if (!out.ok) {
            for (const auto& d : out.diagnostics) {
                std::cerr << "  [3b diag] " << d.code << " @ " << d.json_path << ": " << d.message << "\n";
            }
        }
        CHECK(out.ok);
        CHECK(out.diagnostics.empty());
        CHECK(out.report.loops_proved == 1);
        CHECK(out.report.synthesized_invariants.size() == 1);
    }
}

// 4. Fail-closed on genuinely buggy loops
void test_fail_closed_buggy_loops() {
    // 4a. Off-by-one slice_index(s, i + 1) inside while (i < slice_len(s)) -> MUST FAIL CLOSED
    {
        TelosModule mod;
        mod.ir_version = 6;
        mod.module_name = "synth_buggy_oob";

        FuncDecl fn;
        fn.id = "fn:oob_sum";
        fn.name = "oob_sum";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::ReadMem;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::U8})}};
        fn.ret_type = TelosType{TypeKind::U64};

        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::U64}, Expr::make_u64(0)});
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt,
                Expr::make_var("i"),
                Expr::make_slice_len(Expr::make_var("s"))),
            {},
            Expr::make_binary(
                BinaryOp::Sub,
                Expr::make_slice_len(Expr::make_var("s")),
                Expr::make_var("i")),
            {
                Stmt::Let{
                    "b",
                    TelosType{TypeKind::U64},
                    Expr::make_cast(
                        TelosType{TypeKind::U64},
                        Expr::make_slice_index(
                            Expr::make_var("s"),
                            Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))))},
                Stmt::Assign{
                    "acc",
                    Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_var("b"))},
                Stmt::Assign{
                    "i",
                    Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))},
            }));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(!out.verified.has_value());
        CHECK(!out.diagnostics.empty());
        CHECK(out.report.synthesized_invariants.empty());
    }

    // 4b. False postcondition (ensures result == n * 3) on acc += 2 loop -> MUST FAIL CLOSED
    {
        const TelosModule mod = make_double_loop_module(3);
        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(!out.verified.has_value());
        CHECK(!out.diagnostics.empty());
        CHECK(out.report.synthesized_invariants.empty());
    }

    // 4c. Broken user-written invariant MUST NOT be dropped or bypassed by synthesis!
    {
        TelosModule mod;
        mod.ir_version = 6;
        mod.module_name = "synth_broken_user_inv";

        FuncDecl fn;
        fn.id = "fn:broken_inv";
        fn.name = "broken_inv";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i64(100))));
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(-1)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            {Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i64(0))},
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
            {Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))}}));
        fn.body.push_back(Stmt::Return{Expr::make_var("i")});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.synthesized_invariants.empty());
        bool found_init_fail = false;
        for (const auto& d : out.diagnostics) {
            if (d.code == "LoopInvariantInit") found_init_fail = true;
        }
        CHECK(found_init_fail);
    }
}

// 5. AST materialization (`apply_synthesized_invariants`) + S-expr round-trip + standalone verification
void test_ast_materialization_roundtrip() {
    auto verify_roundtrip = [](const TelosModule& orig_mod, const char* label) {
        const TelosVerifyOutcome synth_out = TelosVerifier::verify(orig_mod);
        CHECK(synth_out.ok);
        CHECK(!synth_out.report.synthesized_invariants.empty());

        const TelosModule materialized = InvariantSynthesizer::apply_synthesized_invariants(
            orig_mod, synth_out.report.synthesized_invariants);

        // Idempotency: applying twice does not duplicate invariants
        const TelosModule materialized_twice = InvariantSynthesizer::apply_synthesized_invariants(
            materialized, synth_out.report.synthesized_invariants);
        CHECK(materialized == materialized_twice);

        // S-expr encode + re-parse round-trip
        const std::string sexpr = encode_sexpr(materialized);
        const CodecResult<TelosModule> decoded = decode_sexpr(sexpr);
        if (!decoded.ok) {
            std::cerr << "  [" << label << " decode_sexpr failed]\n" << sexpr << "\n";
        }
        CHECK(decoded.ok);

        // Re-verify standalone with auto_synth_invariants = false!
        TelosVerifyOptions strict_no_synth;
        strict_no_synth.auto_synth_invariants = false;
        const TelosVerifyOutcome reverify = TelosVerifier::verify(decoded.value, strict_no_synth);
        if (!reverify.ok) {
            std::cerr << "  [" << label << " standalone reverify failed]\n";
            for (const auto& d : reverify.diagnostics) {
                std::cerr << "    " << d.code << " @ " << d.json_path << ": " << d.message << "\n";
            }
        }
        CHECK(reverify.ok);
        CHECK(reverify.diagnostics.empty());
        CHECK(reverify.report.loops_proved == 1);
        CHECK(reverify.report.synthesized_invariants.empty());
    };

    verify_roundtrip(make_sum_bytes_module(/*use_i64_acc=*/false), "houdini_sum_bytes");
    verify_roundtrip(make_double_loop_module(2), "spacer_double_n");
}

// 6. Direct unit test for `z3_expr_to_telos_expr`
void test_z3_expr_translation() {
    z3::context zctx;
    const z3::expr i = zctx.int_const("i");
    const z3::expr acc = zctx.int_const("acc");
    const z3::expr n = zctx.int_const("n");
    const std::unordered_map<std::string, TelosType> vt = {
        {"i", TelosType{TypeKind::I64}},
        {"acc", TelosType{TypeKind::I64}},
        {"n", TelosType{TypeKind::I64}},
    };

    // Linear form: (+ acc (* (- 2) i)) == 0  -->  (eq (var acc) (mul (i64 2) (var i)))
    {
        const z3::expr e = ((acc + (zctx.int_val(-2) * i)) == zctx.int_val(0));
        const auto te = InvariantSynthesizer::z3_expr_to_telos_expr(e, vt);
        CHECK(te.has_value());
        if (te.has_value()) {
            const std::string sx = encode_expr_sexpr(*te);
            CHECK(sx == "(eq (var acc) (mul (i64 2) (var i)))");
        }
    }

    // Negated comparison: !(i > n) --> (lte (var i) (var n))
    {
        const z3::expr e = !(i > n);
        const auto te = InvariantSynthesizer::z3_expr_to_telos_expr(e, vt);
        CHECK(te.has_value());
        if (te.has_value()) {
            const std::string sx = encode_expr_sexpr(*te);
            CHECK(sx == "(lte (var i) (var n))");
        }
    }

    // Unknown symbol fails closed (std::nullopt)
    {
        const z3::expr ghost = zctx.int_const("unknown_ghost_var");
        const auto te = InvariantSynthesizer::z3_expr_to_telos_expr(ghost >= zctx.int_val(0), vt);
        CHECK(!te.has_value());
    }
}

}  // namespace

int main() {
    test_z3_expr_translation();
    test_houdini_slice_bounds();
    test_houdini_opt_out_and_proof_key();
    test_spacer_relational_invariants();
    test_fail_closed_buggy_loops();
    test_ast_materialization_roundtrip();

    if (g_failures == 0) {
        std::cout << "[PASS] test_telos_invariant_synth (all checks passed)\n";
        return 0;
    }
    std::cerr << "[FAIL] test_telos_invariant_synth (" << g_failures << " failure(s))\n";
    return 1;
}
