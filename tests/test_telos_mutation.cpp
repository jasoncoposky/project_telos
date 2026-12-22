#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/mutator.hpp"
#include "telos/verifier.hpp"

#include <nlohmann/json.hpp>

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <string_view>
#include <unistd.h>

using namespace telos;

namespace {

int g_pass = 0;
int g_fail = 0;

#define CHECK(cond)                                                              \
    do {                                                                         \
        if (cond) {                                                              \
            ++g_pass;                                                            \
        } else {                                                                 \
            ++g_fail;                                                            \
            std::cerr << "FAIL " << __FILE__ << ":" << __LINE__ << ": " #cond    \
                      << "\n";                                                   \
        }                                                                        \
    } while (0)

bool has_diag_code(const std::vector<dendron::synth::RepairDiagnostic>& diags,
                   std::string_view code) {
    for (const auto& d : diags) {
        if (d.code == code) {
            return true;
        }
    }
    return false;
}

// Build abs_i32(x: i32) -> i32 with configurable ensures strength and tests.
TelosModule make_abs_module(bool tight_ensures,
                            bool include_pos_test,
                            bool include_neg_test,
                            bool include_zero_test) {
    TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "abs_mutation_mod";

    FuncDecl fn;
    fn.id = "fn_abs_i32";
    fn.name = "abs_i32";
    fn.export_c = true;
    fn.params = {{"x", TelosType{TypeKind::I32}}};
    fn.ret_type = TelosType{TypeKind::I32};
    fn.effects = EffectBits::Pure;

    // requires: x > INT32_MIN
    fn.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::Gt,
        Expr::make_var("x"),
        Expr::make_i32(std::numeric_limits<int32_t>::min())));

    if (tight_ensures) {
        // ensures: (x < 0 && result == -x) || (x >= 0 && result == x)
        Expr neg_case = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(0)),
            Expr::make_binary(
                BinaryOp::Eq,
                Expr::make_var("result"),
                Expr::make_unary(UnaryOp::Neg, Expr::make_var("x"))));
        Expr nonneg_case = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i32(0)),
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_var("x")));
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Or, std::move(neg_case), std::move(nonneg_case)));
    } else {
        // weak ensures: result >= 0
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(0)));
    }

    // if (x < 0) { return -x; }
    // return x;
    fn.body.push_back(Stmt::If{
        Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(0)),
        {Stmt::Return{Expr::make_unary(UnaryOp::Neg, Expr::make_var("x"))}},
        {},
    });
    fn.body.push_back(Stmt::Return{Expr::make_var("x")});
    mod.functions.push_back(std::move(fn));

    if (include_pos_test) {
        mod.tests.push_back(TestDecl{
            "test_abs_pos",
            "fn_abs_i32",
            {Expr::make_i32(5)},
            Expr::make_i32(5),
            false,
        });
    }
    if (include_neg_test) {
        mod.tests.push_back(TestDecl{
            "test_abs_neg",
            "fn_abs_i32",
            {Expr::make_i32(-5)},
            Expr::make_i32(5),
            false,
        });
    }
    if (include_zero_test) {
        mod.tests.push_back(TestDecl{
            "test_abs_zero",
            "fn_abs_i32",
            {Expr::make_i32(0)},
            Expr::make_i32(0),
            false,
        });
    }

    return mod;
}

void test_weak_abs_spec_ambiguity() {
    const TelosModule mod = make_abs_module(
        /*tight_ensures=*/false,
        /*include_pos_test=*/true,
        /*include_neg_test=*/false,
        /*include_zero_test=*/false);

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    MutationAuditOptions opts;
    opts.fail_on_ambiguity = true;
    const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);

    CHECK(!rep.ok);
    CHECK(rep.total_mutants >= 3);
    CHECK(rep.equivalent_mutants >= 1);
    CHECK(rep.survived_ambiguities >= 1);
    CHECK(!rep.spec_ambiguities.empty());
    CHECK(has_diag_code(rep.diagnostics, "SpecAmbiguity"));

    bool found_neg_witness = false;
    for (const auto& rec : rep.spec_ambiguities) {
        CHECK(!rec.mutant_id.empty());
        CHECK(rec.function_id == "fn_abs_i32");
        CHECK(!rec.json_path.empty());
        CHECK(!rec.operator_name.empty());
        CHECK(!rec.original_sexpr.empty());
        CHECK(!rec.mutated_sexpr.empty());
        CHECK(rec.original_sexpr != rec.mutated_sexpr);

        if (!rec.distinguishing_args_json.empty()) {
            const auto j = nlohmann::json::parse(rec.distinguishing_args_json, nullptr, false);
            if (!j.is_discarded() && j.contains("x") && j["x"].is_number_integer()) {
                const int64_t x_val = j["x"].get<int64_t>();
                if (x_val < 0 && x_val > std::numeric_limits<int32_t>::min()) {
                    CHECK(!rec.orig_output.empty());
                    CHECK(!rec.mutant_output.empty());
                    CHECK(rec.orig_output != rec.mutant_output);
                    if (!rec.orig_output.empty()) {
                        CHECK(std::stoll(rec.orig_output) == -x_val);
                    }
                    found_neg_witness = true;
                }
            }
        }
    }
    CHECK(found_neg_witness);

    bool found_diag_with_witness = false;
    for (const auto& d : rep.diagnostics) {
        if (d.code == "SpecAmbiguity" && !d.witness_json.empty()) {
            found_diag_with_witness = true;
            break;
        }
    }
    CHECK(found_diag_with_witness);

    // With fail_on_ambiguity == false, report.ok stays true while still reporting ambiguities.
    MutationAuditOptions soft_opts;
    soft_opts.fail_on_ambiguity = false;
    const MutationAuditReport soft_rep =
        TelosLlvmBackend::audit_mutations_jit(*ver.verified, soft_opts);
    CHECK(soft_rep.ok);
    CHECK(soft_rep.survived_ambiguities == rep.survived_ambiguities);
}

void test_test_killed_abs_contract_weakness() {
    const TelosModule mod = make_abs_module(
        /*tight_ensures=*/false,
        /*include_pos_test=*/true,
        /*include_neg_test=*/true,
        /*include_zero_test=*/true);

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    MutationAuditOptions opts;
    opts.fail_on_ambiguity = true;
    const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);

    CHECK(rep.ok);
    CHECK(rep.survived_ambiguities == 0);
    CHECK(rep.spec_ambiguities.empty());
    CHECK(rep.killed_by_test >= 1);
    CHECK(!rep.contract_weaknesses.empty());
    CHECK(rep.mutation_score_pct == 100.0);

    for (const auto& cw : rep.contract_weaknesses) {
        CHECK(!cw.mutant_id.empty());
        CHECK(cw.function_id == "fn_abs_i32");
        CHECK(!cw.json_path.empty());
        CHECK(!cw.operator_name.empty());
        CHECK(!cw.original_sexpr.empty());
        CHECK(!cw.mutated_sexpr.empty());
        CHECK(!cw.killed_by_test_id.empty());
    }
}

void test_contract_tight_abs_100pct_contract_killed() {
    const TelosModule mod = make_abs_module(
        /*tight_ensures=*/true,
        /*include_pos_test=*/false,
        /*include_neg_test=*/false,
        /*include_zero_test=*/false);

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    MutationAuditOptions opts;
    opts.fail_on_ambiguity = true;
    const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);

    CHECK(rep.ok);
    CHECK(rep.survived_ambiguities == 0);
    CHECK(rep.killed_by_test == 0);
    CHECK(rep.killed_by_contract >= 1);
    CHECK(rep.contract_weaknesses.empty());
    CHECK(rep.spec_ambiguities.empty());
    CHECK(rep.mutation_score_pct == 100.0);
}

void test_equivalent_mutant_filtering() {
    TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "equiv_mut_mod";

    // add_zero(x: i32) -> i32 { return x + 0; } ensures result == x
    // Mutating Add -> Sub gives x - 0, which Z3 proves Equivalent!
    FuncDecl fn1;
    fn1.id = "fn_add_zero";
    fn1.name = "add_zero";
    fn1.export_c = true;
    fn1.params = {{"x", TelosType{TypeKind::I32}}};
    fn1.ret_type = TelosType{TypeKind::I32};
    fn1.effects = EffectBits::Pure;
    fn1.ensures_exprs.push_back(
        Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_var("x")));
    fn1.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(0)),
    });
    mod.functions.push_back(std::move(fn1));

    // branch_id(x: i32) -> i32 { if (x >= 0) { return x; } else { return x; } } ensures result == x
    // Mutating Gte -> Gt or 0 -> 1 is Equivalent!
    FuncDecl fn2;
    fn2.id = "fn_branch_id";
    fn2.name = "branch_id";
    fn2.export_c = true;
    fn2.params = {{"x", TelosType{TypeKind::I32}}};
    fn2.ret_type = TelosType{TypeKind::I32};
    fn2.effects = EffectBits::Pure;
    fn2.ensures_exprs.push_back(
        Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_var("x")));
    fn2.body.push_back(Stmt::If{
        Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i32(0)),
        {Stmt::Return{Expr::make_var("x")}},
        {Stmt::Return{Expr::make_var("x")}},
    });
    mod.functions.push_back(std::move(fn2));

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    MutationAuditOptions opts;
    opts.fail_on_ambiguity = true;
    const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);

    CHECK(rep.ok);
    CHECK(rep.equivalent_mutants >= 2);
    CHECK(rep.survived_ambiguities == 0);
    CHECK(rep.killed_by_contract >= 1);
    CHECK(rep.mutation_score_pct == 100.0);
}

void test_bounded_max_mutants_and_fn_filter() {
    TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "bound_filter_mod";

    // fn_rich: generates > 8 mutants across rel_flip, arith_swap, logic_swap, const_nudge, ret_zero
    FuncDecl fn_rich;
    fn_rich.id = "fn_rich";
    fn_rich.name = "rich_fn";
    fn_rich.export_c = true;
    fn_rich.params = {
        {"a", TelosType{TypeKind::I32}},
        {"b", TelosType{TypeKind::I32}},
        {"flag", TelosType{TypeKind::Bool}},
    };
    fn_rich.ret_type = TelosType{TypeKind::I32};
    fn_rich.effects = EffectBits::Pure;
    fn_rich.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(BinaryOp::Gt, Expr::make_var("a"), Expr::make_i32(-1000)),
        Expr::make_binary(BinaryOp::Lt, Expr::make_var("a"), Expr::make_i32(1000))));
    fn_rich.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(BinaryOp::Gt, Expr::make_var("b"), Expr::make_i32(-1000)),
        Expr::make_binary(BinaryOp::Lt, Expr::make_var("b"), Expr::make_i32(1000))));

    // if ((a < b) && !flag) { return (a + b) * 2 + 1; }
    // return (a - b) + 3;
    Expr cond = Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(BinaryOp::Lt, Expr::make_var("a"), Expr::make_var("b")),
        Expr::make_unary(UnaryOp::Not, Expr::make_var("flag")));
    Expr then_ret = Expr::make_binary(
        BinaryOp::Add,
        Expr::make_binary(
            BinaryOp::Mul,
            Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b")),
            Expr::make_i32(2)),
        Expr::make_i32(1));
    Expr else_ret = Expr::make_binary(
        BinaryOp::Add,
        Expr::make_binary(BinaryOp::Sub, Expr::make_var("a"), Expr::make_var("b")),
        Expr::make_i32(3));
    fn_rich.body.push_back(Stmt::If{std::move(cond), {Stmt::Return{std::move(then_ret)}}, {}});
    fn_rich.body.push_back(Stmt::Return{std::move(else_ret)});
    mod.functions.push_back(std::move(fn_rich));

    // fn_small: small function with 2 mutants (const_nudge on 7, ret_zero)
    FuncDecl fn_small;
    fn_small.id = "fn_small";
    fn_small.name = "small_fn";
    fn_small.export_c = true;
    fn_small.params = {{"x", TelosType{TypeKind::I32}}};
    fn_small.ret_type = TelosType{TypeKind::I32};
    fn_small.effects = EffectBits::Pure;
    fn_small.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(-100)),
        Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(100))));
    fn_small.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(7)),
    });
    mod.functions.push_back(std::move(fn_small));

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    // 1. Cap at 4 mutants on fn_rich
    {
        MutationAuditOptions opts;
        opts.fn_filter = "fn_rich";
        opts.max_mutants_per_fn = 4;
        const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);
        CHECK(rep.total_mutants == 4);
        for (const auto& sa : rep.spec_ambiguities) {
            CHECK(sa.function_id == "fn_rich");
        }
    }

    // 2. Cap at 0 mutants -> 0 total, 100% score
    {
        MutationAuditOptions opts;
        opts.fn_filter = "fn_rich";
        opts.max_mutants_per_fn = 0;
        const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);
        CHECK(rep.total_mutants == 0);
        CHECK(rep.survived_ambiguities == 0);
        CHECK(rep.mutation_score_pct == 100.0);
    }

    // 3. Filter to fn_small only (by id)
    {
        MutationAuditOptions opts;
        opts.fn_filter = "fn_small";
        const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);
        CHECK(rep.total_mutants >= 2);
        CHECK(rep.total_mutants <= 4);
        CHECK(!rep.spec_ambiguities.empty());
        for (const auto& sa : rep.spec_ambiguities) {
            CHECK(sa.function_id == "fn_small");
        }
    }
}

void test_bool_and_i64_operators() {
    TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "bool_i64_mut_mod";

    // Bool function exercising logic_swap (And -> Or, Not drop), rel_flip (Eq -> Neq), ret_zero (false)
    FuncDecl fn_bool;
    fn_bool.id = "fn_is_valid";
    fn_bool.name = "is_valid";
    fn_bool.export_c = true;
    fn_bool.params = {
        {"a", TelosType{TypeKind::Bool}},
        {"b", TelosType{TypeKind::Bool}},
    };
    fn_bool.ret_type = TelosType{TypeKind::Bool};
    fn_bool.effects = EffectBits::Pure;
    // return (a && !b)
    fn_bool.body.push_back(Stmt::Return{
        Expr::make_binary(
            BinaryOp::And,
            Expr::make_var("a"),
            Expr::make_unary(UnaryOp::Not, Expr::make_var("b"))),
    });
    mod.functions.push_back(std::move(fn_bool));

    // I64 function exercising arith_swap (Mul -> Add), const_nudge (LitI64), ret_zero (i64 0)
    FuncDecl fn_i64;
    fn_i64.id = "fn_scale64";
    fn_i64.name = "scale64";
    fn_i64.export_c = true;
    fn_i64.params = {{"x", TelosType{TypeKind::I64}}};
    fn_i64.ret_type = TelosType{TypeKind::I64};
    fn_i64.effects = EffectBits::Pure;
    fn_i64.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i64(-1000)),
        Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i64(1000))));
    fn_i64.ensures_exprs.push_back(Expr::make_binary(
        BinaryOp::Eq,
        Expr::make_var("result"),
        Expr::make_binary(BinaryOp::Mul, Expr::make_var("x"), Expr::make_i64(3))));
    fn_i64.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Mul, Expr::make_var("x"), Expr::make_i64(3)),
    });
    mod.functions.push_back(std::move(fn_i64));

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    // Filter by function NAME ("is_valid") -> Bool mutants survive (no ensures, no tests) with
    // concrete distinguishing outputs ("true" vs "false")!
    {
        MutationAuditOptions opts;
        opts.fn_filter = "is_valid";
        opts.fail_on_ambiguity = true;
        const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);
        CHECK(!rep.ok);
        CHECK(rep.total_mutants == 3);  // And->Or, !b->b, ret_zero->false
        CHECK(rep.survived_ambiguities == 3);
        for (const auto& sa : rep.spec_ambiguities) {
            CHECK(sa.function_id == "fn_is_valid");
            CHECK(!sa.distinguishing_args_json.empty());
            CHECK(!sa.orig_output.empty());
            CHECK(!sa.mutant_output.empty());
            CHECK(sa.orig_output != sa.mutant_output);
        }
    }

    // Filter by function NAME ("scale64") -> tight ensures kills 100% of i64 mutants!
    {
        MutationAuditOptions opts;
        opts.fn_filter = "scale64";
        opts.fail_on_ambiguity = true;
        const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);
        CHECK(rep.ok);
        CHECK(rep.total_mutants == 3);  // Mul->Add, 3->0, ret_zero->0
        CHECK(rep.killed_by_contract == 3);
        CHECK(rep.survived_ambiguities == 0);
        CHECK(rep.mutation_score_pct == 100.0);
    }
}

void test_stage_a_zero_llvm_static_analysis() {
    const TelosModule mod = make_abs_module(
        /*tight_ensures=*/false,
        /*include_pos_test=*/true,
        /*include_neg_test=*/false,
        /*include_zero_test=*/false);

    const StaticMutationStageResult stage_a = TelosMutator::analyze_static(mod);
    CHECK(stage_a.partial_report.total_mutants >= 3);
    CHECK(stage_a.partial_report.equivalent_mutants >= 1);
    CHECK(!stage_a.contract_survivors.empty());

    bool saw_witness = false;
    for (const auto& cand : stage_a.contract_survivors) {
        CHECK(cand.verified_mutant.has_value());
        CHECK(cand.function_id == "fn_abs_i32");
        CHECK(!cand.mutant_id.empty());
        CHECK(!cand.original_sexpr.empty());
        CHECK(!cand.mutated_sexpr.empty());
        CHECK(cand.original_sexpr != cand.mutated_sexpr);
        if (cand.has_distinguishing_witness && !cand.distinguishing_args.empty() &&
            !cand.distinguishing_args_json.empty()) {
            saw_witness = true;
        }
    }
    CHECK(saw_witness);
}

// (a) 0-parameter scalar function witness evaluation
void test_zero_arg_scalar_witness() {
    TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "zero_arg_mod";

    FuncDecl fn;
    fn.id = "fn_answer";
    fn.name = "answer";
    fn.export_c = true;
    fn.ret_type = TelosType{TypeKind::I32};
    fn.effects = EffectBits::Pure;
    fn.body.push_back(Stmt::Return{Expr::make_i32(42)});
    mod.functions.push_back(std::move(fn));

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    MutationAuditOptions opts;
    opts.fail_on_ambiguity = true;
    const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);

    CHECK(!rep.ok);
    CHECK(rep.survived_ambiguities >= 1);
    CHECK(!rep.spec_ambiguities.empty());
    bool found_42_vs_0 = false;
    for (const auto& sa : rep.spec_ambiguities) {
        CHECK(sa.distinguishing_args_json == "{}");
        CHECK(sa.orig_output == "42");
        CHECK(sa.mutant_output == "0");
        if (sa.orig_output == "42" && sa.mutant_output == "0") {
            found_42_vs_0 = true;
        }
    }
    CHECK(found_42_vs_0);
}

// (b) Contract-less wrapping-arithmetic function MUST fail closed (NOT falsely Equivalent!)
void test_contractless_wrapping_not_equivalent() {
    TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "wrap_arith_mod";

    // if (x > 1) { return x + 2147483647; }
    // return 0;
    // Notice: for all x > 1, x + INT32_MAX wraps (signed overflow), so orig_safe is false on x > 1!
    // Mutating (x > 1) -> (x >= 1) or (x + INT32_MAX) -> (x - INT32_MAX) MUST NOT be marked Equivalent!
    FuncDecl fn;
    fn.id = "fn_wrap_add";
    fn.name = "wrap_add";
    fn.export_c = true;
    fn.params = {{"x", TelosType{TypeKind::I32}}};
    fn.ret_type = TelosType{TypeKind::I32};
    fn.effects = EffectBits::Pure;
    fn.body.push_back(Stmt::If{
        Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(1)),
        {Stmt::Return{Expr::make_binary(
            BinaryOp::Add,
            Expr::make_var("x"),
            Expr::make_i32(std::numeric_limits<int32_t>::max()))}},
        {},
    });
    fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
    mod.functions.push_back(std::move(fn));

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const StaticMutationStageResult stage_a = TelosMutator::analyze_static(mod);
    CHECK(stage_a.partial_report.total_mutants >= 4);
    // NONE of these mutants are semantically equivalent!
    CHECK(stage_a.partial_report.equivalent_mutants == 0);
}

// (c) JIT infrastructure failure fails closed without falling through to bogus SpecAmbiguity
void test_jit_infra_error_fail_closed() {
    CodegenOptions bad_cg;
    bad_cg.target_triple = "aarch64-unknown-linux-gnu";

    // Case 1: Function with tests -> JIT failure must NOT fall through to survived_ambiguities!
    {
        const TelosModule mod = make_abs_module(
            /*tight_ensures=*/false,
            /*include_pos_test=*/true,
            /*include_neg_test=*/false,
            /*include_zero_test=*/false);
        const auto ver = TelosVerifier::verify(mod);
        CHECK(ver.ok);
        if (ver.verified.has_value()) {
            const MutationAuditReport rep =
                TelosLlvmBackend::audit_mutations_jit(*ver.verified, {}, bad_cg);
            CHECK(!rep.ok);
            CHECK(has_diag_code(rep.diagnostics, "JitExecutionError"));
            CHECK(rep.survived_ambiguities == 0);
            CHECK(rep.spec_ambiguities.empty());
        }
    }

    // Case 2: Function with zero tests + witness -> witness JIT failure must propagate cleanly!
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "bad_jit_witness_mod";
        FuncDecl fn;
        fn.id = "fn_ans";
        fn.name = "ans";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Pure;
        fn.body.push_back(Stmt::Return{Expr::make_i32(7)});
        mod.functions.push_back(std::move(fn));

        const auto ver = TelosVerifier::verify(mod);
        CHECK(ver.ok);
        if (ver.verified.has_value()) {
            const MutationAuditReport rep =
                TelosLlvmBackend::audit_mutations_jit(*ver.verified, {}, bad_cg);
            CHECK(!rep.ok);
            CHECK(has_diag_code(rep.diagnostics, "JitExecutionError"));
            CHECK(rep.survived_ambiguities == 0);
        }
    }
}

// (d) U8 scalar function mutation & witness evaluation (both u8 params and u8 return)
void test_u8_scalar_mutation_and_witness() {
    TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "u8_mut_mod";

    // u8 params -> bool return: Eq -> Neq + ret_zero -> false
    FuncDecl fn_eq;
    fn_eq.id = "fn_u8_eq";
    fn_eq.name = "u8_eq";
    fn_eq.export_c = true;
    fn_eq.params = {
        {"a", TelosType{TypeKind::U8}},
        {"b", TelosType{TypeKind::U8}},
    };
    fn_eq.ret_type = TelosType{TypeKind::Bool};
    fn_eq.effects = EffectBits::Pure;
    fn_eq.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Eq, Expr::make_var("a"), Expr::make_var("b")),
    });
    mod.functions.push_back(std::move(fn_eq));

    // u8 params -> u8 return: if (a == b) return a; else return b; (wait: if a==b both equal -> Equivalent!
    // Use (flag == true) -> if (flag) return a; else return b; with Eq -> Neq on (a == c)!)
    FuncDecl fn_pick;
    fn_pick.id = "fn_u8_pick";
    fn_pick.name = "u8_pick";
    fn_pick.export_c = true;
    fn_pick.params = {
        {"a", TelosType{TypeKind::U8}},
        {"b", TelosType{TypeKind::U8}},
        {"sel", TelosType{TypeKind::U8}},
    };
    fn_pick.ret_type = TelosType{TypeKind::U8};
    fn_pick.effects = EffectBits::Pure;
    fn_pick.body.push_back(Stmt::If{
        Expr::make_binary(BinaryOp::Eq, Expr::make_var("sel"), Expr::make_var("a")),
        {Stmt::Return{Expr::make_var("a")}},
        {Stmt::Return{Expr::make_var("b")}},
    });
    mod.functions.push_back(std::move(fn_pick));

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    MutationAuditOptions opts;
    opts.fail_on_ambiguity = true;
    const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);

    CHECK(!rep.ok);
    // fn_u8_eq: rel_flip (Eq->Neq), ret_zero (false) -> 2 mutants
    // fn_u8_pick: rel_flip (Eq->Neq), NO ret_zero for U8 -> 1 mutant
    CHECK(rep.total_mutants == 3);
    CHECK(rep.survived_ambiguities == 3);
    for (const auto& sa : rep.spec_ambiguities) {
        CHECK(!sa.distinguishing_args_json.empty());
        CHECK(!sa.orig_output.empty());
        CHECK(!sa.mutant_output.empty());
        CHECK(sa.orig_output != sa.mutant_output);
    }
}

// (e) While loop: invariants and decreases are NEVER mutated; broken loop killed by Z3
void test_while_invariants_and_decreases_never_mutated() {
    TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "while_mut_mod";

    // fn count_down(n: i32) -> i32
    //   requires n >= 0
    //   ensures result == 0
    // {
    //   let i: i32 = n;
    //   while (i > 0) invariant (i >= 0) decreases (i) {
    //     i = i - 1;
    //   }
    //   return i;
    // }
    FuncDecl fn;
    fn.id = "fn_count_down";
    fn.name = "count_down";
    fn.export_c = true;
    fn.params = {{"n", TelosType{TypeKind::I32}}};
    fn.ret_type = TelosType{TypeKind::I32};
    fn.effects = EffectBits::Pure;
    fn.requires_exprs.push_back(
        Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i32(0)));
    fn.ensures_exprs.push_back(
        Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i32(0)));
    fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_var("n")});
    Stmt::While loop;
    loop.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("i"), Expr::make_i32(0));
    loop.invariants.push_back(
        Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i32(0)));
    loop.decreases = Expr::make_var("i");
    loop.body.push_back(Stmt::Assign{
        "i", Expr::make_binary(BinaryOp::Sub, Expr::make_var("i"), Expr::make_i32(1))});
    fn.body.push_back(Stmt{std::move(loop)});
    fn.body.push_back(Stmt::Return{Expr::make_var("i")});
    mod.functions.push_back(std::move(fn));

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified);
    CHECK(rep.ok);
    CHECK(rep.total_mutants >= 4);
    CHECK(rep.killed_by_contract >= 3);
    for (const auto& sa : rep.spec_ambiguities) {
        CHECK(sa.json_path.find(".invariants") == std::string::npos);
        CHECK(sa.json_path.find(".decreases") == std::string::npos);
    }
    for (const auto& cw : rep.contract_weaknesses) {
        CHECK(cw.json_path.find(".invariants") == std::string::npos);
        CHECK(cw.json_path.find(".decreases") == std::string::npos);
    }
}

// (f) Non-scalar (Struct + Result/Match) fails closed on scalar oracle without crashing
void test_non_scalar_struct_match_fails_closed() {
    TelosModule mod;
    mod.ir_version = 3;
    mod.module_name = "struct_match_mut_mod";

    mod.structs.push_back(StructDecl{
        "Point",
        {{"x", TelosType{TypeKind::I32}}, {"y", TelosType{TypeKind::I32}}},
    });

    // fn unwrap_or_zero(r: result<i32, i32>) -> i32
    //   ensures true-ish? No, weak: no ensures, just verifies clean mutation & fail-closed oracle
    FuncDecl fn1;
    fn1.id = "fn_point_x";
    fn1.name = "point_x";
    fn1.export_c = true;
    fn1.params = {{"p", TelosType::make_struct("Point")}};
    fn1.ret_type = TelosType{TypeKind::I32};
    fn1.effects = EffectBits::Pure;
    fn1.ensures_exprs.push_back(Expr::make_binary(
        BinaryOp::Eq,
        Expr::make_var("result"),
        Expr::make_field_get(Expr::make_var("p"), "x")));
    fn1.body.push_back(Stmt::Return{Expr::make_field_get(Expr::make_var("p"), "x")});
    mod.functions.push_back(std::move(fn1));

    FuncDecl fn2;
    fn2.id = "fn_unwrap_res";
    fn2.name = "unwrap_res";
    fn2.export_c = true;
    fn2.params = {{"r", TelosType::make_result(TelosType{TypeKind::I32}, TelosType{TypeKind::I32})}};
    fn2.ret_type = TelosType{TypeKind::I32};
    fn2.effects = EffectBits::Pure;
    Stmt::Match m;
    m.scrutinee = Expr::make_var("r");
    m.arms.push_back(MatchArm{"Ok", "v", {Stmt::Return{Expr::make_var("v")}}});
    m.arms.push_back(MatchArm{"Err", "e", {Stmt::Return{Expr::make_i32(1)}}});
    fn2.body.push_back(Stmt{std::move(m)});
    mod.functions.push_back(std::move(fn2));

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified);
    CHECK(rep.ok);
    // fn_point_x's ret_zero is killed by Z3 contract on struct field!
    CHECK(rep.killed_by_contract >= 1);
    // fn_unwrap_res has surviving mutants with empty witness (non-scalar param -> oracle fails closed)
    CHECK(rep.survived_ambiguities >= 1);
    for (const auto& sa : rep.spec_ambiguities) {
        CHECK(sa.function_id == "fn_unwrap_res");
        CHECK(sa.distinguishing_args_json.empty());
        CHECK(sa.orig_output.empty());
        CHECK(sa.mutant_output.empty());
    }
}

// (g) Short-circuit (y != 0) && (x / y > 0) + sequential requires safety in equivalence oracle
void test_short_circuit_and_div_safety() {
    TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "short_circuit_div_mod";

    // requires[0]: y != 0
    // requires[1]: x > INT32_MIN && (x / y >= 0)  (div0 & overflow guarded by prior requires!)
    // body: if ((y != 0) && ((x + 0) / y > 0)) { return 1; } return 0;
    // Mutating (x + 0) -> (x - 0) MUST be proven Equivalent cleanly!
    FuncDecl fn;
    fn.id = "fn_sc_div";
    fn.name = "sc_div";
    fn.export_c = true;
    fn.params = {
        {"x", TelosType{TypeKind::I32}},
        {"y", TelosType{TypeKind::I32}},
    };
    fn.ret_type = TelosType{TypeKind::I32};
    fn.effects = EffectBits::Pure;
    fn.requires_exprs.push_back(
        Expr::make_binary(BinaryOp::Neq, Expr::make_var("y"), Expr::make_i32(0)));
    fn.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(
            BinaryOp::Gt,
            Expr::make_var("x"),
            Expr::make_i32(std::numeric_limits<int32_t>::min())),
        Expr::make_binary(
            BinaryOp::Gte,
            Expr::make_binary(BinaryOp::Div, Expr::make_var("x"), Expr::make_var("y")),
            Expr::make_i32(0))));

    Expr cond = Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(BinaryOp::Neq, Expr::make_var("y"), Expr::make_i32(0)),
        Expr::make_binary(
            BinaryOp::Gt,
            Expr::make_binary(
                BinaryOp::Div,
                Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(0)),
                Expr::make_var("y")),
            Expr::make_i32(0)));
    fn.body.push_back(Stmt::If{std::move(cond), {Stmt::Return{Expr::make_i32(1)}}, {}});
    fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
    mod.functions.push_back(std::move(fn));

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const StaticMutationStageResult stage_a = TelosMutator::analyze_static(mod);
    // (x + 0) -> (x - 0) is Equivalent because sequential requires guard y != 0 & x > INT32_MIN!
    CHECK(stage_a.partial_report.equivalent_mutants >= 1);
}

// (h) Impure EffectBits::Io function must NOT execute mutated body in-process during audit_mutations_jit
void test_impure_io_not_executed_in_process() {
    TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "impure_io_mut_mod";

    ExternFuncDecl ext_puts;
    ext_puts.id = "ext_puts";
    ext_puts.c_name = "puts";
    ext_puts.params = {{"s", TelosType{TypeKind::StrZ}}};
    ext_puts.ret_type = TelosType{TypeKind::I32};
    ext_puts.effects = EffectBits::Io;
    mod.externs.push_back(std::move(ext_puts));

    FuncDecl fn;
    fn.id = "fn_noisy";
    fn.name = "noisy";
    fn.export_c = true;
    fn.params = {{"x", TelosType{TypeKind::I32}}};
    fn.ret_type = TelosType{TypeKind::I32};
    fn.effects = EffectBits::Io;
    fn.body.push_back(Stmt::ExprStmt{
        Expr::make_call("ext_puts", {Expr::make_str_z("MUTATOR_SHOULD_NOT_RUN_IO")}),
    });
    fn.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(1)),
    });
    mod.functions.push_back(std::move(fn));

    mod.tests.push_back(TestDecl{
        "test_noisy",
        "fn_noisy",
        {Expr::make_i32(5)},
        Expr::make_i32(6),
        false,
    });

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    // Capture stdout during audit_mutations_jit to prove puts() was NEVER executed in-process!
    std::fflush(stdout);
    const int saved_stdout = dup(STDOUT_FILENO);
    int pipe_fds[2] = {-1, -1};
    CHECK(saved_stdout >= 0);
    CHECK(pipe(pipe_fds) == 0);

    MutationAuditReport rep;
    if (saved_stdout >= 0 && pipe_fds[0] >= 0 && pipe_fds[1] >= 0) {
        dup2(pipe_fds[1], STDOUT_FILENO);
        close(pipe_fds[1]);

        MutationAuditOptions opts;
        opts.fail_on_ambiguity = true;
        rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);

        std::fflush(stdout);
        dup2(saved_stdout, STDOUT_FILENO);
        close(saved_stdout);

        std::string captured;
        char buf[256];
        ssize_t n = 0;
        while ((n = read(pipe_fds[0], buf, sizeof(buf))) > 0) {
            captured.append(buf, static_cast<size_t>(n));
        }
        close(pipe_fds[0]);

        CHECK(captured.find("MUTATOR_SHOULD_NOT_RUN_IO") == std::string::npos);
        CHECK(captured.empty());
    }

    CHECK(!rep.ok);
    CHECK(rep.survived_ambiguities >= 1);
    CHECK(rep.killed_by_test == 0);
    CHECK(has_diag_code(rep.diagnostics, "SpecAmbiguity"));
    for (const auto& sa : rep.spec_ambiguities) {
        CHECK(sa.orig_output.empty());
        CHECK(sa.mutant_output.empty());
    }
}

// (i) UnaryOp::BitNot (~x) equivalence & distinguishing witness:
//     - ~0 == -1 != 0 (NOT mis-evaluated as -0 == 0 -> NOT falsely marked Equivalent!)
//     - ~(x + 0) vs ~(x - 0) over full i32 domain (including INT32_MIN) IS Equivalent
//       (NO spurious bvneg_no_overflow obligation on BitNot!)
void test_bitnot_equivalence_and_witness() {
    // 1. requires (x == 0), body: return ~x;
    //    RetZero mutates to `return 0;`. Under the old -x bug, -0 == 0 falsely classified as Equivalent!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "bitnot_zero_mut_mod";

        FuncDecl fn;
        fn.id = "fn_bitnot_zero";
        fn.name = "bitnot_zero";
        fn.export_c = true;
        fn.params = {{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Pure;
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("x"), Expr::make_i32(0)));
        fn.body.push_back(Stmt::Return{Expr::make_unary(UnaryOp::BitNot, Expr::make_var("x"))});
        mod.functions.push_back(std::move(fn));

        const auto ver = TelosVerifier::verify(mod);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            MutationAuditOptions opts;
            opts.fail_on_ambiguity = true;
            const MutationAuditReport rep =
                TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);
            CHECK(!rep.ok);
            CHECK(rep.total_mutants == 1);
            CHECK(rep.equivalent_mutants == 0);
            CHECK(rep.survived_ambiguities == 1);
            CHECK(has_diag_code(rep.diagnostics, "SpecAmbiguity"));
            if (!rep.spec_ambiguities.empty()) {
                const auto& sa = rep.spec_ambiguities.front();
                CHECK(sa.operator_name == "ret_zero");
                CHECK(!sa.distinguishing_args_json.empty());
                CHECK(sa.orig_output == "-1");
                CHECK(sa.mutant_output == "0");
            }
        }
    }

    // 2. Unconstrained x: i32 (includes INT32_MIN), body: return ~(x + 0);
    //    - ArithSwap (x + 0 -> x - 0) MUST be proven Equivalent (no bogus bvneg_no_overflow on ~)
    //    - RetZero (return 0) MUST survive with a real distinguishing witness (orig != mutant)
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "bitnot_equiv_mut_mod";

        FuncDecl fn;
        fn.id = "fn_bitnot_add0";
        fn.name = "bitnot_add0";
        fn.export_c = true;
        fn.params = {{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Pure;
        fn.body.push_back(Stmt::Return{Expr::make_unary(
            UnaryOp::BitNot,
            Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(0)))});
        mod.functions.push_back(std::move(fn));

        const auto ver = TelosVerifier::verify(mod);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            MutationAuditOptions opts;
            opts.fail_on_ambiguity = true;
            const MutationAuditReport rep =
                TelosLlvmBackend::audit_mutations_jit(*ver.verified, opts);
            CHECK(!rep.ok);
            CHECK(rep.equivalent_mutants == 1);
            CHECK(rep.survived_ambiguities >= 1);
            bool saw_ret_zero = false;
            for (const auto& sa : rep.spec_ambiguities) {
                CHECK(!sa.distinguishing_args_json.empty());
                CHECK(!sa.orig_output.empty());
                CHECK(!sa.mutant_output.empty());
                CHECK(sa.orig_output != sa.mutant_output);
                if (sa.operator_name == "ret_zero") {
                    saw_ret_zero = true;
                }
            }
            CHECK(saw_ret_zero);
        }
    }
}

// (j) Forwarding strict_concurrency = false into MutationAuditOptions & Stage A mutator:
//     A module with a waived AB/BA deadlock + weak scalar function must NOT falsely inflate
//     killed_by_contract to 100% due to the waived deadlock; it must still surface SpecAmbiguity.
void test_strict_concurrency_flag_forwarded_to_mutation_stage_a() {
    TelosModule mod;
    mod.ir_version = 4;
    mod.module_name = "deadlock_plus_weak_fn_mut_mod";

    mod.globals.push_back(GlobalDecl{
        "g:m_a", "m_a", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});
    mod.globals.push_back(GlobalDecl{
        "g:m_b", "m_b", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});

    FuncDecl fab;
    fab.id = "fn_worker_ab";
    fab.name = "worker_ab";
    fab.export_c = true;
    fab.effects = EffectBits::Lock;
    fab.ret_type = TelosType{TypeKind::Void};
    fab.body.push_back(Stmt::make_with_lock(
        Expr::make_var("m_a"), "ga",
        {Stmt::make_with_lock(
            Expr::make_var("m_b"), "gb",
            {Stmt::make_deref_assign("ga", Expr::make_i64(1)),
             Stmt::make_deref_assign("gb", Expr::make_i64(2))})}));
    mod.functions.push_back(std::move(fab));

    FuncDecl fba;
    fba.id = "fn_worker_ba";
    fba.name = "worker_ba";
    fba.export_c = true;
    fba.effects = EffectBits::Lock;
    fba.ret_type = TelosType{TypeKind::Void};
    fba.body.push_back(Stmt::make_with_lock(
        Expr::make_var("m_b"), "gb",
        {Stmt::make_with_lock(
            Expr::make_var("m_a"), "ga",
            {Stmt::make_deref_assign("gb", Expr::make_i64(3)),
             Stmt::make_deref_assign("ga", Expr::make_i64(4))})}));
    mod.functions.push_back(std::move(fba));

    // Weak scalar function: ensures result > -200 (far too weak to pin x + 1!)
    FuncDecl fweak;
    fweak.id = "fn_weak_inc";
    fweak.name = "weak_inc";
    fweak.export_c = true;
    fweak.params = {{"x", TelosType{TypeKind::I32}}};
    fweak.ret_type = TelosType{TypeKind::I32};
    fweak.effects = EffectBits::Pure;
    fweak.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(-100)),
        Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(100))));
    fweak.ensures_exprs.push_back(
        Expr::make_binary(BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(-200)));
    fweak.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(1))});
    mod.functions.push_back(std::move(fweak));

    // Default verification MUST reject the AB/BA deadlock
    const auto strict_ver = TelosVerifier::verify(mod);
    CHECK(!strict_ver.ok);
    CHECK(has_diag_code(strict_ver.diagnostics, "ConcurrencyViolation"));

    // Relaxed verification (strict_concurrency = false) succeeds
    TelosVerifyOptions vopts;
    vopts.strict_concurrency = false;
    const auto ver = TelosVerifier::verify(mod, vopts);
    CHECK(ver.ok && ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    // Auditing fn_weak_inc with strict_concurrency = false must NOT falsely kill mutants via deadlock!
    MutationAuditOptions mopts;
    mopts.fn_filter = "fn_weak_inc";
    mopts.strict_concurrency = false;
    mopts.fail_on_ambiguity = true;
    const MutationAuditReport rep = TelosLlvmBackend::audit_mutations_jit(*ver.verified, mopts);

    CHECK(!rep.ok);
    CHECK(rep.total_mutants >= 3);
    CHECK(rep.killed_by_contract == 0);
    CHECK(rep.survived_ambiguities == rep.total_mutants - rep.equivalent_mutants);
    CHECK(rep.mutation_score_pct < 100.0);
    CHECK(has_diag_code(rep.diagnostics, "SpecAmbiguity"));
    for (const auto& sa : rep.spec_ambiguities) {
        CHECK(sa.function_id == "fn_weak_inc");
        CHECK(!sa.distinguishing_args_json.empty());
        CHECK(!sa.orig_output.empty());
        CHECK(!sa.mutant_output.empty());
        CHECK(sa.orig_output != sa.mutant_output);
    }

    // Whole-module audit with strict_concurrency = false must also surface SpecAmbiguity on fn_weak_inc
    MutationAuditOptions all_opts;
    all_opts.strict_concurrency = false;
    all_opts.fail_on_ambiguity = true;
    const MutationAuditReport all_rep =
        TelosLlvmBackend::audit_mutations_jit(*ver.verified, all_opts);
    CHECK(!all_rep.ok);
    CHECK(all_rep.survived_ambiguities >= 3);
    CHECK(all_rep.mutation_score_pct < 100.0);
    CHECK(has_diag_code(all_rep.diagnostics, "SpecAmbiguity"));
    bool found_weak_ambiguity = false;
    for (const auto& sa : all_rep.spec_ambiguities) {
        if (sa.function_id == "fn_weak_inc") {
            found_weak_ambiguity = true;
            break;
        }
    }
    CHECK(found_weak_ambiguity);
}

}  // namespace

int main() {
    test_weak_abs_spec_ambiguity();
    test_test_killed_abs_contract_weakness();
    test_contract_tight_abs_100pct_contract_killed();
    test_equivalent_mutant_filtering();
    test_bounded_max_mutants_and_fn_filter();
    test_bool_and_i64_operators();
    test_stage_a_zero_llvm_static_analysis();
    test_zero_arg_scalar_witness();
    test_contractless_wrapping_not_equivalent();
    test_jit_infra_error_fail_closed();
    test_u8_scalar_mutation_and_witness();
    test_while_invariants_and_decreases_never_mutated();
    test_non_scalar_struct_match_fails_closed();
    test_short_circuit_and_div_safety();
    test_impure_io_not_executed_in_process();
    test_bitnot_equivalence_and_witness();
    test_strict_concurrency_flag_forwarded_to_mutation_stage_a();

    std::cout << "test_telos_mutation: " << g_pass << " passed, " << g_fail << " failed\n";
    return g_fail == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
