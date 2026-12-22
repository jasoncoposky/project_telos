#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/mutator.hpp"
#include "telos/verifier.hpp"

#include <nlohmann/json.hpp>

#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <string_view>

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
        if (!cand.distinguishing_args.empty() && !cand.distinguishing_args_json.empty()) {
            saw_witness = true;
        }
    }
    CHECK(saw_witness);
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

    std::cout << "test_telos_mutation: " << g_pass << " passed, " << g_fail << " failed\n";
    return g_fail == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
