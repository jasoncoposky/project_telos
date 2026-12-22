#include "telos/ir.hpp"
#include "telos/module_index.hpp"
#include "telos/vc_prover.hpp"
#include "telos/verifier.hpp"

#include "dendron/synth.hpp"

#include <nlohmann/json.hpp>

#include <algorithm>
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

const dendron::synth::RepairDiagnostic* find_diag(
    const std::vector<dendron::synth::RepairDiagnostic>& diags,
    std::string_view code) {
    for (const auto& d : diags) {
        if (d.code == code) {
            return &d;
        }
    }
    return nullptr;
}

telos::TelosModule make_v2_module(telos::FuncDecl fn) {
    telos::TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "vc_test_mod";
    mod.functions.push_back(std::move(fn));
    return mod;
}

telos::FuncDecl make_abs_i32_fn(bool with_requires) {
    using namespace telos;
    FuncDecl fn;
    fn.id = "fn:abs_i32";
    fn.name = "abs_i32";
    fn.export_c = true;
    fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
    fn.ret_type = TelosType{TypeKind::I32};

    if (with_requires) {
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gt,
            Expr::make_var("x"),
            Expr::make_i32(std::numeric_limits<int32_t>::min())));
    }
    fn.ensures_exprs.push_back(Expr::make_binary(
        BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(0)));

    Stmt::If if_neg;
    if_neg.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(0));
    if_neg.then_body.push_back(Stmt::Return{Expr::make_unary(UnaryOp::Neg, Expr::make_var("x"))});
    if_neg.else_body.push_back(Stmt::Return{Expr::make_var("x")});
    fn.body.push_back(std::move(if_neg));
    return fn;
}

telos::FuncDecl make_safe_div_fn(bool with_nonzero, bool with_no_min_div_neg1) {
    using namespace telos;
    FuncDecl fn;
    fn.id = "fn:safe_div";
    fn.name = "safe_div";
    fn.export_c = true;
    fn.params = {
        ParamDecl{"a", TelosType{TypeKind::I32}},
        ParamDecl{"b", TelosType{TypeKind::I32}},
    };
    fn.ret_type = TelosType{TypeKind::I32};

    if (with_nonzero) {
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Neq, Expr::make_var("b"), Expr::make_i32(0)));
    }
    if (with_no_min_div_neg1) {
        fn.requires_exprs.push_back(Expr::make_unary(
            UnaryOp::Not,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::Eq,
                    Expr::make_var("a"),
                    Expr::make_i32(std::numeric_limits<int32_t>::min())),
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("b"), Expr::make_i32(-1)))));
    }

    fn.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Div, Expr::make_var("a"), Expr::make_var("b")),
    });
    return fn;
}

// ============================================================================
// Test 1: abs_i32 SignedOverflow Counterexample Witness & Repair
// ============================================================================

void test_vc_abs_i32_overflow_witness_and_repair() {
    using namespace telos;
    using dendron::synth::ProofCheckStatus;
    using dendron::synth::SynthStage;

    // 1a. Without requires (x > INT32_MIN) -> SignedOverflow with witness {"x": -2147483648}
    {
        const TelosModule mod = make_v2_module(make_abs_i32_fn(/*with_requires=*/false));
        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.vc_checks_failed >= 1);

        const auto* d = find_diag(res.diagnostics, "SignedOverflow");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            CHECK(!d->witness_json.empty());
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            CHECK(w.contains("x"));
            if (w.contains("x")) {
                CHECK(w["x"].get<int64_t>() == std::numeric_limits<int32_t>::min());
            }
        }
    }

    // 1b. With requires (x > INT32_MIN) -> 100% Proven!
    {
        const TelosModule mod = make_v2_module(make_abs_i32_fn(/*with_requires=*/true));
        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.diagnostics.empty());
        CHECK(res.report.vc_checks_passed > 0);
        CHECK(res.report.vc_checks_failed == 0);
        if (res.verified.has_value()) {
            CHECK(res.verified->certificate().z3_status == ProofCheckStatus::Proven);
            CHECK(!res.verified->certificate().checks.empty());
        }
    }
}

// ============================================================================
// Test 2: safe_div (DivByZero + SignedOverflow) & Short-Circuit Guards
// ============================================================================

void test_vc_safe_div_and_short_circuit() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 2a. Both guards present -> clean proof
    {
        const TelosModule mod = make_v2_module(make_safe_div_fn(true, true));
        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.vc_checks_passed > 0);
        CHECK(res.report.vc_checks_failed == 0);
    }

    // 2b. Missing b != 0 guard -> DivByZero with witness b == 0
    {
        const TelosModule mod = make_v2_module(make_safe_div_fn(false, true));
        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        const auto* d = find_diag(res.diagnostics, "DivByZero");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            CHECK(w.contains("b"));
            if (w.contains("b")) {
                CHECK(w["b"].get<int64_t>() == 0);
            }
        }
    }

    // 2c. Missing INT32_MIN / -1 guard -> SignedOverflow with witness a == INT32_MIN, b == -1
    {
        const TelosModule mod = make_v2_module(make_safe_div_fn(true, false));
        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        const auto* d = find_diag(res.diagnostics, "SignedOverflow");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            CHECK(w.contains("a"));
            CHECK(w.contains("b"));
            if (w.contains("a") && w.contains("b")) {
                CHECK(w["a"].get<int64_t>() == std::numeric_limits<int32_t>::min());
                CHECK(w["b"].get<int64_t>() == -1);
            }
        }
    }

    // 2d. Uncontracted function with unguarded 100 / b STILL catches DivByZero!
    {
        FuncDecl fn;
        fn.id = "fn:unguarded_div";
        fn.name = "unguarded_div";
        fn.export_c = true;
        fn.params = {ParamDecl{"b", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Div, Expr::make_i32(100), Expr::make_var("b")),
        });

        const TelosVerifyOutcome res = TelosVerifier::verify(make_v2_module(std::move(fn)));
        CHECK(!res.ok);
        CHECK(find_diag(res.diagnostics, "DivByZero") != nullptr);
    }

    // 2e. Short-circuit (b != 0) && (100 / b > 5) proves DivByZero-free!
    {
        FuncDecl fn;
        fn.id = "fn:short_circuit_div";
        fn.name = "short_circuit_div";
        fn.export_c = true;
        fn.params = {ParamDecl{"b", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};

        Stmt::If if_s;
        if_s.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Neq, Expr::make_var("b"), Expr::make_i32(0)),
            Expr::make_binary(
                BinaryOp::Gt,
                Expr::make_binary(BinaryOp::Div, Expr::make_i32(100), Expr::make_var("b")),
                Expr::make_i32(5)));
        if_s.then_body.push_back(Stmt::Return{Expr::make_i32(1)});
        if_s.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        fn.body.push_back(std::move(if_s));

        const TelosVerifyOutcome res = TelosVerifier::verify(make_v2_module(std::move(fn)));
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.vc_checks_failed == 0);
    }
}

// ============================================================================
// Test 3: clamp(x, lo, hi) Clean Proof & Buggy Postcondition Counterexample
// ============================================================================

void test_vc_clamp_and_buggy_postcondition() {
    using namespace telos;
    using dendron::synth::SynthStage;

    auto make_clamp = [](bool buggy) {
        FuncDecl fn;
        fn.id = "fn:clamp";
        fn.name = "clamp";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"x", TelosType{TypeKind::I32}},
            ParamDecl{"lo", TelosType{TypeKind::I32}},
            ParamDecl{"hi", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("lo"), Expr::make_var("hi")));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_var("lo")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("result"), Expr::make_var("hi"))));

        Stmt::If if_lo;
        if_lo.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_var("lo"));
        if_lo.then_body.push_back(
            Stmt::Return{Expr::make_var(buggy ? "x" : "lo")});

        Stmt::If if_hi;
        if_hi.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_var("hi"));
        if_hi.then_body.push_back(Stmt::Return{Expr::make_var("hi")});
        if_hi.else_body.push_back(Stmt::Return{Expr::make_var("x")});

        if_lo.else_body.push_back(std::move(if_hi));
        fn.body.push_back(std::move(if_lo));
        return fn;
    };

    // 3a. Correct clamp proves clean
    {
        const TelosVerifyOutcome res = TelosVerifier::verify(make_v2_module(make_clamp(false)));
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.vc_checks_passed > 0);
        CHECK(res.report.vc_checks_failed == 0);
    }

    // 3b. Buggy clamp fails with PostconditionNotMet + concrete witness violating result >= lo
    {
        const TelosVerifyOutcome res = TelosVerifier::verify(make_v2_module(make_clamp(true)));
        CHECK(!res.ok);
        const auto* d = find_diag(res.diagnostics, "PostconditionNotMet");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            CHECK(d->json_path == "$.functions[0].body[0].then_body[0]");
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            CHECK(w.contains("x"));
            CHECK(w.contains("lo"));
            CHECK(w.contains("hi"));
            CHECK(w.contains("result"));
            if (w.contains("x") && w.contains("lo") && w.contains("hi") && w.contains("result")) {
                const int64_t x = w["x"].get<int64_t>();
                const int64_t lo = w["lo"].get<int64_t>();
                const int64_t hi = w["hi"].get<int64_t>();
                const int64_t ret = w["result"].get<int64_t>();
                CHECK(lo <= hi);
                CHECK(x < lo);
                CHECK(ret == x);
                CHECK(ret < lo);
            }
        }
    }
}

// ============================================================================
// Test 4: Verified While Loop (sum_to) & All Loop Failure Diagnostics
// ============================================================================

void test_vc_verified_while_sum_to_and_loop_failures() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 4a. sum_to(n) with exact closed-form invariant 2 * acc == i * (i + 1) -> PROVEN, loops_proved == 1
    {
        FuncDecl fn;
        fn.id = "fn:sum_to";
        fn.name = "sum_to";
        fn.export_c = true;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};

        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i32(0), Expr::make_var("n")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i32(1000))));

        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::Eq,
                Expr::make_binary(BinaryOp::Mul, Expr::make_i32(2), Expr::make_var("result")),
                Expr::make_binary(
                    BinaryOp::Mul,
                    Expr::make_var("n"),
                    Expr::make_binary(BinaryOp::Add, Expr::make_var("n"), Expr::make_i32(1)))),
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(0))));

        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});

        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i32(0), Expr::make_var("i")),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("n"))),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i32(0), Expr::make_var("acc")),
                Expr::make_binary(
                    BinaryOp::Eq,
                    Expr::make_binary(BinaryOp::Mul, Expr::make_i32(2), Expr::make_var("acc")),
                    Expr::make_binary(
                        BinaryOp::Mul,
                        Expr::make_var("i"),
                        Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1)))))));

        std::vector<Stmt> body;
        body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1))});
        body.push_back(Stmt::Assign{
            "acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_var("i"))});

        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            std::move(invs),
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
            std::move(body)));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});

        const TelosVerifyOutcome res = TelosVerifier::verify(make_v2_module(std::move(fn)));
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.diagnostics.empty());
        CHECK(res.report.loops_proved == 1);
        CHECK(res.report.vc_checks_passed > 0);
        CHECK(res.report.vc_checks_failed == 0);
    }

    // 4b. MissingLoopInvariant & MissingLoopDecreases
    {
        FuncDecl fn;
        fn.id = "fn:missing_loop_spec";
        fn.name = "missing_loop_spec";
        fn.export_c = true;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            {},
            std::nullopt,
            {Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1))}}));
        fn.body.push_back(Stmt::Return{Expr::make_var("i")});

        const VcProofSummary vc = TelosVcProver::verify_module(make_v2_module(std::move(fn)));
        CHECK(vc.checks_failed >= 2);
        CHECK(vc.loops_proved == 0);
        const auto* d_inv = find_diag(vc.diagnostics, "MissingLoopInvariant");
        const auto* d_dec = find_diag(vc.diagnostics, "MissingLoopDecreases");
        CHECK(d_inv != nullptr);
        CHECK(d_dec != nullptr);
        if (d_inv != nullptr) {
            CHECK(d_inv->json_path == "$.functions[0].body[1]");
            CHECK(d_inv->stage == SynthStage::FormalProof);
        }
        if (d_dec != nullptr) {
            CHECK(d_dec->json_path == "$.functions[0].body[1]");
        }
    }

    // 4c. LoopInvariantInit failure + witness
    {
        FuncDecl fn;
        fn.id = "fn:bad_inv_init";
        fn.name = "bad_inv_init";
        fn.export_c = true;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i32(0)));
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(-1)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            {Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i32(0))},
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
            {Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1))}}));
        fn.body.push_back(Stmt::Return{Expr::make_var("i")});

        const VcProofSummary vc = TelosVcProver::verify_module(make_v2_module(std::move(fn)));
        CHECK(vc.loops_proved == 0);
        const auto* d = find_diag(vc.diagnostics, "LoopInvariantInit");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.functions[0].body[1].invariants[0]");
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            CHECK(w.contains("i"));
            if (w.contains("i")) {
                CHECK(w["i"].get<int64_t>() == -1);
            }
        }
    }

    // 4d. LoopInvariantPreserved failure + witness
    {
        FuncDecl fn;
        fn.id = "fn:bad_inv_pres";
        fn.name = "bad_inv_pres";
        fn.export_c = true;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i32(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i32(100))));
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            {Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i32(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("n")))},
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
            // Bug: increments i by 2, violating i <= n when i == n - 1!
            {Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(2))}}));
        fn.body.push_back(Stmt::Return{Expr::make_var("i")});

        const VcProofSummary vc = TelosVcProver::verify_module(make_v2_module(std::move(fn)));
        CHECK(vc.loops_proved == 0);
        const auto* d = find_diag(vc.diagnostics, "LoopInvariantPreserved");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.functions[0].body[1].invariants[0]");
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            CHECK(w.contains("i"));
            CHECK(w.contains("n"));
            if (w.contains("i") && w.contains("n")) {
                CHECK(w["i"].get<int64_t>() == w["n"].get<int64_t>() - 1);
            }
        }
    }

    // 4e. LoopTermination failure (non-decreasing) + witness
    {
        FuncDecl fn;
        fn.id = "fn:bad_term_nondec";
        fn.name = "bad_term_nondec";
        fn.export_c = true;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i32(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i32(100))));
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            {Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i32(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("n")))},
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
            // Bug: i does not change!
            {Stmt::Assign{"i", Expr::make_var("i")}}));
        fn.body.push_back(Stmt::Return{Expr::make_var("i")});

        const VcProofSummary vc = TelosVcProver::verify_module(make_v2_module(std::move(fn)));
        CHECK(vc.loops_proved == 0);
        const auto* d = find_diag(vc.diagnostics, "LoopTermination");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.functions[0].body[1].decreases");
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            CHECK(w.contains("i"));
            CHECK(w.contains("n"));
            if (w.contains("i") && w.contains("n")) {
                CHECK(w["i"].get<int64_t>() < w["n"].get<int64_t>());
            }
        }
    }

    // 4f. LoopTermination failure (negative decreases variant) + witness
    {
        FuncDecl fn;
        fn.id = "fn:bad_term_neg";
        fn.name = "bad_term_neg";
        fn.export_c = true;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i32(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i32(100))));
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            {Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i32(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("n")))},
            // Bug: decreases expression is negative (-1 - i)
            Expr::make_binary(BinaryOp::Sub, Expr::make_i32(-1), Expr::make_var("i")),
            {Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1))}}));
        fn.body.push_back(Stmt::Return{Expr::make_var("i")});

        const VcProofSummary vc = TelosVcProver::verify_module(make_v2_module(std::move(fn)));
        CHECK(vc.loops_proved == 0);
        const auto* d = find_diag(vc.diagnostics, "LoopTermination");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.functions[0].body[1].decreases");
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            CHECK(w.contains("i"));
            CHECK(w.contains("n"));
            if (w.contains("i") && w.contains("n")) {
                CHECK(w["i"].get<int64_t>() < w["n"].get<int64_t>());
            }
        }
    }
}

// ============================================================================
// Test 5: Modular Interprocedural Calls (Internal Callee & Extern Contracts)
// ============================================================================

void test_vc_modular_interprocedural_calls() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 5a. Unprotected call to safe_div -> PreconditionNotMet + witness
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "call_mod";
        mod.functions.push_back(make_safe_div_fn(true, true));

        FuncDecl caller;
        caller.id = "fn:caller_bad";
        caller.name = "caller_bad";
        caller.export_c = true;
        caller.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        caller.ret_type = TelosType{TypeKind::I32};
        caller.body.push_back(Stmt::Return{
            Expr::make_call("fn:safe_div", {Expr::make_var("a"), Expr::make_var("b")}),
        });
        mod.functions.push_back(std::move(caller));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        const auto* d = find_diag(res.diagnostics, "PreconditionNotMet");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            CHECK(!d->witness_json.empty());
        }
    }

    // 5b. Guarded call to safe_div -> PROVEN!
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "call_mod_ok";
        mod.functions.push_back(make_safe_div_fn(true, true));

        FuncDecl caller;
        caller.id = "fn:caller_ok";
        caller.name = "caller_ok";
        caller.export_c = true;
        caller.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        caller.ret_type = TelosType{TypeKind::I32};

        Stmt::If guard;
        guard.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Neq, Expr::make_var("b"), Expr::make_i32(0)),
            Expr::make_unary(
                UnaryOp::Not,
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(
                        BinaryOp::Eq,
                        Expr::make_var("a"),
                        Expr::make_i32(std::numeric_limits<int32_t>::min())),
                    Expr::make_binary(BinaryOp::Eq, Expr::make_var("b"), Expr::make_i32(-1)))));
        guard.then_body.push_back(Stmt::Return{
            Expr::make_call("fn:safe_div", {Expr::make_var("a"), Expr::make_var("b")}),
        });
        guard.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        caller.body.push_back(std::move(guard));
        mod.functions.push_back(std::move(caller));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.vc_checks_failed == 0);
    }

    // 5c. ExternFuncDecl with requires/ensures lets caller prove ensures result >= 0 modularly!
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "extern_contract_mod";

        ExternFuncDecl ext;
        ext.id = "extern:abs32";
        ext.c_name = "abs";
        ext.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        ext.ret_type = TelosType{TypeKind::I32};
        ext.effects = EffectBits::Pure;
        ext.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gt,
            Expr::make_var("x"),
            Expr::make_i32(std::numeric_limits<int32_t>::min())));
        ext.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(0)));
        mod.externs.push_back(std::move(ext));

        FuncDecl wrapper;
        wrapper.id = "fn:nonneg_abs";
        wrapper.name = "nonneg_abs";
        wrapper.export_c = true;
        wrapper.params = {ParamDecl{"v", TelosType{TypeKind::I32}}};
        wrapper.ret_type = TelosType{TypeKind::I32};
        wrapper.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gt,
            Expr::make_var("v"),
            Expr::make_i32(std::numeric_limits<int32_t>::min())));
        wrapper.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(0)));
        wrapper.body.push_back(Stmt::Return{
            Expr::make_call("extern:abs32", {Expr::make_var("v")}),
        });
        mod.functions.push_back(std::move(wrapper));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.vc_checks_passed > 0);
        CHECK(res.report.vc_checks_failed == 0);
    }
}

// ============================================================================
// Test 6: Vacuity, Tautology, Direct & Mutual Recursion, and i64 Bitvectors
// ============================================================================

void test_vc_vacuity_tautology_recursion_and_i64() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 6a. Vacuous precondition (requires false) -> VacuousPrecondition
    {
        FuncDecl fn;
        fn.id = "fn:vacuous";
        fn.name = "vacuous";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(Expr::make_bool(false));
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        const TelosVerifyOutcome res = TelosVerifier::verify(make_v2_module(std::move(fn)));
        CHECK(!res.ok);
        const auto* d = find_diag(res.diagnostics, "VacuousPrecondition");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            CHECK(d->json_path == "$.functions[0].requires");
        }
    }

    // 6b. Tautological postcondition (ensures true) -> TautologicalPostcondition (unless disabled)
    {
        FuncDecl fn;
        fn.id = "fn:taut";
        fn.name = "taut";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.ensures_exprs.push_back(Expr::make_bool(true));
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        const TelosModule mod = make_v2_module(std::move(fn));
        const TelosVerifyOutcome strict_res = TelosVerifier::verify(mod);
        CHECK(!strict_res.ok);
        const auto* d = find_diag(strict_res.diagnostics, "TautologicalPostcondition");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            CHECK(d->json_path == "$.functions[0].ensures");
        }

        TelosVerifyOptions lenient_opts;
        lenient_opts.strict_tautological_ensures = false;
        const TelosVerifyOutcome lenient_res = TelosVerifier::verify(mod, lenient_opts);
        CHECK(lenient_res.ok);
    }

    // 6c. Direct self-recursion -> RecursionUnsupported
    {
        FuncDecl fn;
        fn.id = "fn:self_rec";
        fn.name = "self_rec";
        fn.export_c = true;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i32(0)));
        Stmt::If base;
        base.cond = Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i32(0));
        base.then_body.push_back(Stmt::Return{Expr::make_i32(0)});
        base.else_body.push_back(Stmt::Return{
            Expr::make_call("fn:self_rec", {Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_i32(1))}),
        });
        fn.body.push_back(std::move(base));

        const TelosVerifyOutcome res = TelosVerifier::verify(make_v2_module(std::move(fn)));
        CHECK(!res.ok);
        const auto* d = find_diag(res.diagnostics, "RecursionUnsupported");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
        }
    }

    // 6d. 2-function mutual recursion -> RecursionUnsupported
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "mutual_rec_mod";

        FuncDecl even_fn;
        even_fn.id = "fn:is_even";
        even_fn.name = "is_even";
        even_fn.export_c = true;
        even_fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        even_fn.ret_type = TelosType{TypeKind::Bool};
        {
            Stmt::If s;
            s.cond = Expr::make_binary(BinaryOp::Eq, Expr::make_var("n"), Expr::make_i32(0));
            s.then_body.push_back(Stmt::Return{Expr::make_bool(true)});
            s.else_body.push_back(Stmt::Return{Expr::make_call(
                "fn:is_odd", {Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_i32(1))})});
            even_fn.body.push_back(std::move(s));
        }

        FuncDecl odd_fn;
        odd_fn.id = "fn:is_odd";
        odd_fn.name = "is_odd";
        odd_fn.export_c = false;
        odd_fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        odd_fn.ret_type = TelosType{TypeKind::Bool};
        {
            Stmt::If s;
            s.cond = Expr::make_binary(BinaryOp::Eq, Expr::make_var("n"), Expr::make_i32(0));
            s.then_body.push_back(Stmt::Return{Expr::make_bool(false)});
            s.else_body.push_back(Stmt::Return{Expr::make_call(
                "fn:is_even", {Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_i32(1))})});
            odd_fn.body.push_back(std::move(s));
        }

        mod.functions.push_back(std::move(even_fn));
        mod.functions.push_back(std::move(odd_fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(find_diag(res.diagnostics, "RecursionUnsupported") != nullptr);
    }

    // 6e. i64 negation overflow (INT64_MIN witness) & repaired i64 postcondition proof
    {
        auto make_abs_i64 = [](bool with_requires) {
            FuncDecl fn;
            fn.id = "fn:abs_i64";
            fn.name = "abs_i64";
            fn.export_c = true;
            fn.params = {ParamDecl{"x", TelosType{TypeKind::I64}}};
            fn.ret_type = TelosType{TypeKind::I64};
            if (with_requires) {
                fn.requires_exprs.push_back(Expr::make_binary(
                    BinaryOp::Gt,
                    Expr::make_var("x"),
                    Expr::make_i64(std::numeric_limits<int64_t>::min())));
            }
            fn.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)));

            Stmt::If if_neg;
            if_neg.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i64(0));
            if_neg.then_body.push_back(
                Stmt::Return{Expr::make_unary(UnaryOp::Neg, Expr::make_var("x"))});
            if_neg.else_body.push_back(Stmt::Return{Expr::make_var("x")});
            fn.body.push_back(std::move(if_neg));
            return fn;
        };

        const TelosVerifyOutcome fail_res =
            TelosVerifier::verify(make_v2_module(make_abs_i64(false)));
        CHECK(!fail_res.ok);
        const auto* d = find_diag(fail_res.diagnostics, "SignedOverflow");
        CHECK(d != nullptr);
        if (d != nullptr) {
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            CHECK(w.contains("x"));
            if (w.contains("x")) {
                CHECK(w["x"].get<int64_t>() == std::numeric_limits<int64_t>::min());
            }
        }

        const TelosVerifyOutcome ok_res =
            TelosVerifier::verify(make_v2_module(make_abs_i64(true)));
        CHECK(ok_res.ok);
        CHECK(ok_res.verified.has_value());
        CHECK(ok_res.report.vc_checks_failed == 0);
    }

    // 6f. If-continuation merging (z3::ite), param mutation preserving entry_env in ensures,
    //     and check_all_functions_overflow toggle
    {
        FuncDecl fn;
        fn.id = "fn:inc_and_cap";
        fn.name = "inc_and_cap";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i32(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("x"), Expr::make_i32(100))));
        // ensures result >= 0 && result <= 50
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("result"), Expr::make_i32(50))));

        // Mutate parameter x directly and merge via If fallthrough
        fn.body.push_back(Stmt::Assign{
            "x", Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(1))});
        Stmt::If cap;
        cap.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(50));
        cap.then_body.push_back(Stmt::Assign{"x", Expr::make_i32(50)});
        fn.body.push_back(std::move(cap));
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        const TelosVerifyOutcome res = TelosVerifier::verify(make_v2_module(std::move(fn)));
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.vc_checks_failed == 0);
    }

    {
        // Mutating parameter x in body must NOT corrupt entry_env read by ensures (result == old(x) + 1)
        FuncDecl fn;
        fn.id = "fn:bump_param";
        fn.name = "bump_param";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(100)));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_var("result"),
            Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(1))));
        fn.body.push_back(Stmt::Assign{
            "x", Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(1))});
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        const TelosVerifyOutcome res = TelosVerifier::verify(make_v2_module(std::move(fn)));
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.vc_checks_failed == 0);
    }

    {
        // Uncontracted add(a, b) skips overflow by default, catches SignedOverflow when
        // verify_all_functions_overflow = true
        FuncDecl fn;
        fn.id = "fn:raw_add";
        fn.name = "raw_add";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b")),
        });
        const TelosModule mod = make_v2_module(std::move(fn));

        const TelosVerifyOutcome default_res = TelosVerifier::verify(mod);
        CHECK(default_res.ok);

        TelosVerifyOptions all_ovf;
        all_ovf.verify_all_functions_overflow = true;
        const TelosVerifyOutcome strict_res = TelosVerifier::verify(mod, all_ovf);
        CHECK(!strict_res.ok);
        CHECK(find_diag(strict_res.diagnostics, "SignedOverflow") != nullptr);
    }
}

// ============================================================================
// Test 7: Cyclic Contracts, Non-Poisoned Loop Invariants, ProofTimeout & Secondary Paths
// ============================================================================

void test_vc_review_regression_hardening() {
    using namespace telos;
    using dendron::synth::ProofCheckStatus;
    using dendron::synth::SynthStage;

    // 7a. Self-recursive extern contract (extern:self_ext referencing itself in ensures) ->
    //     fail-closed RecursionUnsupported with zero stack overflow
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "cyclic_extern_mod";

        ExternFuncDecl ext;
        ext.id = "extern:self_ext";
        ext.c_name = "self_ext";
        ext.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        ext.ret_type = TelosType{TypeKind::I32};
        ext.effects = EffectBits::Pure;
        ext.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_var("result"),
            Expr::make_call("extern:self_ext", {Expr::make_var("x")})));
        mod.externs.push_back(std::move(ext));

        FuncDecl caller;
        caller.id = "fn:call_self_ext";
        caller.name = "call_self_ext";
        caller.export_c = true;
        caller.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        caller.ret_type = TelosType{TypeKind::I32};
        caller.body.push_back(
            Stmt::Return{Expr::make_call("extern:self_ext", {Expr::make_var("x")})});
        mod.functions.push_back(std::move(caller));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        const auto* d = find_diag(res.diagnostics, "RecursionUnsupported");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
        }
    }

    // 7b. Non-cyclic fn:caller invoking fn:cyclic whose ensures calls fn:cyclic ->
    //     fail-closed RecursionUnsupported with zero stack overflow
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "cyclic_ensures_caller_mod";

        FuncDecl cyc;
        cyc.id = "fn:cyclic";
        cyc.name = "cyclic";
        cyc.export_c = false;
        cyc.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        cyc.ret_type = TelosType{TypeKind::I32};
        cyc.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_var("result"),
            Expr::make_call("fn:cyclic", {Expr::make_var("x")})));
        cyc.body.push_back(Stmt::Return{Expr::make_var("x")});

        FuncDecl caller;
        caller.id = "fn:caller";
        caller.name = "caller";
        caller.export_c = true;
        caller.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        caller.ret_type = TelosType{TypeKind::I32};
        caller.body.push_back(
            Stmt::Return{Expr::make_call("fn:cyclic", {Expr::make_var("x")})});

        mod.functions.push_back(std::move(cyc));
        mod.functions.push_back(std::move(caller));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        const auto* d = find_diag(res.diagnostics, "RecursionUnsupported");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
        }
    }

    // 7c. Multi-invariant while where invariant[0] fails preservation AND decreases also fails ->
    //     BOTH LoopInvariantPreserved AND LoopTermination MUST be reported (failed inv must NOT
    //     poison after_pc!)
    {
        FuncDecl fn;
        fn.id = "fn:multi_inv_both_fail";
        fn.name = "multi_inv_both_fail";
        fn.export_c = true;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i32(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i32(100))));
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        fn.body.push_back(Stmt::Let{"k", TelosType{TypeKind::I32}, Expr::make_i32(0)});

        // invariant[0]: k == 0 (fails preservation because body sets k = 1, contradicting k == 0!)
        // invariant[1]: 0 <= i && i <= n
        // decreases: n - i (fails termination because i is unchanged!)
        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(BinaryOp::Eq, Expr::make_var("k"), Expr::make_i32(0)));
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i32(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("n"))));

        std::vector<Stmt> wbody;
        wbody.push_back(Stmt::Assign{"k", Expr::make_i32(1)});

        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            std::move(invs),
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
            std::move(wbody)));
        fn.body.push_back(Stmt::Return{Expr::make_var("i")});

        const VcProofSummary vc = TelosVcProver::verify_module(make_v2_module(std::move(fn)));
        CHECK(vc.loops_proved == 0);
        CHECK(find_diag(vc.diagnostics, "LoopInvariantPreserved") != nullptr);
        CHECK(find_diag(vc.diagnostics, "LoopTermination") != nullptr);
    }

    // 7d. Fail-closed ProofTimeout (z3::unknown) on hard nonlinear 64-bit semiprime factoring
    {
        FuncDecl fn;
        fn.id = "fn:hard_semiprime";
        fn.name = "hard_semiprime";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::I64}},
            ParamDecl{"b", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("a"), Expr::make_i64(1)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("a"), Expr::make_i64(2147483647LL))),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("b"), Expr::make_i64(1)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("b"), Expr::make_i64(2147483647LL)))));
        // 2147483647 * 2147483629 = 4611685977767673863 (62-bit semiprime)
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Neq, Expr::make_var("result"), Expr::make_i64(4611685977767673863LL)));
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Mul, Expr::make_var("a"), Expr::make_var("b")),
        });

        const TelosModule mod = make_v2_module(std::move(fn));

        VcProofOptions vc_opts;
        vc_opts.check_overflow = false;
        vc_opts.timeout_ms = 1;
        const VcProofSummary vc = TelosVcProver::verify_module(mod, vc_opts);
        CHECK(vc.checks_failed >= 1);
        CHECK(find_diag(vc.diagnostics, "ProofTimeout") != nullptr);
        const bool has_unknown_check = std::any_of(
            vc.proof_checks.begin(),
            vc.proof_checks.end(),
            [](const dendron::synth::ProofCheckResult& c) {
                return c.status == ProofCheckStatus::Unknown;
            });
        CHECK(has_unknown_check);

        TelosVerifyOptions v_opts;
        v_opts.strict_overflow_checks = false;
        v_opts.smt_timeout_ms = 1;
        const TelosVerifyOutcome res = TelosVerifier::verify(mod, v_opts);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(find_diag(res.diagnostics, "ProofTimeout") != nullptr);
    }

    // 7e. BinaryOp::Or short-circuit safety: (b == 0) || (100 / b > 5) proves DivByZero-free!
    {
        FuncDecl fn;
        fn.id = "fn:short_circuit_or_div";
        fn.name = "short_circuit_or_div";
        fn.export_c = true;
        fn.params = {ParamDecl{"b", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};

        Stmt::If if_s;
        if_s.cond = Expr::make_binary(
            BinaryOp::Or,
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("b"), Expr::make_i32(0)),
            Expr::make_binary(
                BinaryOp::Gt,
                Expr::make_binary(BinaryOp::Div, Expr::make_i32(100), Expr::make_var("b")),
                Expr::make_i32(5)));
        if_s.then_body.push_back(Stmt::Return{Expr::make_i32(1)});
        if_s.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        fn.body.push_back(std::move(if_s));

        const TelosVerifyOutcome res = TelosVerifier::verify(make_v2_module(std::move(fn)));
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.vc_checks_failed == 0);
    }

    // 7f. BinaryOp::Sub & BinaryOp::Mul signed overflow/underflow checks
    {
        FuncDecl fn_sub;
        fn_sub.id = "fn:sub_ovf";
        fn_sub.name = "sub_ovf";
        fn_sub.export_c = true;
        fn_sub.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        fn_sub.ret_type = TelosType{TypeKind::I32};
        fn_sub.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("b"), Expr::make_i32(0)));
        fn_sub.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("a"), Expr::make_var("b")),
        });
        const TelosVerifyOutcome sub_res = TelosVerifier::verify(make_v2_module(std::move(fn_sub)));
        CHECK(!sub_res.ok);
        CHECK(find_diag(sub_res.diagnostics, "SignedOverflow") != nullptr);

        FuncDecl fn_mul;
        fn_mul.id = "fn:mul_ovf";
        fn_mul.name = "mul_ovf";
        fn_mul.export_c = true;
        fn_mul.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        fn_mul.ret_type = TelosType{TypeKind::I32};
        fn_mul.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("a"), Expr::make_i32(0)));
        fn_mul.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Mul, Expr::make_var("a"), Expr::make_var("b")),
        });
        const TelosVerifyOutcome mul_res = TelosVerifier::verify(make_v2_module(std::move(fn_mul)));
        CHECK(!mul_res.ok);
        CHECK(find_diag(mul_res.diagnostics, "SignedOverflow") != nullptr);
    }

    // 7g. Void function with ensures (implicit fallthrough failure & success)
    {
        FuncDecl fn_fail;
        fn_fail.id = "fn:void_ens_fail";
        fn_fail.name = "void_ens_fail";
        fn_fail.export_c = true;
        fn_fail.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn_fail.ret_type = TelosType{TypeKind::Void};
        fn_fail.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i32(0)));
        fn_fail.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)));
        // Empty body -> implicit Void fallthrough; x == 0 violates ensures (x > 0)
        const TelosVerifyOutcome fail_res =
            TelosVerifier::verify(make_v2_module(std::move(fn_fail)));
        CHECK(!fail_res.ok);
        const auto* d = find_diag(fail_res.diagnostics, "PostconditionNotMet");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.functions[0].body");
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            if (w.contains("x")) {
                CHECK(w["x"].get<int64_t>() == 0);
            }
        }

        FuncDecl fn_ok;
        fn_ok.id = "fn:void_ens_ok";
        fn_ok.name = "void_ens_ok";
        fn_ok.export_c = true;
        fn_ok.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn_ok.ret_type = TelosType{TypeKind::Void};
        fn_ok.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)));
        fn_ok.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i32(1)));
        TelosVerifyOptions lenient;
        lenient.strict_tautological_ensures = false;
        const TelosVerifyOutcome ok_res =
            TelosVerifier::verify(make_v2_module(std::move(fn_ok)), lenient);
        CHECK(ok_res.ok);
        CHECK(ok_res.verified.has_value());
    }
}

// ============================================================================
// Test 8: Modular Cross-Module Z3 Contract Proofs & IVcProofCache Invalidation
// ============================================================================

class InMemoryVcProofCache final : public telos::IVcProofCache {
public:
    std::optional<telos::FnProofCacheEntry> lookup(std::string_view key) const override {
        const auto it = entries_.find(std::string(key));
        if (it == entries_.end()) {
            return std::nullopt;
        }
        return it->second;
    }

    void store(std::string_view key, const telos::FnProofCacheEntry& entry) override {
        entries_.insert_or_assign(std::string(key), entry);
    }

    size_t size() const noexcept { return entries_.size(); }

private:
    std::unordered_map<std::string, telos::FnProofCacheEntry> entries_;
};

void test_vc_cross_module_contracts_and_proof_cache() {
    using namespace telos;

    // 8a. Module `math` exports Public struct Pair & Public fn:abs_pos(x > 0) -> result > 0
    //     plus Public fn:pair_sum(p: Pair) with requires p.a >= 0 && p.b >= 0, ensures result >= 0
    TelosModule math_mod;
    math_mod.ir_version = 5;
    math_mod.module_name = "math";
    {
        StructDecl pair;
        pair.name = "Pair";
        pair.visibility = Visibility::Public;
        pair.fields = {
            FieldDecl{"a", TelosType{TypeKind::I32}},
            FieldDecl{"b", TelosType{TypeKind::I32}},
        };
        math_mod.structs.push_back(std::move(pair));

        FuncDecl abs_pos;
        abs_pos.id = "fn:abs_pos";
        abs_pos.name = "abs_pos";
        abs_pos.visibility = Visibility::Public;
        abs_pos.visibility_explicit = true;
        abs_pos.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        abs_pos.ret_type = TelosType{TypeKind::I32};
        abs_pos.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)));
        abs_pos.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(0)));
        abs_pos.body.push_back(Stmt::Return{Expr::make_var("x")});
        math_mod.functions.push_back(std::move(abs_pos));

        FuncDecl pair_first;
        pair_first.id = "fn:pair_first";
        pair_first.name = "pair_first";
        pair_first.visibility = Visibility::Public;
        pair_first.visibility_explicit = true;
        pair_first.params = {ParamDecl{"p", TelosType::make_struct("Pair")}};
        pair_first.ret_type = TelosType{TypeKind::I32};
        pair_first.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gt,
            Expr::make_field_get(Expr::make_var("p"), "a"),
            Expr::make_i32(0)));
        pair_first.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(0)));
        pair_first.body.push_back(Stmt::Return{Expr::make_field_get(Expr::make_var("p"), "a")});
        math_mod.functions.push_back(std::move(pair_first));
    }

    auto make_app_module = [](bool constrain_caller_x, bool local_helper_strict) {
        TelosModule app;
        app.ir_version = 5;
        app.module_name = "app";
        app.imports.push_back(ImportDecl{"math", "m", {}});

        // Local helper function whose contract affects fn:main's proof key
        FuncDecl helper;
        helper.id = "fn:bump";
        helper.name = "bump";
        helper.visibility = Visibility::Private;
        helper.visibility_explicit = true;
        helper.params = {ParamDecl{"v", TelosType{TypeKind::I32}}};
        helper.ret_type = TelosType{TypeKind::I32};
        helper.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("v"), Expr::make_i32(0)));
        helper.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("v"), Expr::make_i32(1000)));
        helper.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte,
            Expr::make_var("result"),
            Expr::make_i32(local_helper_strict ? 1 : 0)));
        helper.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("v"), Expr::make_i32(1))});
        app.functions.push_back(std::move(helper));

        FuncDecl main_fn;
        main_fn.id = "fn:main_entry";
        main_fn.name = "main_entry";
        main_fn.export_c = true;
        main_fn.visibility = Visibility::Public;
        main_fn.visibility_explicit = true;
        main_fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        main_fn.ret_type = TelosType{TypeKind::I32};
        if (constrain_caller_x) {
            main_fn.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)));
            main_fn.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(1000)));
        }
        main_fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(0)));

        // Call local helper + cross-module fn:abs_pos + cross-module fn:pair_first(m::Pair{r, 1})
        main_fn.body.push_back(Stmt::Let{
            "r",
            TelosType{TypeKind::I32},
            Expr::make_call("m::fn:abs_pos", {Expr::make_var("x")}),
        });
        main_fn.body.push_back(Stmt::Let{
            "b",
            TelosType{TypeKind::I32},
            Expr::make_call("fn:bump", {Expr::make_var("x")}),
        });
        main_fn.body.push_back(Stmt::Let{
            "p",
            TelosType::make_struct("m::Pair"),
            Expr::make_struct_init("m::Pair", {Expr::make_var("r"), Expr::make_var("b")}),
        });
        main_fn.body.push_back(Stmt::Return{
            Expr::make_call("m::fn:pair_first", {Expr::make_var("p")}),
        });
        app.functions.push_back(std::move(main_fn));
        return app;
    };

    // 8a-i. Passing caller: proves ensures (result > 0) purely from math's contracts
    {
        const TelosModule app_ok = make_app_module(/*constrain_caller_x=*/true, true);
        const std::unordered_map<std::string, const TelosModule*> avail{
            {"math", &math_mod},
            {"app", &app_ok},
        };
        const ImportBuildResult imp = build_imported_symbol_table(app_ok, avail);
        CHECK(imp.ok);

        const TelosVerifyOutcome res = TelosVerifier::verify_with_imports(app_ok, &imp.table);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.vc_checks_passed > 0);
        CHECK(res.report.vc_checks_failed == 0);
    }

    // 8a-ii. Failing unconstrained caller: fails with PreconditionNotMet + concrete witness (x <= 0)
    {
        const TelosModule app_bad = make_app_module(/*constrain_caller_x=*/false, true);
        const std::unordered_map<std::string, const TelosModule*> avail{
            {"math", &math_mod},
            {"app", &app_bad},
        };
        const ImportBuildResult imp = build_imported_symbol_table(app_bad, avail);
        CHECK(imp.ok);

        const TelosVerifyOutcome res = TelosVerifier::verify_with_imports(app_bad, &imp.table);
        CHECK(!res.ok);
        const auto* d = find_diag(res.diagnostics, "PreconditionNotMet");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(!d->witness_json.empty());
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            CHECK(w.contains("x"));
            if (w.contains("x")) {
                CHECK(w["x"].get<int64_t>() <= 0);
            }
        }
    }

    // 8b. IVcProofCache hit/miss + fail-closed invalidation on opts, body, local helper contract,
    //     and imported module interface_sha256!
    {
        const TelosModule app_ok = make_app_module(/*constrain_caller_x=*/true, true);
        const std::unordered_map<std::string, const TelosModule*> avail{
            {"math", &math_mod},
            {"app", &app_ok},
        };
        const ImportBuildResult imp = build_imported_symbol_table(app_ok, avail);
        CHECK(imp.ok);

        const VcProofOptions opts{};
        const std::string k_base =
            compute_fn_proof_key(app_ok, app_ok.functions[1], opts, &imp.table);
        CHECK(k_base.size() == 64);

        // (1) Flipping opts MUST change proof key
        VcProofOptions opts2 = opts;
        opts2.check_overflow = !opts.check_overflow;
        const std::string k_opts =
            compute_fn_proof_key(app_ok, app_ok.functions[1], opts2, &imp.table);
        CHECK(k_opts != k_base);

        // (2) Changing fn body MUST change proof key
        TelosModule app_body_edit = app_ok;
        app_body_edit.functions[1].body.push_back(Stmt::ExprStmt{Expr::make_i32(0)});
        const std::string k_body =
            compute_fn_proof_key(app_body_edit, app_body_edit.functions[1], opts, &imp.table);
        CHECK(k_body != k_base);

        // (3) Changing local helper's contract MUST change caller's proof key!
        const TelosModule app_helper_contract = make_app_module(true, /*local_helper_strict=*/false);
        const std::string k_local_helper = compute_fn_proof_key(
            app_helper_contract, app_helper_contract.functions[1], opts, &imp.table);
        CHECK(k_local_helper != k_base);

        // (4) Changing imported module's body ONLY keeps interface_sha256 & caller proof key identical!
        TelosModule math_body_only = math_mod;
        math_body_only.functions[0].body.clear();
        math_body_only.functions[0].body.push_back(
            Stmt::Let{"tmp", TelosType{TypeKind::I32}, Expr::make_var("x")});
        math_body_only.functions[0].body.push_back(Stmt::Return{Expr::make_var("tmp")});
        const std::unordered_map<std::string, const TelosModule*> avail_body{
            {"math", &math_body_only},
            {"app", &app_ok},
        };
        const ImportBuildResult imp_body = build_imported_symbol_table(app_ok, avail_body);
        CHECK(imp_body.ok);
        const std::string k_imp_body =
            compute_fn_proof_key(app_ok, app_ok.functions[1], opts, &imp_body.table);
        CHECK(k_imp_body == k_base);

        // (5) Changing imported module's Public contract changes interface_sha256 -> MUST change key!
        TelosModule math_iface_edit = math_mod;
        math_iface_edit.functions[0].requires_exprs[0] =
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(10));
        const std::unordered_map<std::string, const TelosModule*> avail_iface{
            {"math", &math_iface_edit},
            {"app", &app_ok},
        };
        const ImportBuildResult imp_iface = build_imported_symbol_table(app_ok, avail_iface);
        CHECK(imp_iface.ok);
        const std::string k_imp_iface =
            compute_fn_proof_key(app_ok, app_ok.functions[1], opts, &imp_iface.table);
        CHECK(k_imp_iface != k_base);

        // (6) Cache hit/miss behavior in TelosVcProver::verify_module & TelosVerifier::verify_workspace
        InMemoryVcProofCache cache;
        size_t hits = 0;
        size_t misses = 0;
        const VcProofSummary s1 =
            TelosVcProver::verify_module(app_ok, opts, &imp.table, &cache, &hits, &misses);
        CHECK(s1.checks_failed == 0);
        CHECK(s1.checks_passed > 0);
        CHECK(misses == 2);
        CHECK(hits == 0);
        CHECK(cache.size() == 2);

        const VcProofSummary s2 =
            TelosVcProver::verify_module(app_ok, opts, &imp.table, &cache, &hits, &misses);
        CHECK(s2.checks_failed == 0);
        CHECK(s2.checks_passed == s1.checks_passed);
        CHECK(s2.overflow_proved == s1.overflow_proved);
        CHECK(s2.overflow_proved_fn_ids == s1.overflow_proved_fn_ids);
        CHECK(s2.loops_proved_fn_ids == s1.loops_proved_fn_ids);
        CHECK(hits == 2);
        CHECK(misses == 0);

        // Flipping opts forces fresh misses!
        const VcProofSummary s3 =
            TelosVcProver::verify_module(app_ok, opts2, &imp.table, &cache, &hits, &misses);
        CHECK(s3.checks_failed == 0);
        CHECK(misses == 2);
        CHECK(hits == 0);

        // (7) Negative cache test: failing function in app_bad is NEVER cached, and re-running
        //     with the same cache still fails with PreconditionNotMet!
        {
            const TelosModule app_bad = make_app_module(/*constrain_caller_x=*/false, true);
            const std::unordered_map<std::string, const TelosModule*> avail_bad{
                {"math", &math_mod},
                {"app", &app_bad},
            };
            const ImportBuildResult imp_bad = build_imported_symbol_table(app_bad, avail_bad);
            CHECK(imp_bad.ok);

            InMemoryVcProofCache neg_cache;
            size_t bad_hits = 0;
            size_t bad_misses = 0;
            const VcProofSummary fail1 = TelosVcProver::verify_module(
                app_bad, opts, &imp_bad.table, &neg_cache, &bad_hits, &bad_misses);
            CHECK(fail1.checks_failed > 0);
            CHECK(find_diag(fail1.diagnostics, "PreconditionNotMet") != nullptr);
            CHECK(bad_hits == 0);
            CHECK(bad_misses == 2);
            // Only the passing helper fn:bump (1 fn) may be cached; failing fn:main_entry must NOT be cached!
            CHECK(neg_cache.size() == 1);

            const VcProofSummary fail2 = TelosVcProver::verify_module(
                app_bad, opts, &imp_bad.table, &neg_cache, &bad_hits, &bad_misses);
            CHECK(fail2.checks_failed > 0);
            CHECK(find_diag(fail2.diagnostics, "PreconditionNotMet") != nullptr);
            CHECK(bad_hits == 1);
            CHECK(bad_misses == 1);
            CHECK(neg_cache.size() == 1);
        }

        // (8) Negative cache poisoning test: module with a cyclic sibling g (with requires x > 0)
        //     called by fn:caller with violating arg 0; once g's body is fixed to be non-recursive
        //     (same signature & contracts), fn:caller MUST NOT have been poisoned into the cache
        //     and MUST fail with PreconditionNotMet!
        {
            auto make_cyclic_sibling_mod = [](bool g_is_recursive) {
                TelosModule m;
                m.ir_version = 5;
                m.module_name = "cyc_cache_guard";

                FuncDecl g;
                g.id = "fn:g";
                g.name = "g";
                g.visibility = Visibility::Private;
                g.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
                g.ret_type = TelosType{TypeKind::I32};
                g.requires_exprs.push_back(
                    Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)));
                g.ensures_exprs.push_back(
                    Expr::make_binary(BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(0)));
                if (g_is_recursive) {
                    g.body.push_back(
                        Stmt::Return{Expr::make_call("fn:g", {Expr::make_var("x")})});
                } else {
                    g.body.push_back(Stmt::Return{Expr::make_var("x")});
                }
                m.functions.push_back(std::move(g));

                FuncDecl caller;
                caller.id = "fn:caller";
                caller.name = "caller";
                caller.export_c = true;
                caller.visibility = Visibility::Public;
                caller.ret_type = TelosType{TypeKind::I32};
                caller.body.push_back(
                    Stmt::Return{Expr::make_call("fn:g", {Expr::make_i32(0)})});
                m.functions.push_back(std::move(caller));
                return m;
            };

            InMemoryVcProofCache cyc_cache;
            size_t cyc_hits = 0;
            size_t cyc_misses = 0;

            const TelosModule cyclic_mod = make_cyclic_sibling_mod(/*g_is_recursive=*/true);
            const VcProofSummary cyc_res = TelosVcProver::verify_module(
                cyclic_mod, opts, nullptr, &cyc_cache, &cyc_hits, &cyc_misses);
            CHECK(cyc_res.checks_failed > 0);
            CHECK(find_diag(cyc_res.diagnostics, "RecursionUnsupported") != nullptr);
            // fn:caller must NOT be stored into cache while cyclic sibling exists!
            CHECK(cyc_cache.size() == 0);

            const TelosModule fixed_mod = make_cyclic_sibling_mod(/*g_is_recursive=*/false);
            const VcProofSummary fixed_res = TelosVcProver::verify_module(
                fixed_mod, opts, nullptr, &cyc_cache, &cyc_hits, &cyc_misses);
            CHECK(fixed_res.checks_failed > 0);
            CHECK(find_diag(fixed_res.diagnostics, "PreconditionNotMet") != nullptr);
            CHECK(cyc_hits == 0);
        }
    }
}

}  // namespace

int main() {
    test_vc_abs_i32_overflow_witness_and_repair();
    test_vc_safe_div_and_short_circuit();
    test_vc_clamp_and_buggy_postcondition();
    test_vc_verified_while_sum_to_and_loop_failures();
    test_vc_modular_interprocedural_calls();
    test_vc_vacuity_tautology_recursion_and_i64();
    test_vc_review_regression_hardening();
    test_vc_cross_module_contracts_and_proof_cache();

    std::cout << "test_telos_vc: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
