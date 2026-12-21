#include "telos/ir.hpp"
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

}  // namespace

int main() {
    test_vc_abs_i32_overflow_witness_and_repair();
    test_vc_safe_div_and_short_circuit();
    test_vc_clamp_and_buggy_postcondition();
    test_vc_verified_while_sum_to_and_loop_failures();
    test_vc_modular_interprocedural_calls();
    test_vc_vacuity_tautology_recursion_and_i64();

    std::cout << "test_telos_vc: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
