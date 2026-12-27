#include "telos/ir.hpp"
#include "telos/module_index.hpp"
#include "telos/test_engine.hpp"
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

void test_vc_stage2_hardening_regressions() {
    using namespace telos;

    // 9a. Imported contract shadowing & selective-import isolation:
    //     (i) Caller defines local fn:h with same ID/name as unimported helper in lib ->
    //         lib::fn:checked's requires MUST NOT fall through to caller's fn:h (fails closed!).
    {
        TelosModule lib;
        lib.ir_version = 5;
        lib.module_name = "lib_iso";

        FuncDecl lib_h;
        lib_h.id = "fn:h";
        lib_h.name = "h";
        lib_h.visibility = Visibility::Public;
        lib_h.visibility_explicit = true;
        lib_h.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        lib_h.ret_type = TelosType{TypeKind::I32};
        lib_h.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i32(100)));
        lib_h.body.push_back(Stmt::Return{Expr::make_i32(100)});
        lib.functions.push_back(std::move(lib_h));

        FuncDecl checked;
        checked.id = "fn:checked";
        checked.name = "checked";
        checked.visibility = Visibility::Public;
        checked.visibility_explicit = true;
        checked.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        checked.ret_type = TelosType{TypeKind::I32};
        checked.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gt, Expr::make_call("fn:h", {Expr::make_var("x")}), Expr::make_i32(50)));
        checked.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_var("x")));
        checked.body.push_back(Stmt::Return{Expr::make_var("x")});
        lib.functions.push_back(std::move(checked));

        TelosModule app;
        app.ir_version = 5;
        app.module_name = "app_iso";
        // Selective import: ONLY fn:checked (NOT fn:h!)
        app.imports.push_back(ImportDecl{"lib_iso", "li", {"fn:checked"}});

        // Caller defines its own local fn:h that returns 100!
        FuncDecl local_h;
        local_h.id = "fn:h";
        local_h.name = "h";
        local_h.visibility = Visibility::Private;
        local_h.visibility_explicit = true;
        local_h.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        local_h.ret_type = TelosType{TypeKind::I32};
        local_h.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i32(100)));
        local_h.body.push_back(Stmt::Return{Expr::make_i32(100)});
        app.functions.push_back(std::move(local_h));

        FuncDecl caller;
        caller.id = "fn:caller";
        caller.name = "caller";
        caller.export_c = true;
        caller.visibility = Visibility::Public;
        caller.visibility_explicit = true;
        caller.ret_type = TelosType{TypeKind::I32};
        caller.body.push_back(
            Stmt::Return{Expr::make_call("li::fn:checked", {Expr::make_i32(1)})});
        app.functions.push_back(std::move(caller));

        const std::unordered_map<std::string, const TelosModule*> avail{
            {"lib_iso", &lib},
            {"app_iso", &app},
        };
        const ImportBuildResult imp = build_imported_symbol_table(app, avail);
        CHECK(imp.ok);

        const VcProofSummary vc_res = TelosVcProver::verify_module(app, VcProofOptions{}, &imp.table);
        CHECK(vc_res.checks_failed > 0);
        CHECK(find_diag(vc_res.diagnostics, "ProofIncomplete") != nullptr);
    }

    // 9a(ii). Struct & Enum shadowing with reversed field/variant orders:
    //         lib defines PairBox { a: i32, b: i32 } and Kind { Alpha, Beta },
    //         app defines local PairBox { b: i32, a: i32 } and Kind { Beta, Alpha };
    //         lib::fn:first_field's contract MUST resolve lib::PairBox, NOT app's local PairBox!
    {
        TelosModule lib;
        lib.ir_version = 5;
        lib.module_name = "shadow_lib";

        StructDecl lib_box;
        lib_box.name = "PairBox";
        lib_box.visibility = Visibility::Public;
        lib_box.fields = {FieldDecl{"a", TelosType{TypeKind::I32}},
                          FieldDecl{"b", TelosType{TypeKind::I32}}};
        lib.structs.push_back(std::move(lib_box));

        EnumDecl lib_kind;
        lib_kind.name = "Kind";
        lib_kind.visibility = Visibility::Public;
        lib_kind.variants = {VariantDecl{"Alpha", std::nullopt}, VariantDecl{"Beta", std::nullopt}};
        lib.enums.push_back(std::move(lib_kind));

        FuncDecl first_field;
        first_field.id = "fn:first_field";
        first_field.name = "first_field";
        first_field.visibility = Visibility::Public;
        first_field.visibility_explicit = true;
        first_field.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        first_field.ret_type = TelosType{TypeKind::I32};
        first_field.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq, Expr::make_var("result"),
            Expr::make_field_get(
                Expr::make_struct_init("PairBox", {Expr::make_var("x"), Expr::make_i32(0)}),
                "a")));
        first_field.body.push_back(Stmt::Return{Expr::make_var("x")});
        lib.functions.push_back(std::move(first_field));

        FuncDecl is_beta;
        is_beta.id = "fn:is_beta";
        is_beta.name = "is_beta";
        is_beta.visibility = Visibility::Public;
        is_beta.visibility_explicit = true;
        is_beta.params = {ParamDecl{"k", TelosType::make_enum("Kind")}};
        is_beta.ret_type = TelosType{TypeKind::Bool};
        is_beta.body.push_back(Stmt::make_match(
            Expr::make_var("k"),
            {MatchArm{"Alpha", std::nullopt, {Stmt::Return{Expr::make_bool(false)}}},
             MatchArm{"Beta", std::nullopt, {Stmt::Return{Expr::make_bool(true)}}}}));
        lib.functions.push_back(std::move(is_beta));

        TelosModule app;
        app.ir_version = 5;
        app.module_name = "shadow_app";
        app.imports.push_back(ImportDecl{"shadow_lib", "sl", {}});

        // Local struct & enum with SAME names but REVERSED field/variant orders!
        StructDecl local_box;
        local_box.name = "PairBox";
        local_box.visibility = Visibility::Private;
        local_box.fields = {FieldDecl{"b", TelosType{TypeKind::I32}},
                            FieldDecl{"a", TelosType{TypeKind::I32}}};
        app.structs.push_back(std::move(local_box));

        EnumDecl local_kind;
        local_kind.name = "Kind";
        local_kind.visibility = Visibility::Private;
        local_kind.variants = {VariantDecl{"Beta", std::nullopt}, VariantDecl{"Alpha", std::nullopt}};
        app.enums.push_back(std::move(local_kind));

        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.visibility = Visibility::Public;
        main_fn.visibility_explicit = true;
        main_fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_var("x")));
        main_fn.body.push_back(Stmt::Let{
            "is_b", TelosType{TypeKind::Bool},
            Expr::make_call("sl::fn:is_beta", {Expr::make_enum_init("sl::Kind", "Beta")})});
        main_fn.body.push_back(Stmt::ExprStmt{Expr::make_var("is_b")});
        main_fn.body.push_back(Stmt::Return{
            Expr::make_call("sl::fn:first_field", {Expr::make_var("x")})});
        app.functions.push_back(std::move(main_fn));

        const WorkspaceVerifyOutcome res = TelosVerifier::verify_workspace({app, lib});
        CHECK(res.ok);
        CHECK(res.report.vc_checks_failed == 0);
    }

    // 9b. Transitive 3-module types (base -> mid -> app) in TelosVcProver +
    //     compute_fn_proof_key invalidation when base's struct changes!
    {
        auto make_base = [](bool add_y_field) {
            TelosModule base;
            base.ir_version = 5;
            base.module_name = "base_t";
            StructDecl pt;
            pt.name = "Point";
            pt.visibility = Visibility::Public;
            pt.fields.push_back(FieldDecl{"x", TelosType{TypeKind::I32}});
            if (add_y_field) {
                pt.fields.push_back(FieldDecl{"y", TelosType{TypeKind::I32}});
            }
            base.structs.push_back(std::move(pt));
            return base;
        };

        TelosModule mid;
        mid.ir_version = 5;
        mid.module_name = "mid_t";
        mid.imports.push_back(ImportDecl{"base_t", "bt", {}});
        {
            FuncDecl get_x;
            get_x.id = "fn:get_x";
            get_x.name = "get_x";
            get_x.visibility = Visibility::Public;
            get_x.visibility_explicit = true;
            get_x.params = {ParamDecl{"p", TelosType::make_struct("bt::Point")}};
            get_x.ret_type = TelosType{TypeKind::I32};
            get_x.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::Gt, Expr::make_field_get(Expr::make_var("p"), "x"), Expr::make_i32(0)));
            get_x.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(0)));
            get_x.body.push_back(
                Stmt::Return{Expr::make_field_get(Expr::make_var("p"), "x")});
            mid.functions.push_back(std::move(get_x));
        }

        TelosModule app;
        app.ir_version = 5;
        app.module_name = "app_t";
        app.imports.push_back(ImportDecl{"base_t", "bt", {}});
        app.imports.push_back(ImportDecl{"mid_t", "mt", {}});
        {
            FuncDecl use_pt;
            use_pt.id = "fn:use_pt";
            use_pt.name = "use_pt";
            use_pt.export_c = true;
            use_pt.visibility = Visibility::Public;
            use_pt.visibility_explicit = true;
            use_pt.params = {ParamDecl{"v", TelosType{TypeKind::I32}}};
            use_pt.ret_type = TelosType{TypeKind::I32};
            use_pt.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("v"), Expr::make_i32(0)));
            use_pt.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(0)));
            use_pt.body.push_back(Stmt::Let{
                "p", TelosType::make_struct("bt::Point"),
                Expr::make_struct_init("bt::Point", {Expr::make_var("v")})});
            use_pt.body.push_back(
                Stmt::Return{Expr::make_call("mt::fn:get_x", {Expr::make_var("p")})});
            app.functions.push_back(std::move(use_pt));
        }

        const TelosModule base1 = make_base(false);
        const TelosModule base2 = make_base(true);
        const WorkspaceVerifyOutcome ws = TelosVerifier::verify_workspace({app, mid, base1});
        CHECK(ws.ok);
        CHECK(ws.report.vc_checks_failed == 0);

        const std::unordered_map<std::string, const TelosModule*> avail1{
            {"base_t", &base1}, {"mid_t", &mid}, {"app_t", &app}};
        const std::unordered_map<std::string, const TelosModule*> avail2{
            {"base_t", &base2}, {"mid_t", &mid}, {"app_t", &app}};
        const ImportBuildResult imp1 = build_imported_symbol_table(app, avail1);
        const ImportBuildResult imp2 = build_imported_symbol_table(app, avail2);
        CHECK(imp1.ok);
        CHECK(imp2.ok);
        const std::string k1 =
            compute_fn_proof_key(app, app.functions[0], VcProofOptions{}, &imp1.table);
        const std::string k2 =
            compute_fn_proof_key(app, app.functions[0], VcProofOptions{}, &imp2.table);
        CHECK(k1 != k2);
    }

    // 9c. Cross-module MutRef / MutSlice havoc + postconditions & cross-module Expr::Spawn contracts
    {
        TelosModule mutlib;
        mutlib.ir_version = 5;
        mutlib.module_name = "mutlib";
        {
            FuncDecl zero_ref;
            zero_ref.id = "fn:zero_ref";
            zero_ref.name = "zero_ref";
            zero_ref.visibility = Visibility::Public;
            zero_ref.visibility_explicit = true;
            zero_ref.effects = EffectBits::WriteMem;
            zero_ref.params = {ParamDecl{"r", TelosType::make_mut_ref(TelosType{TypeKind::I32})}};
            zero_ref.ret_type = TelosType{TypeKind::Void};
            zero_ref.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq, Expr::make_deref(Expr::make_var("r")), Expr::make_i32(0)));
            zero_ref.body.push_back(Stmt::make_deref_assign("r", Expr::make_i32(0)));
            mutlib.functions.push_back(std::move(zero_ref));

            FuncDecl zero_slice;
            zero_slice.id = "fn:zero_slice";
            zero_slice.name = "zero_slice";
            zero_slice.visibility = Visibility::Public;
            zero_slice.visibility_explicit = true;
            zero_slice.effects = EffectBits::WriteMem;
            zero_slice.params = {
                ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})}};
            zero_slice.ret_type = TelosType{TypeKind::Void};
            zero_slice.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::Gt, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(0)));
            zero_slice.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq, Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0)),
                Expr::make_i32(0)));
            zero_slice.body.push_back(
                Stmt::make_slice_set("s", Expr::make_i64(0), Expr::make_i32(0)));
            mutlib.functions.push_back(std::move(zero_slice));

            FuncDecl worker;
            worker.id = "fn:worker";
            worker.name = "worker";
            worker.visibility = Visibility::Public;
            worker.visibility_explicit = true;
            worker.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
            worker.ret_type = TelosType{TypeKind::I32};
            worker.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(10)));
            worker.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(10)));
            worker.body.push_back(Stmt::Return{Expr::make_var("x")});
            mutlib.functions.push_back(std::move(worker));
        }

        auto make_caller_mod = [](int expected_ref_val, int expected_slice_val, int spawn_arg) {
            TelosModule app;
            app.ir_version = 5;
            app.module_name = "mutapp";
            app.imports.push_back(ImportDecl{"mutlib", "ml", {}});

            FuncDecl f_ref;
            f_ref.id = "fn:test_ref";
            f_ref.name = "test_ref";
            f_ref.export_c = true;
            f_ref.visibility = Visibility::Public;
            f_ref.visibility_explicit = true;
            f_ref.effects = EffectBits::WriteMem;
            f_ref.params = {ParamDecl{"r", TelosType::make_mut_ref(TelosType{TypeKind::I32})}};
            f_ref.ret_type = TelosType{TypeKind::Void};
            f_ref.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq, Expr::make_deref(Expr::make_var("r")),
                Expr::make_i32(expected_ref_val)));
            f_ref.body.push_back(Stmt::make_deref_assign("r", Expr::make_i32(77)));
            f_ref.body.push_back(
                Stmt::ExprStmt{Expr::make_call("ml::fn:zero_ref", {Expr::make_var("r")})});
            app.functions.push_back(std::move(f_ref));

            FuncDecl f_slice;
            f_slice.id = "fn:test_slice";
            f_slice.name = "test_slice";
            f_slice.export_c = true;
            f_slice.visibility = Visibility::Public;
            f_slice.visibility_explicit = true;
            f_slice.effects = EffectBits::WriteMem;
            f_slice.params = {
                ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})}};
            f_slice.ret_type = TelosType{TypeKind::Void};
            f_slice.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::Gt, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(0)));
            f_slice.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq, Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0)),
                Expr::make_i32(expected_slice_val)));
            f_slice.body.push_back(
                Stmt::make_slice_set("s", Expr::make_i64(0), Expr::make_i32(88)));
            f_slice.body.push_back(
                Stmt::ExprStmt{Expr::make_call("ml::fn:zero_slice", {Expr::make_var("s")})});
            app.functions.push_back(std::move(f_slice));

            FuncDecl f_spawn;
            f_spawn.id = "fn:test_spawn";
            f_spawn.name = "test_spawn";
            f_spawn.export_c = true;
            f_spawn.visibility = Visibility::Public;
            f_spawn.visibility_explicit = true;
            f_spawn.effects = EffectBits::Thread;
            f_spawn.ret_type = TelosType{TypeKind::I32};
            f_spawn.body.push_back(Stmt::Let{
                "h", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
                Expr::make_spawn("ml::fn:worker", {Expr::make_i32(spawn_arg)})});
            f_spawn.body.push_back(Stmt::Return{Expr::make_join("h")});
            app.functions.push_back(std::move(f_spawn));

            return app;
        };

        // True postconditions & valid spawn arg -> PASS
        CHECK(TelosVerifier::verify_workspace({make_caller_mod(0, 0, 20), mutlib}).ok);

        // Stale MutRef value (77) -> FAILS with PostconditionNotMet
        {
            const WorkspaceVerifyOutcome r =
                TelosVerifier::verify_workspace({make_caller_mod(77, 0, 20), mutlib});
            CHECK(!r.ok);
            CHECK(find_diag(r.diagnostics, "PostconditionNotMet") != nullptr);
        }
        // Stale MutSlice value (88) -> FAILS with PostconditionNotMet
        {
            const WorkspaceVerifyOutcome r =
                TelosVerifier::verify_workspace({make_caller_mod(0, 88, 20), mutlib});
            CHECK(!r.ok);
            CHECK(find_diag(r.diagnostics, "PostconditionNotMet") != nullptr);
        }
        // Violating cross-module Spawn precondition (5 <= 10) -> FAILS with PreconditionNotMet
        {
            const WorkspaceVerifyOutcome r =
                TelosVerifier::verify_workspace({make_caller_mod(0, 0, 5), mutlib});
            CHECK(!r.ok);
            CHECK(find_diag(r.diagnostics, "PreconditionNotMet") != nullptr);
        }
    }

    // 9d. IVcProofCache replay accuracy when loops_proved > 0 and slice_bounds_proved > 0
    {
        TelosModule mod;
        mod.ir_version = 5;
        mod.module_name = "loop_slice_cache";

        FuncDecl fn;
        fn.id = "fn:count_slice";
        fn.name = "count_slice";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(0)));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(100)));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq, Expr::make_var("result"), Expr::make_slice_len(Expr::make_var("s"))));
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});

        Stmt::While w;
        w.cond = Expr::make_binary(
            BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")));
        w.invariants.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i64(0)));
        w.invariants.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))));
        w.decreases = Expr::make_binary(
            BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i"));
        w.body.push_back(Stmt::Let{
            "elem", TelosType{TypeKind::I32},
            Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i"))});
        w.body.push_back(Stmt::ExprStmt{Expr::make_var("elem")});
        w.body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});
        fn.body.push_back(std::move(w));
        fn.body.push_back(Stmt::Return{Expr::make_var("i")});
        mod.functions.push_back(std::move(fn));

        InMemoryVcProofCache cache;
        size_t hits = 0;
        size_t misses = 0;
        const VcProofSummary s1 =
            TelosVcProver::verify_module(mod, VcProofOptions{}, nullptr, &cache, &hits, &misses);
        CHECK(s1.checks_failed == 0);
        CHECK(s1.loops_proved >= 1);
        CHECK(s1.slice_bounds_proved >= 1);
        CHECK(misses == 1);
        CHECK(hits == 0);

        const VcProofSummary s2 =
            TelosVcProver::verify_module(mod, VcProofOptions{}, nullptr, &cache, &hits, &misses);
        CHECK(s2.checks_failed == 0);
        CHECK(s2.loops_proved == s1.loops_proved);
        CHECK(s2.slice_bounds_proved == s1.slice_bounds_proved);
        CHECK(s2.checks_passed == s1.checks_passed);
        CHECK(s2.loops_proved_fn_ids == s1.loops_proved_fn_ids);
        CHECK(hits == 1);
        CHECK(misses == 0);
    }

    // 9e. TelosTestEngine cross-module TestDecl auditing (T |= S on alias::fn, local caller of
    //     imported fn, and fail-closed helper isolation inside imported contracts)
    {
        TelosModule lib;
        lib.ir_version = 5;
        lib.module_name = "testlib";
        {
            FuncDecl dbl;
            dbl.id = "fn:pos_double";
            dbl.name = "pos_double";
            dbl.visibility = Visibility::Public;
            dbl.visibility_explicit = true;
            dbl.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
            dbl.ret_type = TelosType{TypeKind::I32};
            dbl.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)));
            dbl.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(100)));
            dbl.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq, Expr::make_var("result"),
                Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_var("x"))));
            dbl.body.push_back(Stmt::Return{
                Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_var("x"))});
            lib.functions.push_back(std::move(dbl));

            FuncDecl h;
            h.id = "fn:h";
            h.name = "h";
            h.visibility = Visibility::Public;
            h.visibility_explicit = true;
            h.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
            h.ret_type = TelosType{TypeKind::I32};
            h.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i32(50)));
            h.body.push_back(Stmt::Return{Expr::make_i32(50)});
            lib.functions.push_back(std::move(h));

            FuncDecl uses_h;
            uses_h.id = "fn:uses_h";
            uses_h.name = "uses_h";
            uses_h.visibility = Visibility::Public;
            uses_h.visibility_explicit = true;
            uses_h.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
            uses_h.ret_type = TelosType{TypeKind::I32};
            uses_h.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq, Expr::make_call("fn:h", {Expr::make_var("x")}), Expr::make_i32(50)));
            uses_h.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq, Expr::make_var("result"),
                Expr::make_call("fn:h", {Expr::make_var("x")})));
            uses_h.body.push_back(Stmt::Return{Expr::make_i32(50)});
            lib.functions.push_back(std::move(uses_h));
        }

        TelosModule app;
        app.ir_version = 5;
        app.module_name = "testapp";
        app.imports.push_back(ImportDecl{"testlib", "tl", {}});
        {
            FuncDecl wrap;
            wrap.id = "fn:wrap_double";
            wrap.name = "wrap_double";
            wrap.export_c = true;
            wrap.visibility = Visibility::Public;
            wrap.visibility_explicit = true;
            wrap.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
            wrap.ret_type = TelosType{TypeKind::I32};
            wrap.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)));
            wrap.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(100)));
            wrap.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq, Expr::make_var("result"),
                Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_var("x"))));
            wrap.body.push_back(Stmt::Return{
                Expr::make_call("tl::fn:pos_double", {Expr::make_var("x")})});
            app.functions.push_back(std::move(wrap));

            app.tests.push_back(TestDecl{
                "t_imported_ok", "tl::fn:pos_double", {Expr::make_i32(5)}, Expr::make_i32(10), false});
            app.tests.push_back(TestDecl{
                "t_local_ok", "fn:wrap_double", {Expr::make_i32(7)}, Expr::make_i32(14), false});
        }

        const std::unordered_map<std::string, const TelosModule*> avail{
            {"testlib", &lib}, {"testapp", &app}};
        const ImportBuildResult imp = build_imported_symbol_table(app, avail);
        CHECK(imp.ok);

        const TestAuditResult ok_audit =
            TelosTestEngine::audit_and_measure_coverage(app, false, 5000, &imp.table);
        CHECK(ok_audit.tests_audited == 2);
        CHECK(ok_audit.diagnostics.empty());

        // Test violating imported precondition -> TestViolatesPrecondition
        TelosModule app_bad_pre = app;
        app_bad_pre.tests[0].args = {Expr::make_i32(0)};
        app_bad_pre.tests[0].expected_ret = Expr::make_i32(0);
        const TestAuditResult bad_pre =
            TelosTestEngine::audit_and_measure_coverage(app_bad_pre, false, 5000, &imp.table);
        CHECK(find_diag(bad_pre.diagnostics, "TestViolatesPrecondition") != nullptr);

        // Test contradicting imported postcondition -> TestContradictsPostcondition
        TelosModule app_bad_post = app;
        app_bad_post.tests[0].expected_ret = Expr::make_i32(99);
        const TestAuditResult bad_post =
            TelosTestEngine::audit_and_measure_coverage(app_bad_post, false, 5000, &imp.table);
        CHECK(find_diag(bad_post.diagnostics, "TestContradictsPostcondition") != nullptr);

        // Selective-import isolation in TelosTestEngine: caller defines local fn:h, imports ONLY
        // fn:uses_h -> Z3EvalContext MUST NOT fall through to caller's local fn:h!
        TelosModule app_iso;
        app_iso.ir_version = 5;
        app_iso.module_name = "testapp_iso";
        app_iso.imports.push_back(ImportDecl{"testlib", "tl", {"fn:uses_h"}});
        {
            FuncDecl local_h;
            local_h.id = "fn:h";
            local_h.name = "h";
            local_h.visibility = Visibility::Private;
            local_h.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
            local_h.ret_type = TelosType{TypeKind::I32};
            local_h.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i32(50)));
            local_h.body.push_back(Stmt::Return{Expr::make_i32(50)});
            app_iso.functions.push_back(std::move(local_h));
            app_iso.tests.push_back(TestDecl{
                "t_iso", "tl::fn:uses_h", {Expr::make_i32(7)}, Expr::make_i32(50), false});
        }
        const std::unordered_map<std::string, const TelosModule*> avail_iso{
            {"testlib", &lib}, {"testapp_iso", &app_iso}};
        const ImportBuildResult imp_iso = build_imported_symbol_table(app_iso, avail_iso);
        CHECK(imp_iso.ok);
        const TestAuditResult iso_audit =
            TelosTestEngine::audit_and_measure_coverage(app_iso, false, 5000, &imp_iso.table);
        CHECK(!iso_audit.diagnostics.empty());
        CHECK(!TelosTestEngine::check_ensures_for_concrete_io(
            app_iso, "tl::fn:uses_h", {Expr::make_i32(7)}, Expr::make_i32(50), 5000, &imp_iso.table));
    }
}

void test_vc_v5_byte_primitives_bitcast_subslice_slice_copy() {
    using namespace telos;

    // 1. BitCast Z3 proofs (f64 <-> u64, f32 <-> u32, -0.0, finite round-trip & bogus failure)
    {
        TelosModule mod;
        mod.ir_version = 5;
        mod.module_name = "vc_bitcast";

        // 1a. Finite u64 -> f64 -> u64 exact bit round-trip (exponent != 0x7ff excludes NaN/Inf)
        {
            FuncDecl fn;
            fn.id = "fn:rt_u64_f64";
            fn.name = "rt_u64_f64";
            fn.export_c = true;
            fn.visibility = Visibility::Public;
            fn.params = {ParamDecl{"bits", TelosType{TypeKind::U64}}};
            fn.ret_type = TelosType{TypeKind::U64};
            fn.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::Neq,
                Expr::make_binary(BinaryOp::BitAnd, Expr::make_var("bits"),
                                  Expr::make_u64(0x7ff0000000000000ULL)),
                Expr::make_u64(0x7ff0000000000000ULL)));
            fn.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq, Expr::make_var("result"), Expr::make_var("bits")));
            fn.body.push_back(Stmt::Let{
                "f", TelosType{TypeKind::F64},
                Expr::make_bitcast(TelosType{TypeKind::F64}, Expr::make_var("bits"))});
            fn.body.push_back(Stmt::Return{
                Expr::make_bitcast(TelosType{TypeKind::U64}, Expr::make_var("f"))});
            mod.functions.push_back(std::move(fn));
        }
        // 1b. Exact -0.0 bit pattern: bitcast(u64, -0.0) == 0x8000000000000000u64
        {
            FuncDecl fn;
            fn.id = "fn:neg_zero_bits";
            fn.name = "neg_zero_bits";
            fn.export_c = true;
            fn.visibility = Visibility::Public;
            fn.ret_type = TelosType{TypeKind::U64};
            fn.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq, Expr::make_var("result"), Expr::make_u64(0x8000000000000000ULL)));
            fn.body.push_back(Stmt::Return{
                Expr::make_bitcast(TelosType{TypeKind::U64}, Expr::make_f64(-0.0))});
            mod.functions.push_back(std::move(fn));
        }
        // 1c. Exact f32 <-> u32 round-trip for finite bit patterns (exponent != 0xff)
        {
            FuncDecl fn;
            fn.id = "fn:rt_u32_f32";
            fn.name = "rt_u32_f32";
            fn.export_c = true;
            fn.visibility = Visibility::Public;
            fn.params = {ParamDecl{"bits", TelosType{TypeKind::U32}}};
            fn.ret_type = TelosType{TypeKind::U32};
            fn.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::Neq,
                Expr::make_binary(BinaryOp::BitAnd, Expr::make_var("bits"),
                                  Expr::make_u32(0x7f800000U)),
                Expr::make_u32(0x7f800000U)));
            fn.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq, Expr::make_var("result"), Expr::make_var("bits")));
            fn.body.push_back(Stmt::Let{
                "f", TelosType{TypeKind::F32},
                Expr::make_bitcast(TelosType{TypeKind::F32}, Expr::make_var("bits"))});
            fn.body.push_back(Stmt::Return{
                Expr::make_bitcast(TelosType{TypeKind::U32}, Expr::make_var("f"))});
            mod.functions.push_back(std::move(fn));
        }

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);

        // 1d. Bogus bitcast postcondition fails with PostconditionNotMet
        TelosModule bad_mod = mod;
        bad_mod.functions[1].ensures_exprs[0] = Expr::make_binary(
            BinaryOp::Eq, Expr::make_var("result"), Expr::make_u64(0ULL));
        const TelosVerifyOutcome bad_out = TelosVerifier::verify(bad_mod);
        CHECK(!bad_out.ok);
        CHECK(find_diag(bad_out.diagnostics, "PostconditionNotMet") != nullptr);
    }

    // 2. SubSlice Z3 proof PASS (chained slice_len + slice_index offset) & SubSliceOutOfBounds
    {
        TelosModule mod;
        mod.ir_version = 5;
        mod.module_name = "vc_subslice_ok";
        FuncDecl fn;
        fn.id = "fn:sub_read";
        fn.name = "sub_read";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::U8})}};
        fn.ret_type = TelosType{TypeKind::U8};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(12)));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq, Expr::make_var("result"),
            Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(6))));
        // Also check slice_len(subslice(s, 4, 8)) == 8 in a guard/let
        fn.body.push_back(Stmt::Let{
            "sub_len", TelosType{TypeKind::I64},
            Expr::make_slice_len(
                Expr::make_subslice(Expr::make_var("s"), Expr::make_i64(4), Expr::make_i64(8)))});
        fn.body.push_back(Stmt::Return{Expr::make_slice_index(
            Expr::make_subslice(Expr::make_var("s"), Expr::make_i64(4), Expr::make_var("sub_len")),
            Expr::make_i64(2))});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.slice_bounds_proved >= 3);
    }

    // 2b. SubSliceOutOfBounds negative cases: start < 0, len < 0, start + len > slice_len, INT64_MAX overflow
    auto check_subslice_oob = [&](Expr start_e, Expr len_e, std::optional<Expr> req = std::nullopt) {
        TelosModule mod;
        mod.ir_version = 5;
        mod.module_name = "vc_subslice_oob";
        FuncDecl fn;
        fn.id = "fn:bad_sub";
        fn.name = "bad_sub";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::U8})}};
        fn.ret_type = TelosType{TypeKind::I64};
        if (req.has_value()) {
            fn.requires_exprs.push_back(std::move(*req));
        }
        fn.body.push_back(Stmt::Return{Expr::make_slice_len(
            Expr::make_subslice(Expr::make_var("s"), std::move(start_e), std::move(len_e)))});
        mod.functions.push_back(std::move(fn));
        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        const auto* d = find_diag(out.diagnostics, "SubSliceOutOfBounds");
        CHECK(d != nullptr);
        CHECK(d != nullptr && !d->actual.empty());
    };
    check_subslice_oob(Expr::make_i64(-1), Expr::make_i64(4),
                       Expr::make_binary(BinaryOp::Gte, Expr::make_slice_len(Expr::make_var("s")),
                                         Expr::make_i64(16)));
    check_subslice_oob(Expr::make_i64(0), Expr::make_i64(-1),
                       Expr::make_binary(BinaryOp::Gte, Expr::make_slice_len(Expr::make_var("s")),
                                         Expr::make_i64(16)));
    check_subslice_oob(Expr::make_i64(10), Expr::make_i64(8),
                       Expr::make_binary(BinaryOp::Eq, Expr::make_slice_len(Expr::make_var("s")),
                                         Expr::make_i64(16)));
    check_subslice_oob(Expr::make_i64(std::numeric_limits<int64_t>::max()), Expr::make_i64(1),
                       Expr::make_binary(BinaryOp::Eq, Expr::make_slice_len(Expr::make_var("s")),
                                         Expr::make_i64(16)));

    // 3. SliceCopy Z3 proof PASS (slice -> mut_slice AND mut_slice -> mut_slice self-copy) + havoc check
    {
        TelosModule mod;
        mod.ir_version = 5;
        mod.module_name = "vc_slice_copy_ok";
        FuncDecl fn;
        fn.id = "fn:copy_both";
        fn.name = "copy_both";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::ReadMem | EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"dst", TelosType::make_mut_slice(TelosType{TypeKind::U8})},
            ParamDecl{"src", TelosType::make_slice(TelosType{TypeKind::U8})},
            ParamDecl{"n", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i64(0)));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_var("n"), Expr::make_i64(1024)));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte, Expr::make_slice_len(Expr::make_var("src")), Expr::make_var("n")));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte, Expr::make_slice_len(Expr::make_var("dst")),
            Expr::make_binary(BinaryOp::Add, Expr::make_var("n"), Expr::make_i64(8))));
        // slice_len(dst) is preserved across both slice_copy statements
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq, Expr::make_var("result"), Expr::make_slice_len(Expr::make_var("dst"))));
        fn.body.push_back(Stmt::make_slice_set("dst", Expr::make_i64(0), Expr::make_cast(TelosType{TypeKind::U8}, Expr::make_i32(42))));
        fn.body.push_back(Stmt::make_slice_copy(
            Expr::make_var("dst"), Expr::make_i64(0),
            Expr::make_var("src"), Expr::make_i64(0), Expr::make_var("n")));
        fn.body.push_back(Stmt::make_slice_copy(
            Expr::make_var("dst"), Expr::make_i64(8),
            Expr::make_var("dst"), Expr::make_i64(0), Expr::make_var("n")));
        fn.body.push_back(Stmt::Return{Expr::make_slice_len(Expr::make_var("dst"))});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.slice_bounds_proved >= 3);

        // Stale postcondition dst[0] == 42 MUST FAIL because slice_copy havocs dst's slice_data!
        TelosModule stale = mod;
        stale.functions[0].ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_slice_index(Expr::make_var("dst"), Expr::make_i64(0)),
            Expr::make_cast(TelosType{TypeKind::U8}, Expr::make_i32(42))));
        const TelosVerifyOutcome stale_out = TelosVerifier::verify(stale);
        CHECK(!stale_out.ok);
        CHECK(find_diag(stale_out.diagnostics, "PostconditionNotMet") != nullptr);
    }

    // 3b. SliceCopyOutOfBounds negative cases: dst overflow, src overflow, neg len, neg offsets, INT64_MAX overflow
    auto check_copy_oob = [&](Expr dst_ofs, Expr src_ofs, Expr len) {
        TelosModule mod;
        mod.ir_version = 5;
        mod.module_name = "vc_slice_copy_oob";
        FuncDecl fn;
        fn.id = "fn:bad_copy";
        fn.name = "bad_copy";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::ReadMem | EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"dst", TelosType::make_mut_slice(TelosType{TypeKind::U8})},
            ParamDecl{"src", TelosType::make_slice(TelosType{TypeKind::U8})},
        };
        fn.ret_type = TelosType{TypeKind::Void};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq, Expr::make_slice_len(Expr::make_var("dst")), Expr::make_i64(16)));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq, Expr::make_slice_len(Expr::make_var("src")), Expr::make_i64(16)));
        fn.body.push_back(Stmt::make_slice_copy(
            Expr::make_var("dst"), std::move(dst_ofs),
            Expr::make_var("src"), std::move(src_ofs), std::move(len)));
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));
        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        const auto* d = find_diag(out.diagnostics, "SliceCopyOutOfBounds");
        CHECK(d != nullptr);
        CHECK(d != nullptr && !d->actual.empty());
    };
    check_copy_oob(Expr::make_i64(12), Expr::make_i64(0), Expr::make_i64(8));   // dst overflow
    check_copy_oob(Expr::make_i64(0), Expr::make_i64(12), Expr::make_i64(8));   // src overflow
    check_copy_oob(Expr::make_i64(0), Expr::make_i64(0), Expr::make_i64(-1));   // neg len
    check_copy_oob(Expr::make_i64(-1), Expr::make_i64(0), Expr::make_i64(4));   // neg dst_ofs
    check_copy_oob(Expr::make_i64(0), Expr::make_i64(-1), Expr::make_i64(4));   // neg src_ofs
    check_copy_oob(Expr::make_i64(std::numeric_limits<int64_t>::max()), Expr::make_i64(0),
                   Expr::make_i64(1));                                          // i64 overflow edge

    // 4. Stage 2 Soundness Regression: post-call callee_env rebinding through SubSlice!
    //    callee(subslice(buf_as_mut_slice(b), 4, 4)) with callee ensures s[0] == 99 after
    //    pre-call slice_set(b, 4, 11):
    //    - pc MUST stay satisfiable (bogus ensures / DivByZero after call MUST FAIL, zero ex-falso!)
    //    - caller MUST observe b[4] == 99 via subslice offset rebinding!
    {
        auto make_subslice_call_mod = [&](bool include_div_by_zero, int expected_b4) {
            TelosModule mod;
            mod.ir_version = 5;
            mod.module_name = "vc_subslice_call_rebind";

            FuncDecl callee;
            callee.id = "fn:write_99";
            callee.name = "write_99";
            callee.visibility = Visibility::Public;
            callee.effects = EffectBits::WriteMem;
            callee.params = {ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::U8})}};
            callee.ret_type = TelosType{TypeKind::Void};
            callee.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::Gt, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(0)));
            callee.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq,
                Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0)),
                Expr::make_cast(TelosType{TypeKind::U8}, Expr::make_i32(99))));
            callee.body.push_back(Stmt::make_slice_set(
                "s", Expr::make_i64(0),
                Expr::make_cast(TelosType{TypeKind::U8}, Expr::make_i32(99))));
            callee.body.push_back(Stmt::Return{std::nullopt});
            mod.functions.push_back(std::move(callee));

            FuncDecl caller;
            caller.id = "fn:caller";
            caller.name = "caller";
            caller.export_c = true;
            caller.visibility = Visibility::Public;
            caller.effects = EffectBits::WriteMem;
            caller.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::U8})}};
            caller.ret_type = TelosType{TypeKind::U8};
            caller.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::Gte, Expr::make_buf_len(Expr::make_var("b")), Expr::make_i64(8)));
            caller.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq,
                Expr::make_var("result"),
                Expr::make_cast(TelosType{TypeKind::U8}, Expr::make_i32(expected_b4))));
            caller.body.push_back(Stmt::make_slice_set(
                "b", Expr::make_i64(4),
                Expr::make_cast(TelosType{TypeKind::U8}, Expr::make_i32(11))));
            caller.body.push_back(Stmt::ExprStmt{Expr::make_call(
                "fn:write_99",
                {Expr::make_subslice(
                    Expr::make_buf_as_mut_slice("b"), Expr::make_i64(4), Expr::make_i64(4))})});
            if (include_div_by_zero) {
                caller.body.push_back(Stmt::Let{"z", TelosType{TypeKind::I32}, Expr::make_i32(0)});
                caller.body.push_back(Stmt::Let{
                    "bad", TelosType{TypeKind::I32},
                    Expr::make_binary(BinaryOp::Div, Expr::make_i32(1), Expr::make_var("z"))});
            }
            caller.body.push_back(Stmt::Return{
                Expr::make_slice_index(Expr::make_buf_as_slice("b"), Expr::make_i64(4))});
            mod.functions.push_back(std::move(caller));
            return mod;
        };

        // 4a. Caller observes callee's postcondition at b[4] == 99 -> PASS
        CHECK(TelosVerifier::verify(make_subslice_call_mod(false, 99)).ok);

        // 4b. Stale pre-call value b[4] == 11 MUST FAIL (not vacuously true!)
        {
            const TelosVerifyOutcome out = TelosVerifier::verify(make_subslice_call_mod(false, 11));
            CHECK(!out.ok);
            CHECK(find_diag(out.diagnostics, "PostconditionNotMet") != nullptr);
        }

        // 4c. Intentional DivByZero after call MUST FAIL (proves pc is satisfiable, no ex-falso!)
        {
            const TelosVerifyOutcome out = TelosVerifier::verify(make_subslice_call_mod(true, 99));
            CHECK(!out.ok);
            CHECK(find_diag(out.diagnostics, "DivByZero") != nullptr);
        }
    }

    // 5. Stage 2 Soundness Regression: NaN bitcast non-congruence + valid IEEE NaN bit invariant
    {
        // 5a. Distinct NaN bit patterns MUST NOT be proved equal via bitcast!
        {
            TelosModule mod;
            mod.ir_version = 5;
            mod.module_name = "vc_nan_non_congruence";
            FuncDecl fn;
            fn.id = "fn:nan_eq";
            fn.name = "nan_eq";
            fn.export_c = true;
            fn.visibility = Visibility::Public;
            fn.ret_type = TelosType{TypeKind::Bool};
            fn.ensures_exprs.push_back(Expr::make_var("result"));
            fn.body.push_back(Stmt::Let{
                "b1", TelosType{TypeKind::U64},
                Expr::make_bitcast(
                    TelosType{TypeKind::U64},
                    Expr::make_bitcast(TelosType{TypeKind::F64},
                                       Expr::make_u64(0x7ff8000000000001ULL)))});
            fn.body.push_back(Stmt::Let{
                "b2", TelosType{TypeKind::U64},
                Expr::make_bitcast(
                    TelosType{TypeKind::U64},
                    Expr::make_bitcast(TelosType{TypeKind::F64},
                                       Expr::make_u64(0x7ff8000000000002ULL)))});
            fn.body.push_back(Stmt::Return{
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("b1"), Expr::make_var("b2"))});
            mod.functions.push_back(std::move(fn));
            const TelosVerifyOutcome out = TelosVerifier::verify(mod);
            CHECK(!out.ok);
            CHECK(find_diag(out.diagnostics, "PostconditionNotMet") != nullptr);
        }

        // 5b. isnan(x) (x != x) => bitcast<u64>(x) has IEEE-754 NaN exponent & non-zero mantissa
        //     (for BOTH f64->u64 and f32->u32!)
        {
            TelosModule mod;
            mod.ir_version = 5;
            mod.module_name = "vc_nan_bits_valid";

            FuncDecl f64_fn;
            f64_fn.id = "fn:nan_bits64";
            f64_fn.name = "nan_bits64";
            f64_fn.export_c = true;
            f64_fn.visibility = Visibility::Public;
            f64_fn.params = {ParamDecl{"x", TelosType{TypeKind::F64}}};
            f64_fn.ret_type = TelosType{TypeKind::U64};
            f64_fn.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Neq, Expr::make_var("x"), Expr::make_var("x")));
            f64_fn.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::Eq,
                    Expr::make_binary(BinaryOp::BitAnd, Expr::make_var("result"),
                                      Expr::make_u64(0x7ff0000000000000ULL)),
                    Expr::make_u64(0x7ff0000000000000ULL)),
                Expr::make_binary(
                    BinaryOp::Neq,
                    Expr::make_binary(BinaryOp::BitAnd, Expr::make_var("result"),
                                      Expr::make_u64(0x000fffffffffffffULL)),
                    Expr::make_u64(0ULL))));
            f64_fn.body.push_back(Stmt::Return{
                Expr::make_bitcast(TelosType{TypeKind::U64}, Expr::make_var("x"))});
            mod.functions.push_back(std::move(f64_fn));

            FuncDecl f32_fn;
            f32_fn.id = "fn:nan_bits32";
            f32_fn.name = "nan_bits32";
            f32_fn.export_c = true;
            f32_fn.visibility = Visibility::Public;
            f32_fn.params = {ParamDecl{"x", TelosType{TypeKind::F32}}};
            f32_fn.ret_type = TelosType{TypeKind::U32};
            f32_fn.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Neq, Expr::make_var("x"), Expr::make_var("x")));
            f32_fn.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::Eq,
                    Expr::make_binary(BinaryOp::BitAnd, Expr::make_var("result"),
                                      Expr::make_u32(0x7f800000u)),
                    Expr::make_u32(0x7f800000u)),
                Expr::make_binary(
                    BinaryOp::Neq,
                    Expr::make_binary(BinaryOp::BitAnd, Expr::make_var("result"),
                                      Expr::make_u32(0x007fffffu)),
                    Expr::make_u32(0u))));
            f32_fn.body.push_back(Stmt::Return{
                Expr::make_bitcast(TelosType{TypeKind::U32}, Expr::make_var("x"))});
            mod.functions.push_back(std::move(f32_fn));

            CHECK(TelosVerifier::verify(mod).ok);
        }
    }

    // 6. Nested subslice(subslice(s, 2, 10), 3, 4) offset & length propagation
    {
        TelosModule mod;
        mod.ir_version = 5;
        mod.module_name = "vc_nested_subslice";
        FuncDecl fn;
        fn.id = "fn:nested_read";
        fn.name = "nested_read";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::U8})}};
        fn.ret_type = TelosType{TypeKind::U8};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(12)));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq, Expr::make_var("result"),
            Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(6))));
        fn.body.push_back(Stmt::Let{
            "inner_len", TelosType{TypeKind::I64},
            Expr::make_slice_len(Expr::make_subslice(
                Expr::make_subslice(Expr::make_var("s"), Expr::make_i64(2), Expr::make_i64(10)),
                Expr::make_i64(3), Expr::make_i64(4)))});
        fn.body.push_back(Stmt::Return{Expr::make_slice_index(
            Expr::make_subslice(
                Expr::make_subslice(Expr::make_var("s"), Expr::make_i64(2), Expr::make_i64(10)),
                Expr::make_i64(3), Expr::make_var("inner_len")),
            Expr::make_i64(1))});
        mod.functions.push_back(std::move(fn));
        CHECK(TelosVerifier::verify(mod).ok);
    }

    // 7. slice_copy inside a while loop: havocs slice_data while preserving slice_len!
    {
        TelosModule mod;
        mod.ir_version = 5;
        mod.module_name = "vc_slice_copy_while";
        FuncDecl fn;
        fn.id = "fn:loop_copy";
        fn.name = "loop_copy";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::ReadMem | EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"dst", TelosType::make_mut_slice(TelosType{TypeKind::U8})},
            ParamDecl{"src", TelosType::make_slice(TelosType{TypeKind::U8})},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte, Expr::make_slice_len(Expr::make_var("dst")), Expr::make_i64(8)));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte, Expr::make_slice_len(Expr::make_var("src")), Expr::make_i64(8)));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq, Expr::make_var("result"), Expr::make_slice_len(Expr::make_var("dst"))));
        fn.body.push_back(Stmt::make_slice_set(
            "dst", Expr::make_i64(0), Expr::make_cast(TelosType{TypeKind::U8}, Expr::make_i32(42))));
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_i64(2)),
            {
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i64(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_i64(2)),
            },
            Expr::make_binary(BinaryOp::Sub, Expr::make_i64(2), Expr::make_var("i")),
            {
                Stmt::make_slice_copy(
                    Expr::make_var("dst"), Expr::make_i64(0),
                    Expr::make_var("src"), Expr::make_i64(0), Expr::make_i64(4)),
                Stmt::Assign{
                    "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))},
            }));
        fn.body.push_back(Stmt::Return{Expr::make_slice_len(Expr::make_var("dst"))});
        mod.functions.push_back(std::move(fn));

        // Preserves slice_len across loop -> PASS
        CHECK(TelosVerifier::verify(mod).ok);

        // Stale dst[0] == 42 after loop MUST FAIL because slice_copy inside while havocs dst!
        TelosModule stale = mod;
        stale.functions[0].ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_slice_index(Expr::make_var("dst"), Expr::make_i64(0)),
            Expr::make_cast(TelosType{TypeKind::U8}, Expr::make_i32(42))));
        const TelosVerifyOutcome stale_out = TelosVerifier::verify(stale);
        CHECK(!stale_out.ok);
        CHECK(find_diag(stale_out.diagnostics, "PostconditionNotMet") != nullptr);
    }
}

void test_vc_v8_fn_ptr_condvar_timeout_arc_clocks() {
    using namespace telos;
    std::cout << "  [11] test_vc_v8_fn_ptr_condvar_timeout_arc_clocks...\n";

    // Helper pure function target for fn_addr
    auto make_double_fn = []() {
        FuncDecl fn;
        fn.id = "fn:double_it";
        fn.name = "double_it";
        fn.params = {ParamDecl{"v", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("v"), Expr::make_i64(-1000000)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("v"), Expr::make_i64(1000000))));
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("v"), Expr::make_var("v"))});
        return fn;
    };

    const TelosType cb_ty = TelosType::make_fn_ptr(
        {TelosType{TypeKind::I64}}, TelosType{TypeKind::I64}, EffectBits::Pure);

    // 11a. Unguarded call_indirect on parameter fn_ptr -> MUST fail with NullFnPtrCall
    {
        TelosModule mod;
        mod.ir_version = 8;
        mod.module_name = "vc_v8_null_fn_ptr_unguarded";

        FuncDecl fn;
        fn.id = "fn:invoke_raw";
        fn.name = "invoke_raw";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"cb", cb_ty}, ParamDecl{"x", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Return{
            Expr::make_call_indirect(Expr::make_var("cb"), {Expr::make_var("x")})});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(find_diag(out.diagnostics, "NullFnPtrCall") != nullptr);
    }

    // 11b. Guarded call_indirect (`if (!fn_ptr_is_null(cb))`) AND direct `fn_addr` -> MUST PASS!
    {
        TelosModule mod;
        mod.ir_version = 8;
        mod.module_name = "vc_v8_fn_ptr_guarded";
        mod.functions.push_back(make_double_fn());

        FuncDecl guarded;
        guarded.id = "fn:invoke_guarded";
        guarded.name = "invoke_guarded";
        guarded.export_c = true;
        guarded.visibility = Visibility::Public;
        guarded.params = {ParamDecl{"cb", cb_ty}, ParamDecl{"x", TelosType{TypeKind::I64}}};
        guarded.ret_type = TelosType{TypeKind::I64};
        {
            Stmt::If guard_if;
            guard_if.cond = Expr::make_unary(UnaryOp::Not, Expr::make_fn_ptr_is_null(Expr::make_var("cb")));
            guard_if.then_body.push_back(Stmt::Return{
                Expr::make_call_indirect(Expr::make_var("cb"), {Expr::make_var("x")})});
            guarded.body.push_back(std::move(guard_if));
        }
        guarded.body.push_back(Stmt::Return{Expr::make_i64(-1)});
        mod.functions.push_back(std::move(guarded));

        FuncDecl from_addr;
        from_addr.id = "fn:invoke_addr";
        from_addr.name = "invoke_addr";
        from_addr.export_c = true;
        from_addr.visibility = Visibility::Public;
        from_addr.params = {ParamDecl{"x", TelosType{TypeKind::I64}}};
        from_addr.ret_type = TelosType{TypeKind::I64};
        from_addr.body.push_back(Stmt::Let{"f", cb_ty, Expr::make_fn_addr("fn:double_it")});
        from_addr.body.push_back(Stmt::Return{
            Expr::make_call_indirect(Expr::make_var("f"), {Expr::make_var("x")})});
        mod.functions.push_back(std::move(from_addr));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.vc_checks_failed == 0);
    }

    // 11c. condvar_wait_timeout with potentially negative timeout_ns -> MUST FAIL
    {
        TelosModule mod;
        mod.ir_version = 8;
        mod.module_name = "vc_v8_condvar_neg_timeout";
        mod.globals.push_back(GlobalDecl{
            "g:mtx", "g_mtx", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});
        mod.globals.push_back(GlobalDecl{
            "g:cv", "g_cv", TelosType::make_condvar(), Expr::make_condvar_new()});

        FuncDecl fn;
        fn.id = "fn:bad_wait";
        fn.name = "bad_wait";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::Lock;
        fn.params = {ParamDecl{"ns", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::Bool};
        fn.body.push_back(Stmt::Let{"woke", TelosType{TypeKind::Bool}, Expr::make_bool(false)});
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("g_mtx"), "g",
            {Stmt::Assign{"woke", Expr::make_condvar_wait_timeout(
                                      Expr::make_var("g_cv"),
                                      Expr::make_var("g_mtx"),
                                      Expr::make_var("ns"))}}));
        fn.body.push_back(Stmt::Return{Expr::make_var("woke")});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(find_diag(out.diagnostics, "NegativeTimeout") != nullptr ||
              find_diag(out.diagnostics, "PreconditionNotMet") != nullptr ||
              out.report.vc_checks_failed > 0);
    }

    // 11d. clock_monotonic_ns / clock_realtime_ns >= 0 and arc_strong_count >= 1 -> PROVED
    {
        TelosModule mod;
        mod.ir_version = 8;
        mod.module_name = "vc_v8_clock_and_arc_bounds";

        FuncDecl fn;
        fn.id = "fn:clock_and_arc";
        fn.name = "clock_and_arc";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::Alloc | EffectBits::Io | EffectBits::ReadMem | EffectBits::Lock;
        fn.params = {ParamDecl{"a", TelosType::make_ref(TelosType::make_arc(TelosType{TypeKind::I64}))}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(1)));
        fn.body.push_back(Stmt::Let{"t1", TelosType{TypeKind::I64}, Expr::make_clock_monotonic_ns()});
        fn.body.push_back(Stmt::Let{"t2", TelosType{TypeKind::I64}, Expr::make_clock_realtime_ns()});
        fn.body.push_back(Stmt::Let{
            "cnt", TelosType{TypeKind::I64}, Expr::make_arc_strong_count(Expr::make_var("a"))});
        {
            Stmt::If chk;
            chk.cond = Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("t1"), Expr::make_i64(0)),
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("t2"), Expr::make_i64(0)));
            chk.then_body.push_back(Stmt::Return{Expr::make_var("cnt")});
            fn.body.push_back(std::move(chk));
        }
        fn.body.push_back(Stmt::Return{Expr::make_i64(0)});  // Unreachable because t1 >= 0 && t2 >= 0!
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.vc_checks_failed == 0);
    }
}

void test_vc_v12_struct_refinements() {
    using namespace telos;

    auto make_range_struct = [](Visibility vis = Visibility::Public) {
        StructDecl sd;
        sd.name = "Range";
        sd.visibility = vis;
        sd.fields = {
            FieldDecl{"lo", TelosType{TypeKind::I64}},
            FieldDecl{"hi", TelosType{TypeKind::I64}},
        };
        sd.invariants = {
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("lo"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("lo"), Expr::make_var("hi")),
        };
        return sd;
    };

    // 1. Valid struct_init satisfying Range invariants passes Z3
    {
        TelosModule mod;
        mod.ir_version = 12;
        mod.module_name = "vc_v12_struct_init_ok";
        mod.structs.push_back(make_range_struct());

        FuncDecl fn;
        fn.id = "fn:make_valid";
        fn.name = "make_valid";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"a", TelosType{TypeKind::I64}},
                     ParamDecl{"b", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType::make_struct("Range");
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("a"), Expr::make_i64(0)));
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("a"), Expr::make_var("b")));
        fn.body.push_back(Stmt::Return{
            Expr::make_struct_init("Range", {Expr::make_var("a"), Expr::make_var("b")})});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.vc_checks_failed == 0);
        CHECK(out.report.vc_checks_passed >= 2);
    }

    // 2. Invalid struct_init violating lo <= hi fails closed with StructInvariantViolation + witness
    {
        TelosModule mod;
        mod.ir_version = 12;
        mod.module_name = "vc_v12_struct_init_bad";
        mod.structs.push_back(make_range_struct());

        FuncDecl fn;
        fn.id = "fn:make_bad";
        fn.name = "make_bad";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.ret_type = TelosType::make_struct("Range");
        fn.body.push_back(Stmt::Return{
            Expr::make_struct_init("Range", {Expr::make_i64(10), Expr::make_i64(5)})});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.vc_checks_failed >= 1);
        const auto* d = find_diag(out.diagnostics, "StructInvariantViolation");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path.find(".body[0].value") != std::string::npos);
            CHECK(!d->message.empty());
        }
        bool has_cex_witness = false;
        const VcProofSummary vc = TelosVcProver::verify_module(mod);
        CHECK(vc.checks_failed >= 1);
        for (const auto& chk : vc.proof_checks) {
            if (chk.name.find("StructInvariantViolation") != std::string::npos &&
                !chk.witness_json.empty() && chk.witness_json != "{}") {
                has_cex_witness = true;
            }
        }
        CHECK(has_cex_witness);
    }

    // 3. Invalid field_set mutating r.lo above r.hi fails closed with StructInvariantViolation + witness
    {
        TelosModule mod;
        mod.ir_version = 12;
        mod.module_name = "vc_v12_field_set_bad";
        mod.structs.push_back(make_range_struct());

        FuncDecl fn;
        fn.id = "fn:break_range";
        fn.name = "break_range";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::ReadMem | EffectBits::WriteMem;
        fn.params = {ParamDecl{"r", TelosType::make_mut_ref(TelosType::make_struct("Range"))}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lt, Expr::make_field_get(Expr::make_var("r"), "hi"), Expr::make_i64(1000)));
        fn.body.push_back(Stmt::FieldSet{
            "r", "lo",
            Expr::make_binary(BinaryOp::Add, Expr::make_field_get(Expr::make_var("r"), "hi"),
                              Expr::make_i64(1))});
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        const VcProofSummary vc = TelosVcProver::verify_module(mod);
        CHECK(vc.checks_failed >= 1);
        const auto* d = find_diag(vc.diagnostics, "StructInvariantViolation");
        CHECK(d != nullptr);
        bool has_witness = false;
        for (const auto& chk : vc.proof_checks) {
            if (chk.name.find("StructInvariantViolation") != std::string::npos &&
                !chk.witness_json.empty() && chk.witness_json != "{}") {
                has_witness = true;
            }
        }
        CHECK(has_witness);
    }

    // 4. Valid field_set preserving lo <= hi passes Z3
    {
        TelosModule mod;
        mod.ir_version = 12;
        mod.module_name = "vc_v12_field_set_ok";
        mod.structs.push_back(make_range_struct());

        FuncDecl fn;
        fn.id = "fn:tighten_range";
        fn.name = "tighten_range";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::ReadMem | EffectBits::WriteMem;
        fn.params = {ParamDecl{"r", TelosType::make_mut_ref(TelosType::make_struct("Range"))}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::FieldSet{
            "r", "lo", Expr::make_field_get(Expr::make_var("r"), "hi")});
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.vc_checks_failed == 0);
        CHECK(out.report.vc_checks_passed >= 2);
    }

    // 5. Vacuous struct invariant fails closed with StructInvariantVacuous at $.structs[0].invariants
    {
        TelosModule mod;
        mod.ir_version = 12;
        mod.module_name = "vc_v12_struct_vacuous";
        StructDecl bad;
        bad.name = "Impossible";
        bad.visibility = Visibility::Public;
        bad.fields = {FieldDecl{"x", TelosType{TypeKind::I64}}};
        bad.invariants = {
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i64(0)),
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i64(0))),
        };
        mod.structs.push_back(std::move(bad));

        FuncDecl fn;
        fn.id = "fn:noop";
        fn.name = "noop";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Return{Expr::make_i64(0)});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        const auto* d = find_diag(out.diagnostics, "StructInvariantVacuous");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.structs[0].invariants");
        }
    }

    // 6. Automatic assumption propagation (ZERO requires boilerplate):
    //    6a. Range param -> hi - lo >= 0 with NO requires
    //    6b. StrSpan param -> slice_index(buf, span.off) proves off >= 0 from struct invariant!
    //    6c. Call returning Result<Range, i32> match Ok + VecBorrow + VecGet of vec<Range>
    {
        TelosModule mod;
        mod.ir_version = 12;
        mod.module_name = "vc_v12_auto_propagation";
        mod.structs.push_back(make_range_struct());

        StructDecl sspan;
        sspan.name = "StrSpan";
        sspan.visibility = Visibility::Public;
        sspan.fields = {
            FieldDecl{"off", TelosType{TypeKind::I64}},
            FieldDecl{"len", TelosType{TypeKind::I64}},
        };
        sspan.invariants = {
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("off"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("len"), Expr::make_i64(0)),
        };
        mod.structs.push_back(std::move(sspan));

        // 6a: width(r: Range) -> i64 with NO requires, proves ensures result >= 0
        {
            FuncDecl fn;
            fn.id = "fn:width";
            fn.name = "width";
            fn.visibility = Visibility::Public;
            fn.params = {ParamDecl{"r", TelosType::make_struct("Range")}};
            fn.ret_type = TelosType{TypeKind::I64};
            fn.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)));
            fn.body.push_back(Stmt::Return{Expr::make_binary(
                BinaryOp::Sub,
                Expr::make_field_get(Expr::make_var("r"), "hi"),
                Expr::make_field_get(Expr::make_var("r"), "lo"))});
            mod.functions.push_back(std::move(fn));
        }

        // 6b: read_span_byte(buf: slice<u8>, span: StrSpan) -> u8
        //     requires ONLY span.off < slice_len(buf); span.off >= 0 comes from StrSpan invariant!
        {
            FuncDecl fn;
            fn.id = "fn:read_span_byte";
            fn.name = "read_span_byte";
            fn.visibility = Visibility::Public;
            fn.effects = EffectBits::ReadMem;
            fn.params = {
                ParamDecl{"buf", TelosType::make_slice(TelosType{TypeKind::U8})},
                ParamDecl{"span", TelosType::make_struct("StrSpan")},
            };
            fn.ret_type = TelosType{TypeKind::U8};
            fn.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::Lt,
                Expr::make_field_get(Expr::make_var("span"), "off"),
                Expr::make_slice_len(Expr::make_var("buf"))));
            fn.body.push_back(Stmt::Return{Expr::make_slice_index(
                Expr::make_var("buf"),
                Expr::make_field_get(Expr::make_var("span"), "off"))});
            mod.functions.push_back(std::move(fn));
        }

        // 6c: Producer returning Result<Range, i32> with NO ensures, consumed via match Ok + VecBorrow + VecGet
        {
            FuncDecl prod;
            prod.id = "fn:try_range";
            prod.name = "try_range";
            prod.visibility = Visibility::Public;
            prod.params = {ParamDecl{"x", TelosType{TypeKind::I64}}};
            prod.ret_type = TelosType::make_result(TelosType::make_struct("Range"), TelosType{TypeKind::I32});
            Stmt::If cond;
            cond.cond = Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i64(0));
            cond.then_body.push_back(Stmt::Return{Expr::make_ok(
                TelosType::make_struct("Range"), TelosType{TypeKind::I32},
                Expr::make_struct_init("Range", {Expr::make_var("x"), Expr::make_var("x")}))});
            prod.body.push_back(std::move(cond));
            prod.body.push_back(Stmt::Return{Expr::make_err(
                TelosType::make_struct("Range"), TelosType{TypeKind::I32}, Expr::make_i32(-1))});
            mod.functions.push_back(std::move(prod));

            FuncDecl cons;
            cons.id = "fn:consume_ok_and_vec";
            cons.name = "consume_ok_and_vec";
            cons.visibility = Visibility::Public;
            cons.effects = EffectBits::ReadMem;
            cons.params = {
                ParamDecl{"x", TelosType{TypeKind::I64}},
                ParamDecl{"v", TelosType::make_ref(TelosType::make_vec(TelosType::make_struct("Range")))},
            };
            cons.ret_type = TelosType{TypeKind::I64};
            cons.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_vec_len(Expr::make_var("v")), Expr::make_i64(0)));
            cons.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)));
            cons.body.push_back(Stmt::Let{
                "res",
                TelosType::make_result(TelosType::make_struct("Range"), TelosType{TypeKind::I32}),
                Expr::make_call("fn:try_range", {Expr::make_var("x")})});
            Stmt::Match m;
            m.scrutinee = Expr::make_var("res");
            MatchArm ok_arm;
            ok_arm.variant_name = "Ok";
            ok_arm.bind_name = "r";
            ok_arm.body.push_back(Stmt::Return{Expr::make_binary(
                BinaryOp::Sub,
                Expr::make_field_get(Expr::make_var("r"), "hi"),
                Expr::make_field_get(Expr::make_var("r"), "lo"))});
            MatchArm err_arm;
            err_arm.variant_name = "Err";
            err_arm.bind_name = "e";
            err_arm.body.push_back(Stmt::Let{
                "vg",
                TelosType::make_struct("Range"),
                Expr::make_vec_get(Expr::make_var("v"), Expr::make_i64(0))});
            err_arm.body.push_back(Stmt::Return{Expr::make_binary(
                BinaryOp::Sub,
                Expr::make_field_get(Expr::make_var("vg"), "hi"),
                Expr::make_field_get(Expr::make_var("vg"), "lo"))});
            m.arms.push_back(std::move(ok_arm));
            m.arms.push_back(std::move(err_arm));
            cons.body.push_back(std::move(m));
            mod.functions.push_back(std::move(cons));

            // Also test vec_borrow directly passed to a helper taking ref<Range> with NO requires
            FuncDecl borrow_width;
            borrow_width.id = "fn:ref_width";
            borrow_width.name = "ref_width";
            borrow_width.visibility = Visibility::Public;
            borrow_width.effects = EffectBits::ReadMem;
            borrow_width.params = {ParamDecl{"r", TelosType::make_ref(TelosType::make_struct("Range"))}};
            borrow_width.ret_type = TelosType{TypeKind::I64};
            borrow_width.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)));
            borrow_width.body.push_back(Stmt::Return{Expr::make_binary(
                BinaryOp::Sub,
                Expr::make_field_get(Expr::make_var("r"), "hi"),
                Expr::make_field_get(Expr::make_var("r"), "lo"))});
            mod.functions.push_back(std::move(borrow_width));

            FuncDecl vec_borrow_use;
            vec_borrow_use.id = "fn:vec_borrow_width";
            vec_borrow_use.name = "vec_borrow_width";
            vec_borrow_use.visibility = Visibility::Public;
            vec_borrow_use.effects = EffectBits::ReadMem;
            vec_borrow_use.params = {
                ParamDecl{"v", TelosType::make_ref(TelosType::make_vec(TelosType::make_struct("Range")))},
            };
            vec_borrow_use.ret_type = TelosType{TypeKind::I64};
            vec_borrow_use.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_vec_len(Expr::make_var("v")), Expr::make_i64(0)));
            vec_borrow_use.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)));
            vec_borrow_use.body.push_back(Stmt::Return{Expr::make_call(
                "fn:ref_width",
                {Expr::make_vec_borrow(Expr::make_var("v"), Expr::make_i64(0))})});
            mod.functions.push_back(std::move(vec_borrow_use));

            // Directly proves vec_borrow(v, 0).lo >= 0 from VecBorrow invariant propagation!
            FuncDecl vec_borrow_lo;
            vec_borrow_lo.id = "fn:vec_borrow_lo";
            vec_borrow_lo.name = "vec_borrow_lo";
            vec_borrow_lo.visibility = Visibility::Public;
            vec_borrow_lo.effects = EffectBits::ReadMem;
            vec_borrow_lo.params = {
                ParamDecl{"v", TelosType::make_ref(TelosType::make_vec(TelosType::make_struct("Range")))},
            };
            vec_borrow_lo.ret_type = TelosType{TypeKind::I64};
            vec_borrow_lo.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_vec_len(Expr::make_var("v")), Expr::make_i64(0)));
            vec_borrow_lo.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)));
            vec_borrow_lo.body.push_back(Stmt::Return{
                Expr::make_field_get(Expr::make_vec_borrow(Expr::make_var("v"), Expr::make_i64(0)), "lo")});
            mod.functions.push_back(std::move(vec_borrow_lo));
        }

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.vc_checks_failed == 0);
        CHECK(out.report.slice_bounds_proved >= 2);
    }

    // 7. Cross-module refined struct (TelosVerifier::verify_workspace + proof key invalidation)
    {
        TelosModule lib;
        lib.ir_version = 12;
        lib.module_name = "range_lib";
        lib.structs.push_back(make_range_struct(Visibility::Public));
        {
            FuncDecl mk;
            mk.id = "fn:unit_range";
            mk.name = "unit_range";
            mk.visibility = Visibility::Public;
            mk.visibility_explicit = true;
            mk.params = {ParamDecl{"n", TelosType{TypeKind::I64}}};
            mk.ret_type = TelosType::make_struct("Range");
            mk.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i64(0)));
            mk.body.push_back(Stmt::Return{
                Expr::make_struct_init("Range", {Expr::make_var("n"), Expr::make_var("n")})});
            lib.functions.push_back(std::move(mk));
        }

        TelosModule app;
        app.ir_version = 12;
        app.module_name = "range_app";
        app.imports.push_back(ImportDecl{"range_lib", "rl", {}});
        {
            // Uses imported rl::Range param with NO requires and constructs a valid rl::Range
            FuncDecl fn;
            fn.id = "fn:app_width";
            fn.name = "app_width";
            fn.export_c = true;
            fn.visibility = Visibility::Public;
            fn.params = {ParamDecl{"r", TelosType::make_struct("rl::Range")}};
            fn.ret_type = TelosType{TypeKind::I64};
            fn.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)));
            fn.body.push_back(Stmt::Let{
                "copy", TelosType::make_struct("rl::Range"),
                Expr::make_struct_init("rl::Range",
                                       {Expr::make_field_get(Expr::make_var("r"), "lo"),
                                        Expr::make_field_get(Expr::make_var("r"), "hi")})});
            fn.body.push_back(Stmt::Let{
                "u", TelosType::make_struct("rl::Range"),
                Expr::make_call("rl::fn:unit_range",
                                {Expr::make_field_get(Expr::make_var("copy"), "lo")})});
            fn.body.push_back(Stmt::Return{Expr::make_binary(
                BinaryOp::Sub,
                Expr::make_field_get(Expr::make_var("u"), "hi"),
                Expr::make_field_get(Expr::make_var("u"), "lo"))});
            app.functions.push_back(std::move(fn));
        }

        const WorkspaceVerifyOutcome ws_ok = TelosVerifier::verify_workspace({lib, app});
        CHECK(ws_ok.ok);
        CHECK(ws_ok.report.vc_checks_failed == 0);

        // Cross-module invalid struct_init fails closed with StructInvariantViolation
        TelosModule app_bad = app;
        app_bad.functions[0].body[0] = Stmt::Let{
            "copy", TelosType::make_struct("rl::Range"),
            Expr::make_struct_init("rl::Range", {Expr::make_i64(20), Expr::make_i64(5)})};
        const WorkspaceVerifyOutcome ws_bad = TelosVerifier::verify_workspace({lib, app_bad});
        CHECK(!ws_bad.ok);
        CHECK(find_diag(ws_bad.diagnostics, "StructInvariantViolation") != nullptr);

        // Proof cache key invalidates cleanly when imported struct's invariant changes!
        TelosModule lib2 = lib;
        lib2.structs[0].invariants.push_back(
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("hi"), Expr::make_i64(100)));
        const std::unordered_map<std::string, const TelosModule*> avail1{
            {"range_lib", &lib}, {"range_app", &app}};
        const std::unordered_map<std::string, const TelosModule*> avail2{
            {"range_lib", &lib2}, {"range_app", &app}};
        const ImportBuildResult imp1 = build_imported_symbol_table(app, avail1);
        const ImportBuildResult imp2 = build_imported_symbol_table(app, avail2);
        CHECK(imp1.ok && imp2.ok);
        const std::string k1 =
            compute_fn_proof_key(app, app.functions[0], VcProofOptions{}, &imp1.table);
        const std::string k2 =
            compute_fn_proof_key(app, app.functions[0], VcProofOptions{}, &imp2.table);
        CHECK(k1 != k2);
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
    test_vc_stage2_hardening_regressions();
    test_vc_v5_byte_primitives_bitcast_subslice_slice_copy();
    test_vc_v8_fn_ptr_condvar_timeout_arc_clocks();
    test_vc_v12_struct_refinements();

    std::cout << "test_telos_vc: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
