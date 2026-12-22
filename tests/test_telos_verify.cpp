#include "telos/codec.hpp"
#include "telos/graph_lower.hpp"
#include "telos/ir.hpp"
#include "telos/synth_profile.hpp"
#include "telos/verifier.hpp"

#include "buffer_view.hpp"
#include "dendron/synth.hpp"

#include <nlohmann/json.hpp>

#include <algorithm>
#include <iostream>
#include <string>
#include <string_view>
#include <type_traits>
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

// Type-enforced verification barrier: VerifiedTelosModule cannot be default-constructed or constructed externally
static_assert(!std::is_default_constructible_v<telos::VerifiedTelosModule>);
static_assert(!std::is_constructible_v<
              telos::VerifiedTelosModule,
              telos::TelosModule,
              insight::InsightGraph,
              std::unordered_map<insight::NodeId, std::string>,
              std::unordered_map<std::string, insight::NodeId>,
              telos::TelosVerificationReport,
              dendron::synth::VerificationCertificate>);

bool has_diag_code(const std::vector<dendron::synth::RepairDiagnostic>& diags, std::string_view code) {
    return std::any_of(diags.begin(), diags.end(), [&](const auto& d) { return d.code == code; });
}

const dendron::synth::RepairDiagnostic* find_diag_code(
    const std::vector<dendron::synth::RepairDiagnostic>& diags,
    std::string_view code) {
    for (const auto& d : diags) {
        if (d.code == code) {
            return &d;
        }
    }
    return nullptr;
}

telos::TelosModule make_single_fn_module(telos::FuncDecl fn) {
    telos::TelosModule mod;
    mod.ir_version = 1;
    mod.module_name = "test_mod";
    mod.functions.push_back(std::move(fn));
    return mod;
}

// ============================================================================
// Test 1: Hello World Clean Verification
// ============================================================================

void test_verify_hello_world_clean() {
    using namespace telos;
    const TelosModule hw = make_hello_world_module();
    const TelosVerifyOutcome res = TelosVerifier::verify(hw);

    CHECK(res.ok);
    CHECK(res.verified.has_value());
    CHECK(res.diagnostics.empty());
    CHECK(res.report.graph_nodes > 0);
    CHECK(res.report.graph_edges > 0);
    CHECK(res.report.uninit_warnings == 0);
    CHECK(res.report.dead_branches == 0);
    CHECK(res.report.unreferenced_internal_symbols == 0);

    if (res.verified.has_value()) {
        CHECK(res.verified->module() == hw);
        CHECK(res.verified->graph().node_count() == res.report.graph_nodes);
        CHECK(res.verified->graph().edge_count() == res.report.graph_edges);
        CHECK(res.verified->symbol_id_to_node_id().contains("extern:puts"));
        CHECK(res.verified->symbol_id_to_node_id().contains("fn:main"));
        CHECK(res.verified->certificate().validated == true);
        CHECK(res.verified->certificate().z3_status == dendron::synth::ProofCheckStatus::Proven);
    }
}

// ============================================================================
// Test 2: IFDS Uninitialized Variable Tracking
// ============================================================================

void test_ifds_uninit_variable() {
    using namespace telos;

    // 2a. (let x i32) (no init) + (ret (var x)) -> UninitializedUse at $.functions[0].body[1]
    {
        FuncDecl fn;
        fn.id = "fn:main";
        fn.name = "main";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, std::nullopt});
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        const auto res = TelosVerifier::verify(make_single_fn_module(std::move(fn)));
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.uninit_warnings >= 1);
        const auto* d = find_diag_code(res.diagnostics, "UninitializedUse");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.functions[0].body[1]");
            CHECK(d->stage == dendron::synth::SynthStage::Validate);
        }
    }

    // 2b. (let x i32) initialized ONLY in then branch + (ret (var x)) -> UninitializedUse
    {
        FuncDecl fn;
        fn.id = "fn:check_partial";
        fn.name = "check_partial";
        fn.export_c = true;
        fn.params = {ParamDecl{"p", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, std::nullopt});

        Stmt::If if_stmt;
        if_stmt.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("p"), Expr::make_i32(0));
        if_stmt.then_body.push_back(Stmt::Assign{"x", Expr::make_i32(10)});
        fn.body.push_back(std::move(if_stmt));
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        const auto res = TelosVerifier::verify(make_single_fn_module(std::move(fn)));
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.uninit_warnings >= 1);
        const auto* d = find_diag_code(res.diagnostics, "UninitializedUse");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.functions[0].body[2]");
        }
    }

    // 2c. (let x i32) initialized in BOTH then and else branches + (ret (var x)) -> PASSES
    {
        FuncDecl fn;
        fn.id = "fn:check_both";
        fn.name = "check_both";
        fn.export_c = true;
        fn.params = {ParamDecl{"p", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, std::nullopt});

        Stmt::If if_stmt;
        if_stmt.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("p"), Expr::make_i32(0));
        if_stmt.then_body.push_back(Stmt::Assign{"x", Expr::make_i32(10)});
        if_stmt.else_body.push_back(Stmt::Assign{"x", Expr::make_i32(20)});
        fn.body.push_back(std::move(if_stmt));
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        const auto res = TelosVerifier::verify(make_single_fn_module(std::move(fn)));
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.uninit_warnings == 0);
        CHECK(res.diagnostics.empty());
    }

    // 2d. (let x i32) followed by (set x (add (var x) (i32 1))) (self-read on RHS) -> UninitializedUse
    {
        FuncDecl fn;
        fn.id = "fn:self_read";
        fn.name = "self_read";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, std::nullopt});
        fn.body.push_back(Stmt::Assign{
            "x",
            Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(1)),
        });
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        const auto res = TelosVerifier::verify(make_single_fn_module(std::move(fn)));
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.uninit_warnings >= 1);
        const auto* d = find_diag_code(res.diagnostics, "UninitializedUse");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.functions[0].body[1]");
        }
    }

    // 2e. Lexical shadowing inside if branch keeps inner uninit variable isolated from outer initialized one
    {
        FuncDecl fn;
        fn.id = "fn:shadow";
        fn.name = "shadow";
        fn.export_c = true;
        fn.params = {ParamDecl{"p", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(42)});

        Stmt::If if_stmt;
        if_stmt.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("p"), Expr::make_i32(0));
        if_stmt.then_body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, std::nullopt});
        if_stmt.then_body.push_back(Stmt::Return{Expr::make_var("x")});
        fn.body.push_back(std::move(if_stmt));
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        const auto res = TelosVerifier::verify(make_single_fn_module(std::move(fn)));
        CHECK(!res.ok);
        CHECK(res.report.uninit_warnings >= 1);
        const auto* d = find_diag_code(res.diagnostics, "UninitializedUse");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.functions[0].body[1].then_body[1]");
        }
    }

    // 2f. Shadowing an uninit outer variable inside both if/else branches does NOT initialize outer var
    {
        FuncDecl fn;
        fn.id = "fn:shadow_outer_uninit";
        fn.name = "shadow_outer_uninit";
        fn.export_c = true;
        fn.params = {ParamDecl{"p", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, std::nullopt});

        Stmt::If if_stmt;
        if_stmt.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("p"), Expr::make_i32(0));
        if_stmt.then_body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(1)});
        if_stmt.else_body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(2)});
        fn.body.push_back(std::move(if_stmt));
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        const auto res = TelosVerifier::verify(make_single_fn_module(std::move(fn)));
        CHECK(!res.ok);
        CHECK(res.report.uninit_warnings >= 1);
        const auto* d = find_diag_code(res.diagnostics, "UninitializedUse");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.functions[0].body[2]");
        }
    }
}

// ============================================================================
// Test 3: Z3 SMT Dead Branch Detection
// ============================================================================

void test_smt_dead_branches() {
    using namespace telos;

    // 3a. Contradictory branch: if (x > 5 && x < 2)
    {
        FuncDecl fn;
        fn.id = "fn:contradiction";
        fn.name = "contradiction";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};

        Stmt::If if_stmt;
        if_stmt.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(5)),
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(2)));
        if_stmt.then_body.push_back(Stmt::Return{Expr::make_i32(1)});
        if_stmt.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        fn.body.push_back(std::move(if_stmt));

        const TelosModule mod = make_single_fn_module(std::move(fn));

        const auto strict_res = TelosVerifier::verify(mod, TelosVerifyOptions{.strict_dead_branches = true});
        CHECK(!strict_res.ok);
        CHECK(!strict_res.verified.has_value());
        CHECK(strict_res.report.dead_branches >= 1);
        const auto* d = find_diag_code(strict_res.diagnostics, "DeadBranch");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == dendron::synth::SynthStage::FormalProof);
            CHECK(d->json_path == "$.functions[0].body[0]");
        }

        // 3d. Non-strict mode records dead_branches >= 1 as non-blocking
        const auto lenient_res = TelosVerifier::verify(mod, TelosVerifyOptions{.strict_dead_branches = false});
        CHECK(lenient_res.ok);
        CHECK(lenient_res.verified.has_value());
        CHECK(lenient_res.report.dead_branches >= 1);
        CHECK(lenient_res.diagnostics.empty());
    }

    // 3b. Nested contradictory branch: if (x > 5) { if (x < 2) { ... } }
    {
        FuncDecl fn;
        fn.id = "fn:nested_contradiction";
        fn.name = "nested_contradiction";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};

        Stmt::If inner_if;
        inner_if.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(2));
        inner_if.then_body.push_back(Stmt::Return{Expr::make_i32(99)});
        inner_if.else_body.push_back(Stmt::Return{Expr::make_i32(1)});

        Stmt::If outer_if;
        outer_if.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(5));
        outer_if.then_body.push_back(std::move(inner_if));
        outer_if.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        fn.body.push_back(std::move(outer_if));

        const auto res = TelosVerifier::verify(make_single_fn_module(std::move(fn)));
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.dead_branches >= 1);
        const auto* d = find_diag_code(res.diagnostics, "DeadBranch");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == dendron::synth::SynthStage::FormalProof);
            CHECK(d->json_path == "$.functions[0].body[0].then_body[0]");
        }
    }

    // 3c. Satisfiable branch: if (x > 0) -> PASSES with dead_branches == 0
    {
        FuncDecl fn;
        fn.id = "fn:sat_branch";
        fn.name = "sat_branch";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};

        Stmt::If if_stmt;
        if_stmt.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0));
        if_stmt.then_body.push_back(Stmt::Return{Expr::make_i32(1)});
        if_stmt.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        fn.body.push_back(std::move(if_stmt));

        const auto res = TelosVerifier::verify(make_single_fn_module(std::move(fn)));
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.dead_branches == 0);
        CHECK(!res.report.checked_branches.empty());
        if (res.verified.has_value()) {
            CHECK(res.verified->certificate().z3_status == dendron::synth::ProofCheckStatus::Proven);
        }
    }

    // 3e. Format SMT condition check with Call / LitBool / negative literal
    {
        const Expr e_bool = Expr::make_bool(true);
        CHECK(format_smt_condition(e_bool) == "1");
        const Expr e_false = Expr::make_bool(false);
        CHECK(format_smt_condition(e_false) == "0");
        const Expr e_call = Expr::make_call("fn:foo", {Expr::make_i32(1)});
        const std::string call_smt = format_smt_condition(e_call);
        CHECK(call_smt.starts_with("__call_"));
    }

    // 3f. Sequential independent branches do NOT produce false-positive DeadBranch
    {
        FuncDecl fn;
        fn.id = "fn:seq_branches";
        fn.name = "seq_branches";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});

        Stmt::If if1;
        if1.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(10));
        if1.then_body.push_back(Stmt::Assign{"acc", Expr::make_i32(1)});
        if1.else_body.push_back(Stmt::Assign{"acc", Expr::make_i32(2)});
        fn.body.push_back(std::move(if1));

        Stmt::If if2;
        if2.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(5));
        if2.then_body.push_back(Stmt::Assign{"acc", Expr::make_i32(3)});
        if2.else_body.push_back(Stmt::Assign{"acc", Expr::make_i32(4)});
        fn.body.push_back(std::move(if2));

        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});

        const auto res = TelosVerifier::verify(make_single_fn_module(std::move(fn)));
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.dead_branches == 0);
        CHECK(res.report.checked_branches.size() == 2);
    }

    // 3g. Boolean contradiction if (!flag && flag) is caught as DeadBranch
    {
        FuncDecl fn;
        fn.id = "fn:bool_contradiction";
        fn.name = "bool_contradiction";
        fn.export_c = true;
        fn.params = {ParamDecl{"flag", TelosType{TypeKind::Bool}}};
        fn.ret_type = TelosType{TypeKind::I32};

        Stmt::If if_stmt;
        if_stmt.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_unary(UnaryOp::Not, Expr::make_var("flag")),
            Expr::make_var("flag"));
        if_stmt.then_body.push_back(Stmt::Return{Expr::make_i32(1)});
        if_stmt.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        fn.body.push_back(std::move(if_stmt));

        const auto res = TelosVerifier::verify(make_single_fn_module(std::move(fn)));
        CHECK(!res.ok);
        CHECK(res.report.dead_branches >= 1);
        CHECK(has_diag_code(res.diagnostics, "DeadBranch"));
    }

    // 3h. Opaque call inside if condition is treated conservatively as feasible
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "call_cond";

        ExternFuncDecl pred;
        pred.id = "extern:check_flag";
        pred.c_name = "check_flag";
        pred.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        pred.ret_type = TelosType{TypeKind::Bool};
        pred.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(pred));

        FuncDecl fn;
        fn.id = "fn:main";
        fn.name = "main";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Ffi;

        Stmt::If if_stmt;
        if_stmt.cond = Expr::make_call("extern:check_flag", {Expr::make_var("x")});
        if_stmt.then_body.push_back(Stmt::Return{Expr::make_i32(1)});
        if_stmt.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        fn.body.push_back(std::move(if_stmt));
        mod.functions.push_back(std::move(fn));

        const auto res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.report.dead_branches == 0);
    }

    // 3i. Reassignment breaks prior SMT constraint:
    //     if (x > 5) { x = 0; if (x < 2) { return 1; } else { return 2; } } -> PASSES
    {
        FuncDecl fn;
        fn.id = "fn:reassign_branch";
        fn.name = "reassign_branch";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};

        Stmt::If inner_if;
        inner_if.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(2));
        inner_if.then_body.push_back(Stmt::Return{Expr::make_i32(1)});
        inner_if.else_body.push_back(Stmt::Return{Expr::make_i32(2)});

        Stmt::If outer_if;
        outer_if.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(5));
        outer_if.then_body.push_back(Stmt::Assign{"x", Expr::make_i32(0)});
        outer_if.then_body.push_back(std::move(inner_if));
        outer_if.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        fn.body.push_back(std::move(outer_if));

        const auto res = TelosVerifier::verify(make_single_fn_module(std::move(fn)));
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.dead_branches == 0);
    }

    // 3j. Lexical shadowing isolates inner variable from outer SMT constraint:
    //     if (x > 5) { let x: i32 = y; if (x < 2) { return 1; } else { return 2; } } -> PASSES
    {
        FuncDecl fn;
        fn.id = "fn:shadow_branch";
        fn.name = "shadow_branch";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"x", TelosType{TypeKind::I32}},
            ParamDecl{"y", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::I32};

        Stmt::If inner_if;
        inner_if.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(2));
        inner_if.then_body.push_back(Stmt::Return{Expr::make_i32(1)});
        inner_if.else_body.push_back(Stmt::Return{Expr::make_i32(2)});

        Stmt::If outer_if;
        outer_if.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(5));
        outer_if.then_body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_var("y")});
        outer_if.then_body.push_back(std::move(inner_if));
        outer_if.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        fn.body.push_back(std::move(outer_if));

        const auto res = TelosVerifier::verify(make_single_fn_module(std::move(fn)));
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.dead_branches == 0);
    }

    // 3k. Truncated CFG prefix enumeration (5+ sequential diamonds -> 32 paths > 16 cap):
    //     - if0: x > 10, if1..if4: independent params p1..p4, if5: x < 5 -> PASSES (no false DeadBranch)
    //     - local contradiction (x > 5 && x < 2) at if5 STILL FAILS with DeadBranch!
    {
        auto make_many_diamonds_fn = [](Expr final_cond) {
            FuncDecl fn;
            fn.id = "fn:many_diamonds";
            fn.name = "many_diamonds";
            fn.export_c = true;
            fn.params = {
                ParamDecl{"x", TelosType{TypeKind::I32}},
                ParamDecl{"p1", TelosType{TypeKind::I32}},
                ParamDecl{"p2", TelosType{TypeKind::I32}},
                ParamDecl{"p3", TelosType{TypeKind::I32}},
                ParamDecl{"p4", TelosType{TypeKind::I32}},
            };
            fn.ret_type = TelosType{TypeKind::I32};
            fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});

            auto add_diamond = [&](Expr cond, int32_t tval, int32_t fval) {
                Stmt::If s;
                s.cond = std::move(cond);
                s.then_body.push_back(Stmt::Assign{"acc", Expr::make_i32(tval)});
                s.else_body.push_back(Stmt::Assign{"acc", Expr::make_i32(fval)});
                fn.body.push_back(std::move(s));
            };

            add_diamond(Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(10)), 1, 2);
            add_diamond(Expr::make_binary(BinaryOp::Gt, Expr::make_var("p1"), Expr::make_i32(0)), 3, 4);
            add_diamond(Expr::make_binary(BinaryOp::Gt, Expr::make_var("p2"), Expr::make_i32(0)), 5, 6);
            add_diamond(Expr::make_binary(BinaryOp::Gt, Expr::make_var("p3"), Expr::make_i32(0)), 7, 8);
            add_diamond(Expr::make_binary(BinaryOp::Gt, Expr::make_var("p4"), Expr::make_i32(0)), 9, 10);
            add_diamond(std::move(final_cond), 11, 12);

            fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
            return fn;
        };

        // Satisfiable final branch x < 5 after 5 prior diamonds (32 prefix paths > 16 cap) -> PASSES
        {
            const auto res = TelosVerifier::verify(make_single_fn_module(make_many_diamonds_fn(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(5)))));
            CHECK(res.ok);
            CHECK(res.verified.has_value());
            CHECK(res.report.dead_branches == 0);
        }

        // Local contradiction (x > 5 && x < 2) after 5 prior diamonds -> STILL caught as DeadBranch
        {
            const auto res = TelosVerifier::verify(make_single_fn_module(make_many_diamonds_fn(
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(5)),
                    Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(2))))));
            CHECK(!res.ok);
            CHECK(!res.verified.has_value());
            CHECK(res.report.dead_branches >= 1);
            CHECK(has_diag_code(res.diagnostics, "DeadBranch"));
        }
    }
}

// ============================================================================
// Test 4: GraphStatsAnalyzer Dead Code Detection
// ============================================================================

void test_graph_stats_dead_code() {
    using namespace telos;

    auto make_orphan_module = [](bool export_orphan, bool call_orphan) {
        TelosModule mod = make_hello_world_module();

        FuncDecl orphan;
        orphan.id = "fn:orphan";
        orphan.name = "orphan";
        orphan.export_c = export_orphan;
        orphan.ret_type = TelosType{TypeKind::I32};
        orphan.body.push_back(Stmt::Return{Expr::make_i32(7)});
        mod.functions.push_back(std::move(orphan));

        if (call_orphan) {
            mod.functions[0].body.insert(
                mod.functions[0].body.begin(),
                Stmt::ExprStmt{Expr::make_call("fn:orphan", {})});
        }
        return mod;
    };

    // 4a. Uncalled internal fn:orphan fails with DeadCode when strict_dead_code = true
    {
        const auto mod = make_orphan_module(false, false);
        const auto res = TelosVerifier::verify(mod, TelosVerifyOptions{.strict_dead_code = true});
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.unreferenced_internal_symbols == 1);
        CHECK(res.report.dead_symbol_names.size() == 1);
        if (!res.report.dead_symbol_names.empty()) {
            CHECK(res.report.dead_symbol_names[0] == "orphan");
        }
        const auto* d = find_diag_code(res.diagnostics, "DeadCode");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.functions[1]");
            CHECK(d->stage == dendron::synth::SynthStage::Validate);
        }

        // Non-strict dead code allows it while still reporting the metric
        const auto lenient = TelosVerifier::verify(mod, TelosVerifyOptions{.strict_dead_code = false});
        CHECK(lenient.ok);
        CHECK(lenient.verified.has_value());
        CHECK(lenient.report.unreferenced_internal_symbols == 1);
    }

    // 4b. Marking fn:orphan export_c = true PASSES
    {
        const auto mod = make_orphan_module(true, false);
        const auto res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.unreferenced_internal_symbols == 0);
    }

    // 4c. Calling fn:orphan from fn:main PASSES
    {
        const auto mod = make_orphan_module(false, true);
        const auto res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.unreferenced_internal_symbols == 0);
    }
}

// ============================================================================
// Test 5: Speculative Patch Rollback & SDGSlicer Blast Radius + O(1) Rename
// ============================================================================

void test_speculative_patch_rollback_and_blast_radius() {
    using namespace telos;

    const TelosModule base = make_hello_world_module();
    const TelosModule base_snapshot = base;

    // 5a. Broken patch removing "extern:puts" fails cleanly with UnknownCallee; base is untouched
    {
        TelosPatch broken;
        broken.remove_symbol_ids.push_back("extern:puts");

        const PatchOutcome out = TelosVerifier::apply_and_verify_patch(base, broken);
        CHECK(!out.ok);
        CHECK(!out.verified.has_value());
        CHECK(base == base_snapshot);
        CHECK(has_diag_code(out.diagnostics, "UnknownCallee"));
        CHECK(out.blast_radius.removed_symbols.size() == 1);
        if (!out.blast_radius.removed_symbols.empty()) {
            CHECK(out.blast_radius.removed_symbols[0] == "extern:puts");
        }
        CHECK(out.blast_radius.backward_slice_nodes > 0);
    }

    // 5b. Valid patch adding internal helper fn:helper and updating fn:main to call it
    TelosModule after_patch1;
    {
        FuncDecl helper;
        helper.id = "fn:helper";
        helper.name = "helper";
        helper.export_c = false;
        helper.params = {ParamDecl{"v", TelosType{TypeKind::I32}}};
        helper.ret_type = TelosType{TypeKind::I32};
        helper.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Add, Expr::make_var("v"), Expr::make_i32(1))});

        FuncDecl new_main = base.functions[0];
        new_main.body.clear();
        new_main.body.push_back(
            Stmt::ExprStmt{Expr::make_call("extern:puts", {Expr::make_str_z("Hello, World!")})});
        new_main.body.push_back(Stmt::Let{
            "rc",
            TelosType{TypeKind::I32},
            Expr::make_call("fn:helper", {Expr::make_i32(-1)}),
        });
        new_main.body.push_back(Stmt::Return{Expr::make_var("rc")});

        TelosPatch p1;
        p1.upsert_functions.push_back(std::move(helper));
        p1.upsert_functions.push_back(std::move(new_main));

        const PatchOutcome out1 = TelosVerifier::apply_and_verify_patch(base, p1);
        CHECK(out1.ok);
        CHECK(out1.verified.has_value());
        CHECK(out1.diagnostics.empty());
        CHECK(out1.blast_radius.added_symbols.size() == 1);
        if (!out1.blast_radius.added_symbols.empty()) {
            CHECK(out1.blast_radius.added_symbols[0] == "fn:helper");
        }
        CHECK(out1.blast_radius.modified_symbols.size() == 1);
        if (!out1.blast_radius.modified_symbols.empty()) {
            CHECK(out1.blast_radius.modified_symbols[0] == "fn:main");
        }
        CHECK(out1.blast_radius.forward_slice_nodes > 0);
        CHECK(out1.blast_radius.backward_slice_nodes > 0);

        if (out1.verified.has_value()) {
            after_patch1 = out1.verified->module();
        }
    }

    // 5c. Second patch uses rename_symbols to rename fn:helper -> "helper_v2" in O(1)
    //     WITHOUT touching fn:main's Call::callee_id!
    {
        TelosPatch p2;
        p2.rename_symbols.push_back(SymbolRename{"fn:helper", "helper_v2"});

        const PatchOutcome out2 = TelosVerifier::apply_and_verify_patch(after_patch1, p2);
        CHECK(out2.ok);
        CHECK(out2.verified.has_value());
        CHECK(out2.diagnostics.empty());
        CHECK(out2.blast_radius.renamed_symbols.size() == 1);
        if (!out2.blast_radius.renamed_symbols.empty()) {
            CHECK(out2.blast_radius.renamed_symbols[0] == "fn:helper");
        }
        CHECK(out2.blast_radius.forward_slice_nodes > 0);
        CHECK(out2.blast_radius.backward_slice_nodes > 0);

        const auto& affected = out2.blast_radius.affected_symbol_ids;
        CHECK(std::find(affected.begin(), affected.end(), "fn:helper") != affected.end());
        CHECK(std::find(affected.begin(), affected.end(), "fn:main") != affected.end());

        if (out2.verified.has_value()) {
            const auto& renamed_mod = out2.verified->module();
            bool found_helper_v2 = false;
            for (const auto& f : renamed_mod.functions) {
                if (f.id == "fn:helper") {
                    found_helper_v2 = (f.name == "helper_v2");
                }
            }
            CHECK(found_helper_v2);
        }
    }

    // 5d. Invalid patch (unknown rename id / empty remove id) fails closed
    {
        TelosPatch invalid_p;
        invalid_p.rename_symbols.push_back(SymbolRename{"fn:does_not_exist", "renamed"});
        const PatchOutcome out = TelosVerifier::apply_and_verify_patch(base, invalid_p);
        CHECK(!out.ok);
        CHECK(!out.verified.has_value());
        CHECK(!out.diagnostics.empty());
    }

    // 5e. upsert_externs (add, modify) & extern rename
    {
        ExternFuncDecl ext_abs;
        ext_abs.id = "extern:abs";
        ext_abs.c_name = "abs";
        ext_abs.params = {ParamDecl{"v", TelosType{TypeKind::I32}}};
        ext_abs.ret_type = TelosType{TypeKind::I32};
        ext_abs.effects = EffectBits::Ffi;

        TelosPatch add_ext;
        add_ext.upsert_externs.push_back(ext_abs);
        const PatchOutcome out_add = TelosVerifier::apply_and_verify_patch(base, add_ext);
        CHECK(out_add.ok);
        CHECK(out_add.verified.has_value());
        CHECK(out_add.blast_radius.added_symbols.size() == 1);
        if (!out_add.blast_radius.added_symbols.empty()) {
            CHECK(out_add.blast_radius.added_symbols[0] == "extern:abs");
        }

        // Modify existing extern:abs and rename its c_name in a follow-up patch
        if (out_add.verified.has_value()) {
            ExternFuncDecl mod_abs = ext_abs;
            mod_abs.effects = EffectBits::Ffi | EffectBits::ReadMem;
            TelosPatch mod_ext;
            mod_ext.upsert_externs.push_back(mod_abs);
            const PatchOutcome out_mod =
                TelosVerifier::apply_and_verify_patch(out_add.verified->module(), mod_ext);
            CHECK(out_mod.ok);
            CHECK(out_mod.verified.has_value());
            CHECK(out_mod.blast_radius.modified_symbols.size() == 1);
            if (!out_mod.blast_radius.modified_symbols.empty()) {
                CHECK(out_mod.blast_radius.modified_symbols[0] == "extern:abs");
            }

            if (out_mod.verified.has_value()) {
                TelosPatch ren_ext;
                ren_ext.rename_symbols.push_back(SymbolRename{"extern:abs", "labs_compat"});
                const PatchOutcome out_ren =
                    TelosVerifier::apply_and_verify_patch(out_mod.verified->module(), ren_ext);
                CHECK(out_ren.ok);
                CHECK(out_ren.verified.has_value());
                CHECK(out_ren.blast_radius.renamed_symbols.size() == 1);
                if (out_ren.verified.has_value()) {
                    bool found = false;
                    for (const auto& e : out_ren.verified->module().externs) {
                        if (e.id == "extern:abs" && e.c_name == "labs_compat") {
                            found = true;
                        }
                    }
                    CHECK(found);
                }
            }
        }
    }

    // 5f. Patch validation diagnostics: DuplicateRemoveSymbol, DuplicateUpsertSymbol,
    //     SymbolKindConflict (extern colliding with function ID), DuplicateRename
    {
        TelosPatch dup_rem;
        dup_rem.remove_symbol_ids = {"extern:puts", "extern:puts"};
        const auto out_rem = TelosVerifier::apply_and_verify_patch(base, dup_rem);
        CHECK(!out_rem.ok);
        CHECK(has_diag_code(out_rem.diagnostics, "DuplicateRemoveSymbol"));

        ExternFuncDecl ext_collision;
        ext_collision.id = "fn:main";
        ext_collision.c_name = "main_ext";
        ext_collision.ret_type = TelosType{TypeKind::I32};
        TelosPatch kind_conflict;
        kind_conflict.upsert_externs.push_back(ext_collision);
        const auto out_conflict = TelosVerifier::apply_and_verify_patch(base, kind_conflict);
        CHECK(!out_conflict.ok);
        CHECK(has_diag_code(out_conflict.diagnostics, "SymbolKindConflict"));

        ExternFuncDecl dup_ext;
        dup_ext.id = "extern:foo";
        dup_ext.c_name = "foo";
        dup_ext.ret_type = TelosType{TypeKind::Void};
        TelosPatch dup_upsert;
        dup_upsert.upsert_externs = {dup_ext, dup_ext};
        const auto out_dup_up = TelosVerifier::apply_and_verify_patch(base, dup_upsert);
        CHECK(!out_dup_up.ok);
        CHECK(has_diag_code(out_dup_up.diagnostics, "DuplicateUpsertSymbol"));

        TelosPatch dup_ren;
        dup_ren.rename_symbols = {
            SymbolRename{"extern:puts", "puts_a"},
            SymbolRename{"extern:puts", "puts_b"},
        };
        const auto out_dup_ren = TelosVerifier::apply_and_verify_patch(base, dup_ren);
        CHECK(!out_dup_ren.ok);
        CHECK(has_diag_code(out_dup_ren.diagnostics, "DuplicateRename"));
    }
}

// ============================================================================
// Test 6: telos.ir.v1 dendron_synth Profile & Cryptographically Sealed Bundle
// ============================================================================

void test_dendron_synth_profile_sealed_bundle() {
    using namespace telos;
    using namespace dendron::synth;

    SynthesisRegistry registry;
    register_telos_synth_profile(registry);

    const auto prof = registry.find(kTelosSynthProfileName);
    CHECK(prof != nullptr);
    if (prof != nullptr) {
        CHECK(prof->artifact_kind == ArtifactKind::CustomEnvelope);
        CHECK(prof->trust_tier == TrustTier::StateMutating);
        CHECK(prof->auto_approve_verified == false);
    }

    // 6a. Export Draft-2020-12 JSON Schema & validate JSON structure
    const auto schema_res = registry.export_json_schema(kTelosSynthProfileName);
    CHECK(schema_res.ok());
    if (schema_res.ok()) {
        const auto parsed = nlohmann::json::parse(schema_res.value(), nullptr, false);
        CHECK(!parsed.is_discarded());
        CHECK(parsed.is_object());
        CHECK(parsed.contains("$schema"));
        CHECK(parsed["$schema"] == "https://json-schema.org/draft/2020-12/schema");
        CHECK(parsed.contains("properties"));
        CHECK(parsed["properties"].contains("ir_version"));
        CHECK(parsed["properties"]["ir_version"].contains("enum"));
        CHECK(parsed["properties"]["ir_version"]["enum"] == nlohmann::json::array({1, 2, 3, 4}));
        CHECK(parsed["properties"].contains("module_name"));
        CHECK(parsed["properties"].contains("structs"));
        CHECK(parsed["properties"].contains("enums"));
        CHECK(parsed["properties"].contains("externs"));
        CHECK(parsed["properties"].contains("functions"));
        CHECK(parsed["properties"].contains("tests"));
        CHECK(parsed.contains("$defs"));
        CHECK(parsed["$defs"].contains("TelosType"));
        CHECK(parsed["$defs"]["TelosType"].contains("oneOf"));
        CHECK(parsed["$defs"].contains("StructDecl"));
        CHECK(parsed["$defs"].contains("EnumDecl"));
        CHECK(parsed["$defs"].contains("TaintRole"));
        CHECK(parsed["$defs"].contains("TypestateOp"));
        CHECK(parsed["$defs"].contains("MatchArm"));
        CHECK(parsed["$defs"].contains("ExternFuncDecl"));
        CHECK(parsed["$defs"]["ExternFuncDecl"]["properties"].contains("requires"));
        CHECK(parsed["$defs"]["ExternFuncDecl"]["properties"].contains("ensures"));
        CHECK(parsed["$defs"]["ExternFuncDecl"]["properties"].contains("taint_role"));
        CHECK(parsed["$defs"]["ExternFuncDecl"]["properties"].contains("typestate_op"));
        CHECK(parsed["$defs"].contains("FuncDecl"));
        CHECK(parsed["$defs"]["FuncDecl"]["properties"].contains("taint_role"));
        CHECK(parsed["$defs"]["FuncDecl"]["properties"].contains("typestate_op"));
        CHECK(parsed["$defs"].contains("TestDecl"));
        CHECK(parsed["$defs"].contains("Stmt"));
        CHECK(parsed["$defs"].contains("Expr"));
        bool has_while_variant = false;
        bool has_match_variant = false;
        bool has_field_set_variant = false;
        bool has_deref_assign_variant = false;
        for (const auto& variant : parsed["$defs"]["Stmt"]["oneOf"]) {
            if (variant.contains("properties") && variant["properties"].contains("kind") &&
                variant["properties"]["kind"].contains("const")) {
                const auto& k = variant["properties"]["kind"]["const"];
                if (k == "while") has_while_variant = true;
                if (k == "match") has_match_variant = true;
                if (k == "field_set") has_field_set_variant = true;
                if (k == "deref_assign") has_deref_assign_variant = true;
            }
        }
        CHECK(has_while_variant);
        CHECK(has_match_variant);
        CHECK(has_field_set_variant);
        CHECK(has_deref_assign_variant);

        bool has_struct_init_expr = false;
        bool has_slice_index_expr = false;
        bool has_borrow_mut_expr = false;
        for (const auto& variant : parsed["$defs"]["Expr"]["oneOf"]) {
            if (variant.contains("properties") && variant["properties"].contains("kind") &&
                variant["properties"]["kind"].contains("const")) {
                const auto& k = variant["properties"]["kind"]["const"];
                if (k == "struct_init") has_struct_init_expr = true;
                if (k == "slice_index") has_slice_index_expr = true;
                if (k == "borrow_mut") has_borrow_mut_expr = true;
            }
        }
        CHECK(has_struct_init_expr);
        CHECK(has_slice_index_expr);
        CHECK(has_borrow_mut_expr);
    }

    const TelosModule hw = make_hello_world_module();
    HmacSha256Sealer sealer("telos-test-key", "super-secret-telos-hmac-key-0123456789");
    CHECK(sealer.valid());
    SynthesisPipeline pipeline(registry);

    // 6b. Verify & package canonical S-expr Hello World, then unpack & decode_lite3
    {
        SynthesisRequest req;
        req.profile_name = std::string(kTelosSynthProfileName);
        req.payload_json = encode_sexpr(hw);
        req.author_id = "agent:telos-tester";

        const SynthesisResult res = pipeline.verify_and_package(req, sealer, 1700000000000LL);
        CHECK(res.ok);
        CHECK(res.keyed_seal);
        CHECK(res.status == BundleStatus::Verified);
        CHECK(!res.bundle_lite3.empty());
        CHECK(res.diagnostics.empty());

        UnpackOptions uopts;
        uopts.require_keyed_seal = true;
        uopts.allow_verified_only = true;
        const lite3cpp::BufferView bv(res.bundle_lite3.data(), res.bundle_lite3.size());
        const auto unpacked = unpack_verified_bundle(
            bv, kTelosSynthProfileName, *telos_synth_schema(), sealer, uopts);
        CHECK(unpacked.ok());
        if (unpacked.ok()) {
            const auto decoded = decode_lite3(unpacked.value().payload_bytes);
            CHECK(decoded.ok);
            CHECK(decoded.value == hw);
        }
    }

    // 6c. Verify & package JSON Hello World, then unpack & decode_lite3
    {
        SynthesisRequest req;
        req.profile_name = std::string(kTelosSynthProfileName);
        req.payload_json = encode_json(hw);
        req.author_id = "agent:telos-tester";

        const SynthesisResult res = pipeline.verify_and_package(req, sealer, 1700000000001LL);
        CHECK(res.ok);
        CHECK(!res.bundle_lite3.empty());

        UnpackOptions uopts;
        uopts.require_keyed_seal = true;
        uopts.allow_verified_only = true;
        const lite3cpp::BufferView bv(res.bundle_lite3.data(), res.bundle_lite3.size());
        const auto unpacked = unpack_verified_bundle(
            bv, kTelosSynthProfileName, *telos_synth_schema(), sealer, uopts);
        CHECK(unpacked.ok());
        if (unpacked.ok()) {
            const auto decoded = decode_lite3(unpacked.value().payload_bytes);
            CHECK(decoded.ok);
            CHECK(decoded.value == hw);
        }
    }

    // 6d. Verify & package binary Lite3 Hello World, then unpack & decode_lite3
    {
        const auto enc = encode_lite3(hw);
        CHECK(enc.ok);
        SynthesisRequest req;
        req.profile_name = std::string(kTelosSynthProfileName);
        req.payload_lite3.assign(enc.value.data(), enc.value.data() + enc.value.size());
        req.author_id = "agent:telos-tester";

        const SynthesisResult res = pipeline.verify_and_package(req, sealer, 1700000000002LL);
        CHECK(res.ok);
        CHECK(res.certificate.z3_status == ProofCheckStatus::Proven);
        CHECK(!res.bundle_lite3.empty());

        UnpackOptions uopts;
        uopts.require_keyed_seal = true;
        uopts.allow_verified_only = true;
        const lite3cpp::BufferView bv(res.bundle_lite3.data(), res.bundle_lite3.size());
        const auto unpacked = unpack_verified_bundle(
            bv, kTelosSynthProfileName, *telos_synth_schema(), sealer, uopts);
        CHECK(unpacked.ok());
        if (unpacked.ok()) {
            const auto decoded = decode_lite3(unpacked.value().payload_bytes);
            CHECK(decoded.ok);
            CHECK(decoded.value == hw);
        }
    }

    // 6e. Uninitialized-variable module MUST be rejected by verify_and_package with UninitializedUse
    {
        FuncDecl bad_fn;
        bad_fn.id = "fn:main";
        bad_fn.name = "main";
        bad_fn.export_c = true;
        bad_fn.ret_type = TelosType{TypeKind::I32};
        bad_fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, std::nullopt});
        bad_fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        SynthesisRequest req;
        req.profile_name = std::string(kTelosSynthProfileName);
        req.payload_json = encode_sexpr(make_single_fn_module(std::move(bad_fn)));
        req.author_id = "agent:telos-tester";

        const SynthesisResult res = pipeline.verify_and_package(req, sealer, 1700000000003LL);
        CHECK(!res.ok);
        CHECK(res.bundle_lite3.empty());
        CHECK(has_diag_code(res.diagnostics, "UninitializedUse"));
    }

    // 6f. Strict profile rejects DeadBranch and DeadCode; non-strict dead-branch profile seals
    //     honestly with z3_status == Skipped (NOT Proven)
    {
        // Build module with a valid branch AND a dead branch (tests mixed-branch honesty too!)
        FuncDecl dead_br_fn;
        dead_br_fn.id = "fn:main";
        dead_br_fn.name = "main";
        dead_br_fn.export_c = true;
        dead_br_fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        dead_br_fn.ret_type = TelosType{TypeKind::I32};
        dead_br_fn.body.push_back(Stmt::Let{"r", TelosType{TypeKind::I32}, Expr::make_i32(0)});

        Stmt::If ok_if;
        ok_if.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0));
        ok_if.then_body.push_back(Stmt::Assign{"r", Expr::make_i32(1)});
        ok_if.else_body.push_back(Stmt::Assign{"r", Expr::make_i32(2)});
        dead_br_fn.body.push_back(std::move(ok_if));

        Stmt::If bad_if;
        bad_if.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(5)),
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(2)));
        bad_if.then_body.push_back(Stmt::Return{Expr::make_i32(99)});
        bad_if.else_body.push_back(Stmt::Return{Expr::make_var("r")});
        dead_br_fn.body.push_back(std::move(bad_if));

        const TelosModule dead_br_mod = make_single_fn_module(std::move(dead_br_fn));

        // Strict profile rejects DeadBranch
        {
            SynthesisRequest req;
            req.profile_name = std::string(kTelosSynthProfileName);
            req.payload_json = encode_json(dead_br_mod);
            req.author_id = "agent:telos-tester";

            const SynthesisResult res = pipeline.verify_and_package(req, sealer, 1700000000004LL);
            CHECK(!res.ok);
            CHECK(has_diag_code(res.diagnostics, "DeadBranch"));
        }

        // Strict profile rejects DeadCode
        {
            TelosModule dead_code_mod = hw;
            FuncDecl orphan;
            orphan.id = "fn:orphan";
            orphan.name = "orphan";
            orphan.export_c = false;
            orphan.ret_type = TelosType{TypeKind::I32};
            orphan.body.push_back(Stmt::Return{Expr::make_i32(1)});
            dead_code_mod.functions.push_back(std::move(orphan));

            SynthesisRequest req;
            req.profile_name = std::string(kTelosSynthProfileName);
            req.payload_json = encode_json(dead_code_mod);
            req.author_id = "agent:telos-tester";

            const SynthesisResult res = pipeline.verify_and_package(req, sealer, 1700000000005LL);
            CHECK(!res.ok);
            CHECK(has_diag_code(res.diagnostics, "DeadCode"));
        }

        // Non-strict dead-branch profile seals honestly with z3_status == Skipped (NOT Proven!)
        {
            SynthesisRegistry lenient_reg;
            register_telos_synth_profile(
                lenient_reg, TelosVerifyOptions{.strict_dead_branches = false});
            SynthesisPipeline lenient_pipe(lenient_reg);

            SynthesisRequest req;
            req.profile_name = std::string(kTelosSynthProfileName);
            req.payload_json = encode_json(dead_br_mod);
            req.author_id = "agent:telos-tester";

            const SynthesisResult res = lenient_pipe.verify_and_package(req, sealer, 1700000000006LL);
            CHECK(res.ok);
            CHECK(res.certificate.z3_status != ProofCheckStatus::Proven);
            CHECK(res.certificate.z3_status == ProofCheckStatus::Skipped);
            CHECK(!res.certificate.checks.empty());
            CHECK(!res.bundle_lite3.empty());

            UnpackOptions uopts;
            uopts.require_keyed_seal = true;
            uopts.allow_verified_only = true;
            const lite3cpp::BufferView bv(res.bundle_lite3.data(), res.bundle_lite3.size());
            const auto unpacked = unpack_verified_bundle(
                bv, kTelosSynthProfileName, *telos_synth_schema(), sealer, uopts);
            CHECK(unpacked.ok());
            if (unpacked.ok()) {
                CHECK(unpacked.value().certificate.z3_status == ProofCheckStatus::Skipped);
            }
        }
    }
}

// ============================================================================
// Test 7: TelosIR v0.2 Stmt::While Graph Lowering, IFDS, SMT & Test Patching
// ============================================================================

void test_graph_lower_while_and_ifds_uninit_across_loop() {
    using namespace telos;

    // 7a. let x i32 (uninit) assigned ONLY inside while body -> caught as UninitializedUse after loop
    {
        FuncDecl fn;
        fn.id = "fn:uninit_in_while";
        fn.name = "uninit_in_while";
        fn.export_c = true;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, std::nullopt});
        std::vector<Stmt> wbody;
        wbody.push_back(Stmt::Assign{"x", Expr::make_var("i")});
        wbody.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1))});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            {},
            std::nullopt,
            std::move(wbody)));
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        TelosModule mod = make_single_fn_module(std::move(fn));
        mod.ir_version = 2;

        const auto res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.uninit_warnings >= 1);
        const auto* d = find_diag_code(res.diagnostics, "UninitializedUse");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->json_path == "$.functions[0].body[3]");
        }
    }

    // 7b. Initialized let x i32 = 0 updated inside while (i < n) -> PASSES, and InsightGraph
    //     contains ControlKind::LoopHeader and ControlKind::LoopExit nodes
    TelosModule valid_loop_mod;
    {
        FuncDecl fn;
        fn.id = "fn:sum_loop";
        fn.name = "sum_loop";
        fn.export_c = true;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i32(0), Expr::make_var("n")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i32(1000))));
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i32(0), Expr::make_var("i")),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("n"))),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i32(0), Expr::make_var("x")),
                Expr::make_binary(
                    BinaryOp::Lte,
                    Expr::make_var("x"),
                    Expr::make_binary(BinaryOp::Mul, Expr::make_var("i"), Expr::make_i32(1000))))));
        std::vector<Stmt> wbody;
        wbody.push_back(Stmt::Assign{
            "x", Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_var("i"))});
        wbody.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1))});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            std::move(invs),
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
            std::move(wbody)));
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        valid_loop_mod = make_single_fn_module(std::move(fn));
        valid_loop_mod.ir_version = 2;

        const auto res = TelosVerifier::verify(valid_loop_mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.diagnostics.empty());
        CHECK(res.report.uninit_warnings == 0);
        CHECK(res.report.dead_branches == 0);

        if (res.verified.has_value()) {
            bool saw_loop_header = false;
            bool saw_loop_exit = false;
            for (const auto& [nid, node] : res.verified->graph().nodes()) {
                (void)nid;
                if (node.category == insight::NodeCategory::Control) {
                    if (node.subkind == static_cast<uint32_t>(insight::ControlKind::LoopHeader)) {
                        saw_loop_header = true;
                    } else if (node.subkind == static_cast<uint32_t>(insight::ControlKind::LoopExit)) {
                        saw_loop_exit = true;
                    }
                }
            }
            CHECK(saw_loop_header);
            CHECK(saw_loop_exit);
        }
    }

    // 7c. Contradictory while condition while (x > 5 && x < 2) -> caught as DeadBranch
    {
        FuncDecl fn;
        fn.id = "fn:dead_while";
        fn.name = "dead_while";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(5)),
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(2))),
            {},
            std::nullopt,
            {Stmt::Assign{"x", Expr::make_binary(BinaryOp::Sub, Expr::make_var("x"), Expr::make_i32(1))}}));
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});

        TelosModule mod = make_single_fn_module(std::move(fn));
        mod.ir_version = 2;

        const auto res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.dead_branches >= 1);
        const auto* d = find_diag_code(res.diagnostics, "DeadBranch");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == dendron::synth::SynthStage::FormalProof);
            CHECK(d->json_path == "$.functions[0].body[0]");
        }
    }

    // 7d. Pre-loop constraint + loop modifying x + post-loop branch on x -> PASSES (SSA bumped at entry & exit)
    //     Also exercises branch inside while body and cycle-safe CFG prefix path DFS across back-edge!
    {
        FuncDecl fn;
        fn.id = "fn:loop_ssa_post";
        fn.name = "loop_ssa_post";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"x", TelosType{TypeKind::I32}},
            ParamDecl{"n", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i32(0)));

        Stmt::If pre_if;
        pre_if.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(5));

        std::vector<Stmt> wbody;
        Stmt::If inner_if;
        inner_if.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0));
        inner_if.then_body.push_back(Stmt::Assign{
            "x", Expr::make_binary(BinaryOp::Sub, Expr::make_var("x"), Expr::make_i32(1))});
        inner_if.else_body.push_back(Stmt::Assign{"x", Expr::make_i32(0)});
        wbody.push_back(std::move(inner_if));
        wbody.push_back(Stmt::Assign{
            "n", Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_i32(1))});

        pre_if.then_body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("n"), Expr::make_i32(0)),
            {Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i32(0))},
            Expr::make_var("n"),
            std::move(wbody)));

        Stmt::If post_if;
        post_if.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(2));
        post_if.then_body.push_back(Stmt::Return{Expr::make_i32(1)});
        post_if.else_body.push_back(Stmt::Return{Expr::make_i32(2)});
        pre_if.then_body.push_back(std::move(post_if));

        pre_if.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        fn.body.push_back(std::move(pre_if));

        TelosModule mod = make_single_fn_module(std::move(fn));
        mod.ir_version = 2;

        const auto res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.dead_branches == 0);
    }

    // 7e. apply_and_verify_patch with upsert_tests & remove_test_ids succeeds & leaves base untouched
    {
        const TelosModule base = valid_loop_mod;
        const TelosModule base_snapshot = base;

        TelosPatch add_tests_patch;
        add_tests_patch.upsert_tests.push_back(TestDecl{
            "test:sum_0",
            "fn:sum_loop",
            {Expr::make_i32(0)},
            Expr::make_i32(0),
            false,
        });
        add_tests_patch.upsert_tests.push_back(TestDecl{
            "test:sum_4",
            "fn:sum_loop",
            {Expr::make_i32(4)},
            Expr::make_i32(6),
            true,
        });

        const PatchOutcome out1 = TelosVerifier::apply_and_verify_patch(base, add_tests_patch);
        CHECK(out1.ok);
        CHECK(out1.verified.has_value());
        CHECK(out1.diagnostics.empty());
        CHECK(base == base_snapshot);
        CHECK(base.tests.empty());

        if (out1.verified.has_value()) {
            const TelosModule with_tests = out1.verified->module();
            CHECK(with_tests.tests.size() == 2);

            // Update test:sum_4 and remove test:sum_0 in a second patch
            TelosPatch mod_tests_patch;
            mod_tests_patch.remove_test_ids = {"test:sum_0"};
            mod_tests_patch.upsert_tests.push_back(TestDecl{
                "test:sum_4",
                "fn:sum_loop",
                {Expr::make_i32(5)},
                Expr::make_i32(10),
                false,
            });
            const PatchOutcome out2 =
                TelosVerifier::apply_and_verify_patch(with_tests, mod_tests_patch);
            CHECK(out2.ok);
            CHECK(out2.verified.has_value());
            CHECK(with_tests.tests.size() == 2);  // base untouched!
            if (out2.verified.has_value()) {
                const auto& final_tests = out2.verified->module().tests;
                CHECK(final_tests.size() == 1);
                if (final_tests.size() == 1) {
                    CHECK(final_tests[0].id == "test:sum_4");
                    CHECK(final_tests[0].expected_ret == Expr::make_i32(10));
                }
            }

            // Fail-closed checks: unknown remove_test_id, duplicate remove_test_id, duplicate upsert_test,
            // and invalid test target
            TelosPatch bad_rem;
            bad_rem.remove_test_ids = {"test:does_not_exist"};
            const auto out_bad_rem = TelosVerifier::apply_and_verify_patch(with_tests, bad_rem);
            CHECK(!out_bad_rem.ok);
            CHECK(has_diag_code(out_bad_rem.diagnostics, "UnknownTestId"));

            TelosPatch dup_rem;
            dup_rem.remove_test_ids = {"test:sum_0", "test:sum_0"};
            const auto out_dup_rem = TelosVerifier::apply_and_verify_patch(with_tests, dup_rem);
            CHECK(!out_dup_rem.ok);
            CHECK(has_diag_code(out_dup_rem.diagnostics, "DuplicateRemoveTest"));

            TelosPatch dup_up;
            dup_up.upsert_tests = {with_tests.tests[0], with_tests.tests[0]};
            const auto out_dup_up = TelosVerifier::apply_and_verify_patch(with_tests, dup_up);
            CHECK(!out_dup_up.ok);
            CHECK(has_diag_code(out_dup_up.diagnostics, "DuplicateUpsertTest"));

            TelosPatch bad_target;
            bad_target.upsert_tests.push_back(TestDecl{
                "test:bad_fn",
                "fn:nonexistent",
                {},
                std::nullopt,
                false,
            });
            const auto out_bad_t = TelosVerifier::apply_and_verify_patch(with_tests, bad_target);
            CHECK(!out_bad_t.ok);
            CHECK(has_diag_code(out_bad_t.diagnostics, "UnknownTestTarget"));
        }
    }
}

// ============================================================================
// Test 8: TelosVerificationReport::paths_truncated Propagation
// ============================================================================

void test_paths_truncated_reporting() {
    using namespace telos;

    // 8a. Small function (2 feasible paths <= kMaxSynthPathsPerFn = 64) -> paths_truncated == false
    {
        FuncDecl fn;
        fn.id = "fn:small_branch";
        fn.name = "small_branch";
        fn.export_c = true;
        fn.params = {ParamDecl{"flag", TelosType{TypeKind::Bool}}};
        fn.ret_type = TelosType{TypeKind::I32};

        Stmt::If br;
        br.cond = Expr::make_var("flag");
        br.then_body.push_back(Stmt::Return{Expr::make_i32(1)});
        br.else_body.push_back(Stmt::Return{Expr::make_i32(2)});
        fn.body.push_back(std::move(br));

        TelosModule mod = make_single_fn_module(std::move(fn));
        mod.ir_version = 2;
        mod.tests.push_back(TestDecl{
            "test:small_true",
            "fn:small_branch",
            {Expr::make_bool(true)},
            Expr::make_i32(1),
            false,
        });

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.feasible_paths == 2);
        CHECK(!res.report.paths_truncated);
        if (res.verified.has_value()) {
            CHECK(!res.verified->report().paths_truncated);
            bool saw_not_truncated_detail = false;
            for (const auto& chk : res.verified->certificate().checks) {
                if (chk.name == "test_soundness_and_coverage") {
                    saw_not_truncated_detail = (chk.detail.find("(truncated)") == std::string::npos);
                }
            }
            CHECK(saw_not_truncated_detail);
        }
    }

    // 8b. 7 independent boolean branches (2^7 = 128 > kMaxSynthPathsPerFn = 64) -> paths_truncated == true
    {
        FuncDecl fn;
        fn.id = "fn:seven_branches";
        fn.name = "seven_branches";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};

        std::vector<Expr> test_args;
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        for (int k = 0; k < 7; ++k) {
            const std::string pname = "b" + std::to_string(k);
            fn.params.push_back(ParamDecl{pname, TelosType{TypeKind::Bool}});
            test_args.push_back(Expr::make_bool(false));

            Stmt::If br;
            br.cond = Expr::make_var(pname);
            br.then_body.push_back(Stmt::Assign{
                "acc",
                Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i32(1 << k)),
            });
            fn.body.push_back(std::move(br));
        }
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});

        TelosModule mod = make_single_fn_module(std::move(fn));
        mod.ir_version = 2;
        mod.tests.push_back(TestDecl{
            "test:all_false",
            "fn:seven_branches",
            std::move(test_args),
            Expr::make_i32(0),
            false,
        });

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.feasible_paths == 64);
        CHECK(res.report.paths_truncated);
        if (res.verified.has_value()) {
            CHECK(res.verified->report().paths_truncated);
            bool saw_truncated_detail = false;
            for (const auto& chk : res.verified->certificate().checks) {
                if (chk.name == "test_soundness_and_coverage") {
                    saw_truncated_detail = (chk.detail.find("(truncated)") != std::string::npos);
                }
            }
            CHECK(saw_truncated_detail);
        }
    }
}

void test_v4_patch_globals_and_schema() {
    using namespace telos;

    const std::string schema = build_telos_json_schema();
    CHECK(schema.find("\"globals\"") != std::string::npos);
    CHECK(schema.find("\"GlobalDecl\"") != std::string::npos);
    CHECK(schema.find("\"mut_slice\"") != std::string::npos);
    CHECK(schema.find("\"with_lock\"") != std::string::npos);

    FuncDecl fn;
    fn.id = "fn:main";
    fn.name = "main";
    fn.export_c = true;
    fn.ret_type = TelosType{TypeKind::I32};
    fn.body.push_back(Stmt::Return{Expr::make_i32(0)});

    TelosModule base = make_single_fn_module(std::move(fn));
    base.ir_version = 4;

    TelosPatch add_g;
    add_g.upsert_globals.push_back(GlobalDecl{
        "global:c",
        "g_c",
        TelosType::make_atomic(TelosType{TypeKind::I64}),
        Expr::make_i64(0),
    });
    const PatchOutcome out1 = TelosVerifier::apply_and_verify_patch(base, add_g);
    CHECK(out1.ok);
    CHECK(out1.verified.has_value());
    CHECK(base.globals.empty());  // base untouched!
    if (out1.verified.has_value()) {
        const TelosModule with_g = out1.verified->module();
        CHECK(with_g.globals.size() == 1);
        CHECK(with_g.globals[0].id == "global:c");

        TelosPatch rm_g;
        rm_g.remove_global_ids = {"global:c"};
        const PatchOutcome out2 = TelosVerifier::apply_and_verify_patch(with_g, rm_g);
        CHECK(out2.ok);
        CHECK(out2.verified.has_value());
        if (out2.verified.has_value()) {
            CHECK(out2.verified->module().globals.empty());
        }

        TelosPatch bad_rm;
        bad_rm.remove_global_ids = {"global:missing"};
        const PatchOutcome out3 = TelosVerifier::apply_and_verify_patch(with_g, bad_rm);
        CHECK(!out3.ok);
        CHECK(has_diag_code(out3.diagnostics, "UnknownGlobalId"));
    }
}

void test_patch_global_decl_blast_radius() {
    using namespace telos;

    auto contains = [](const std::vector<std::string>& v, std::string_view item) {
        return std::find(v.begin(), v.end(), item) != v.end();
    };

    // 1. Base module with:
    //    - g:counter (atomic<i64>, init 0) read by fn:reader
    //    - g:mtx (mutex<i64>, init 10) locked via with_lock by fn:locker
    //    - fn:unrelated (pure i64 returning 99) to verify blast-radius specificity
    TelosModule base;
    base.ir_version = 4;
    base.module_name = "global_blast_mod";
    base.globals.push_back(GlobalDecl{
        "g:counter",
        "g_counter",
        TelosType::make_atomic(TelosType{TypeKind::I64}),
        Expr::make_i64(0),
    });
    base.globals.push_back(GlobalDecl{
        "g:mtx",
        "g_mtx",
        TelosType::make_mutex(TelosType{TypeKind::I64}),
        Expr::make_i64(10),
    });

    FuncDecl reader;
    reader.id = "fn:reader";
    reader.name = "reader";
    reader.export_c = true;
    reader.effects = EffectBits::Lock;
    reader.ret_type = TelosType{TypeKind::I64};
    reader.body.push_back(Stmt::Return{
        Expr::make_atomic_load(Expr::make_var("g_counter"), MemoryOrder::SeqCst)});
    base.functions.push_back(std::move(reader));

    FuncDecl locker;
    locker.id = "fn:locker";
    locker.name = "locker";
    locker.export_c = true;
    locker.effects = EffectBits::Lock;
    locker.ret_type = TelosType{TypeKind::I64};
    locker.body.push_back(Stmt::make_with_lock(
        Expr::make_var("g_mtx"),
        "guard",
        {Stmt::Return{Expr::make_deref(Expr::make_var("guard"))}}));
    base.functions.push_back(std::move(locker));

    FuncDecl unrelated;
    unrelated.id = "fn:unrelated";
    unrelated.name = "unrelated";
    unrelated.export_c = true;
    unrelated.effects = EffectBits::Pure;
    unrelated.ret_type = TelosType{TypeKind::I64};
    unrelated.body.push_back(Stmt::Return{Expr::make_i64(99)});
    base.functions.push_back(std::move(unrelated));

    const TelosVerifyOutcome base_ver = TelosVerifier::verify(base);
    CHECK(base_ver.ok);

    // 2. Patch modifying g:counter init 0 -> 42 (affects g:counter & fn:reader, NOT fn:unrelated/fn:locker)
    {
        TelosPatch mod_g;
        mod_g.upsert_globals.push_back(GlobalDecl{
            "g:counter",
            "g_counter",
            TelosType::make_atomic(TelosType{TypeKind::I64}),
            Expr::make_i64(42),
        });
        const PatchOutcome out = TelosVerifier::apply_and_verify_patch(base, mod_g);
        CHECK(out.ok);
        CHECK(out.verified.has_value());
        CHECK(contains(out.blast_radius.modified_symbols, "g:counter"));
        CHECK(contains(out.blast_radius.affected_symbol_ids, "g:counter"));
        CHECK(contains(out.blast_radius.affected_symbol_ids, "fn:reader"));
        CHECK(!contains(out.blast_radius.affected_symbol_ids, "fn:unrelated"));
        CHECK(!contains(out.blast_radius.affected_symbol_ids, "fn:locker"));
        CHECK(out.blast_radius.forward_slice_nodes > 0 ||
              out.blast_radius.backward_slice_nodes > 0);
    }

    // 3. Patch modifying g:mtx (Mutex<i64> used via with_lock in fn:locker)
    {
        TelosPatch mod_m;
        mod_m.upsert_globals.push_back(GlobalDecl{
            "g:mtx",
            "g_mtx",
            TelosType::make_mutex(TelosType{TypeKind::I64}),
            Expr::make_i64(77),
        });
        const PatchOutcome out = TelosVerifier::apply_and_verify_patch(base, mod_m);
        CHECK(out.ok);
        CHECK(out.verified.has_value());
        CHECK(contains(out.blast_radius.modified_symbols, "g:mtx"));
        CHECK(contains(out.blast_radius.affected_symbol_ids, "g:mtx"));
        CHECK(contains(out.blast_radius.affected_symbol_ids, "fn:locker"));
        CHECK(!contains(out.blast_radius.affected_symbol_ids, "fn:unrelated"));
        CHECK(!contains(out.blast_radius.affected_symbol_ids, "fn:reader"));
    }

    // 4. Patch adding an unused global g:extra (affects ONLY g:extra, NOT fn:reader/fn:unrelated)
    {
        TelosPatch add_g;
        add_g.upsert_globals.push_back(GlobalDecl{
            "g:extra",
            "g_extra",
            TelosType::make_atomic(TelosType{TypeKind::I64}),
            Expr::make_i64(7),
        });
        const PatchOutcome out = TelosVerifier::apply_and_verify_patch(base, add_g);
        CHECK(out.ok);
        CHECK(contains(out.blast_radius.added_symbols, "g:extra"));
        CHECK(contains(out.blast_radius.affected_symbol_ids, "g:extra"));
        CHECK(!contains(out.blast_radius.affected_symbol_ids, "fn:reader"));
        CHECK(!contains(out.blast_radius.affected_symbol_ids, "fn:unrelated"));
    }

    // 5. Patch removing g:counter (breaks fn:reader, records g:counter & fn:reader in affected_symbol_ids)
    {
        TelosPatch rm_g;
        rm_g.remove_global_ids = {"g:counter"};
        const PatchOutcome out = TelosVerifier::apply_and_verify_patch(base, rm_g);
        CHECK(!out.ok);
        CHECK(contains(out.blast_radius.removed_symbols, "g:counter"));
        CHECK(contains(out.blast_radius.affected_symbol_ids, "g:counter"));
        CHECK(contains(out.blast_radius.affected_symbol_ids, "fn:reader"));
        CHECK(!contains(out.blast_radius.affected_symbol_ids, "fn:unrelated"));
    }

    // 6. Cross-kind ID collision checks (SymbolKindConflict):
    //    (a) upserting a global with an existing function ID
    {
        TelosPatch bad_g;
        bad_g.upsert_globals.push_back(GlobalDecl{
            "fn:reader",
            "g_collide",
            TelosType::make_atomic(TelosType{TypeKind::I64}),
            Expr::make_i64(0),
        });
        const PatchOutcome out = TelosVerifier::apply_and_verify_patch(base, bad_g);
        CHECK(!out.ok);
        CHECK(has_diag_code(out.diagnostics, "SymbolKindConflict"));
    }
    //    (b) upserting a function with an existing global ID
    {
        FuncDecl bad_fn;
        bad_fn.id = "g:counter";
        bad_fn.name = "collide_fn";
        bad_fn.export_c = true;
        bad_fn.ret_type = TelosType{TypeKind::I64};
        bad_fn.body.push_back(Stmt::Return{Expr::make_i64(0)});

        TelosPatch p;
        p.upsert_functions.push_back(std::move(bad_fn));
        const PatchOutcome out = TelosVerifier::apply_and_verify_patch(base, p);
        CHECK(!out.ok);
        CHECK(has_diag_code(out.diagnostics, "SymbolKindConflict"));
    }
    //    (c) upserting an extern with an existing global ID
    {
        ExternFuncDecl bad_ext;
        bad_ext.id = "g:counter";
        bad_ext.c_name = "collide_ext";
        bad_ext.ret_type = TelosType{TypeKind::I64};

        TelosPatch p;
        p.upsert_externs.push_back(std::move(bad_ext));
        const PatchOutcome out = TelosVerifier::apply_and_verify_patch(base, p);
        CHECK(!out.ok);
        CHECK(has_diag_code(out.diagnostics, "SymbolKindConflict"));
    }
}

}  // namespace

int main() {
    test_verify_hello_world_clean();
    test_ifds_uninit_variable();
    test_smt_dead_branches();
    test_graph_stats_dead_code();
    test_speculative_patch_rollback_and_blast_radius();
    test_dendron_synth_profile_sealed_bundle();
    test_graph_lower_while_and_ifds_uninit_across_loop();
    test_paths_truncated_reporting();
    test_v4_patch_globals_and_schema();
    test_patch_global_decl_blast_radius();

    std::cout << "test_telos_verify: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
