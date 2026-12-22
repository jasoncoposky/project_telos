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

bool has_diag_containing(const std::vector<dendron::synth::RepairDiagnostic>& diags,
                         std::string_view code,
                         std::string_view substr) {
    for (const auto& d : diags) {
        if (d.code == code && d.message.find(substr) != std::string::npos) {
            return true;
        }
    }
    return false;
}

// ============================================================================
// Test 1: Valid Slice Loop Bounds Proof & Off-by-One / Negative Index Failures
// ============================================================================

void test_slice_bounds_valid_and_off_by_one() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 1a. Valid slice traversal loop with default strict overflow checks:
    //     count_positive(s: slice<i32>) -> i64
    //     while (i < slice_len(s)) with invariant 0 <= i && i <= slice_len(s) && 0 <= acc && acc <= i
    //     and decreases slice_len(s) - i
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "slice_valid_mod";

        FuncDecl fn;
        fn.id = "fn:count_positive";
        fn.name = "count_positive";
        fn.export_c = true;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)),
            Expr::make_binary(
                BinaryOp::Lte,
                Expr::make_var("result"),
                Expr::make_slice_len(Expr::make_var("s")))));

        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I64}, Expr::make_i64(0)});

        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(
                BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")))));
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("acc")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("acc"), Expr::make_var("i"))));

        std::vector<Stmt> loop_body;
        loop_body.push_back(Stmt::Let{
            "elem",
            TelosType{TypeKind::I32},
            Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i")),
        });
        Stmt::If if_pos;
        if_pos.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("elem"), Expr::make_i32(0));
        if_pos.then_body.push_back(Stmt::Assign{
            "acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i64(1))});
        loop_body.push_back(std::move(if_pos));
        loop_body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i")),
            std::move(loop_body)));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.diagnostics.empty());
        CHECK(res.report.slice_bounds_proved >= 1);
        CHECK(res.report.loops_proved == 1);
        CHECK(res.report.overflow_proved);
        CHECK(res.report.vc_checks_failed == 0);
    }

    // 1b. Valid bounded sum_slice(s: slice<i32>) -> i32 (verifies slice_index + array select consistency!)
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "sum_slice_mod";

        FuncDecl fn;
        fn.id = "fn:sum_slice";
        fn.name = "sum_slice";
        fn.export_c = true;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});

        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(
                BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")))));

        std::vector<Stmt> loop_body;
        loop_body.push_back(Stmt::Assign{
            "acc",
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_var("acc"),
                Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i"))),
        });
        loop_body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i")),
            std::move(loop_body)));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));

        TelosVerifyOptions opts;
        opts.strict_overflow_checks = false;
        const TelosVerifyOutcome res = TelosVerifier::verify(mod, opts);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.slice_bounds_proved >= 1);
        CHECK(res.report.loops_proved == 1);
    }

    // 1c. Off-by-one bug: while (i <= slice_len(s)) indexing slice_index(s, i)
    //     -> FAILS with SliceOutOfBounds + concrete witness_json containing i and s_len!
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "slice_off_by_one";

        FuncDecl fn;
        fn.id = "fn:sum_off_by_one";
        fn.name = "sum_off_by_one";
        fn.export_c = true;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});

        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(
                BinaryOp::Lte,
                Expr::make_var("i"),
                Expr::make_binary(
                    BinaryOp::Add, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(1)))));

        std::vector<Stmt> loop_body;
        loop_body.push_back(Stmt::Assign{
            "acc",
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_var("acc"),
                Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i"))),
        });
        loop_body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub,
                Expr::make_binary(
                    BinaryOp::Add, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(1)),
                Expr::make_var("i")),
            std::move(loop_body)));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));

        TelosVerifyOptions opts;
        opts.strict_overflow_checks = false;
        const TelosVerifyOutcome res = TelosVerifier::verify(mod, opts);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        const auto* d = find_diag(res.diagnostics, "SliceOutOfBounds");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            CHECK(!d->witness_json.empty());
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            CHECK(w.contains("i"));
            CHECK(w.contains("s_len"));
            if (w.contains("i") && w.contains("s_len")) {
                CHECK(w["i"].get<int64_t>() == w["s_len"].get<int64_t>());
            }
        }
    }

    // 1d. Negative / unguarded index on a function with NO requires/ensures at all!
    //     Must STILL prove SliceIndex bounds and fail with SliceOutOfBounds + witness!
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "slice_unguarded";

        FuncDecl fn;
        fn.id = "fn:get_unchecked";
        fn.name = "get_unchecked";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})},
            ParamDecl{"idx", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(
            Stmt::Return{Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("idx"))});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        const auto* d = find_diag(res.diagnostics, "SliceOutOfBounds");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            CHECK(!d->witness_json.empty());
            const auto w = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!w.is_discarded());
            CHECK(w.contains("idx"));
            CHECK(w.contains("s_len"));
            if (w.contains("idx") && w.contains("s_len")) {
                const int64_t idx_v = w["idx"].get<int64_t>();
                const int64_t len_v = w["s_len"].get<int64_t>();
                CHECK(idx_v < 0 || idx_v >= len_v);
            }
        }
    }

    // 1e. Guarded i32 index with requires 0 <= idx && idx < slice_len(s) + array select consistency
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "slice_guarded_i32";

        FuncDecl fn;
        fn.id = "fn:get_checked";
        fn.name = "get_checked";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})},
            ParamDecl{"idx", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("idx"), Expr::make_i64(0)),
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("idx"), Expr::make_slice_len(Expr::make_var("s")))));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_var("result"),
            Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("idx"))));
        fn.body.push_back(
            Stmt::Return{Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("idx"))});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.slice_bounds_proved >= 1);
    }
}

// ============================================================================
// Test 2: Struct, MutRef FieldSet, Result<T,E>, and Match Contract Proofs
// ============================================================================

void test_struct_mutref_and_result_match_vcs() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 2a. make_point + translate_point (mut_ref<Point> + FieldSet) -> PASSES!
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "point_vc_mod";
        mod.structs.push_back(StructDecl{
            "Point",
            {
                FieldDecl{"x", TelosType{TypeKind::I32}},
                FieldDecl{"y", TelosType{TypeKind::I32}},
            },
        });

        FuncDecl make_pt;
        make_pt.id = "fn:make_point";
        make_pt.name = "make_point";
        make_pt.export_c = true;
        make_pt.params = {
            ParamDecl{"x", TelosType{TypeKind::I32}},
            ParamDecl{"y", TelosType{TypeKind::I32}},
        };
        make_pt.ret_type = TelosType::make_struct("Point");
        make_pt.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::Eq,
                Expr::make_field_get(Expr::make_var("result"), "x"),
                Expr::make_var("x")),
            Expr::make_binary(
                BinaryOp::Eq,
                Expr::make_field_get(Expr::make_var("result"), "y"),
                Expr::make_var("y"))));
        make_pt.body.push_back(Stmt::Return{Expr::make_struct_init(
            "Point", {Expr::make_var("x"), Expr::make_var("y")})});
        mod.functions.push_back(std::move(make_pt));

        FuncDecl trans;
        trans.id = "fn:translate_point";
        trans.name = "translate_point";
        trans.export_c = true;
        trans.effects = EffectBits::WriteMem;
        trans.params = {
            ParamDecl{"p", TelosType::make_mut_ref(TelosType::make_struct("Point"))},
            ParamDecl{"dx", TelosType{TypeKind::I32}},
            ParamDecl{"dy", TelosType{TypeKind::I32}},
        };
        trans.ret_type = TelosType{TypeKind::Void};
        trans.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::Gte,
                    Expr::make_field_get(Expr::make_var("p"), "x"),
                    Expr::make_i32(-1000)),
                Expr::make_binary(
                    BinaryOp::Lte,
                    Expr::make_field_get(Expr::make_var("p"), "x"),
                    Expr::make_i32(1000))),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::Gte,
                    Expr::make_field_get(Expr::make_var("p"), "y"),
                    Expr::make_i32(-1000)),
                Expr::make_binary(
                    BinaryOp::Lte,
                    Expr::make_field_get(Expr::make_var("p"), "y"),
                    Expr::make_i32(1000)))));
        trans.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("dx"), Expr::make_i32(-1000)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("dx"), Expr::make_i32(1000))),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("dy"), Expr::make_i32(-1000)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("dy"), Expr::make_i32(1000)))));
        trans.body.push_back(Stmt::make_field_set(
            "p",
            "x",
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_field_get(Expr::make_var("p"), "x"),
                Expr::make_var("dx"))));
        trans.body.push_back(Stmt::make_field_set(
            "p",
            "y",
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_field_get(Expr::make_var("p"), "y"),
                Expr::make_var("dy"))));
        mod.functions.push_back(std::move(trans));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.diagnostics.empty());
        CHECK(res.report.overflow_proved);
        CHECK(res.report.overflow_proved_fn_ids.size() == 2);
    }

    // 2b. safe_div_result(a, b) -> result<i32, i32> + Match caller unwrap_or_zero -> PASSES!
    auto make_div_and_unwrap_mod = [](bool buggy_err_arm) {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "result_match_mod";

        const TelosType res_ty =
            TelosType::make_result(TelosType{TypeKind::I32}, TelosType{TypeKind::I32});

        FuncDecl safe_div;
        safe_div.id = "fn:safe_div_result";
        safe_div.name = "safe_div_result";
        safe_div.export_c = true;
        safe_div.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        safe_div.ret_type = res_ty;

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
        guard.then_body.push_back(Stmt::Return{Expr::make_ok(
            TelosType{TypeKind::I32},
            TelosType{TypeKind::I32},
            Expr::make_binary(BinaryOp::Div, Expr::make_var("a"), Expr::make_var("b")))});
        guard.else_body.push_back(Stmt::Return{Expr::make_err(
            TelosType{TypeKind::I32}, TelosType{TypeKind::I32}, Expr::make_i32(-1))});
        safe_div.body.push_back(std::move(guard));
        mod.functions.push_back(std::move(safe_div));

        FuncDecl unwrap;
        unwrap.id = "fn:unwrap_nonneg";
        unwrap.name = "unwrap_nonneg";
        unwrap.export_c = true;
        unwrap.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        unwrap.ret_type = TelosType{TypeKind::I32};
        unwrap.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(0)));

        unwrap.body.push_back(Stmt::Let{
            "res",
            res_ty,
            Expr::make_call("fn:safe_div_result", {Expr::make_var("a"), Expr::make_var("b")}),
        });

        std::vector<MatchArm> arms;
        {
            std::vector<Stmt> ok_body;
            Stmt::If if_neg;
            if_neg.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("v"), Expr::make_i32(0));
            if_neg.then_body.push_back(Stmt::Return{Expr::make_i32(0)});
            if_neg.else_body.push_back(Stmt::Return{Expr::make_var("v")});
            ok_body.push_back(std::move(if_neg));
            arms.emplace_back("Ok", std::string("v"), std::move(ok_body));
        }
        {
            std::vector<Stmt> err_body;
            if (buggy_err_arm) {
                err_body.push_back(Stmt::Return{Expr::make_var("e")});
            } else {
                err_body.push_back(Stmt::Return{Expr::make_i32(0)});
            }
            arms.emplace_back("Err", std::string("e"), std::move(err_body));
        }
        unwrap.body.push_back(Stmt::make_match(Expr::make_var("res"), std::move(arms)));
        mod.functions.push_back(std::move(unwrap));
        return mod;
    };

    {
        const TelosVerifyOutcome res = TelosVerifier::verify(make_div_and_unwrap_mod(false));
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.diagnostics.empty());
    }

    // 2c. Buggy Err arm returning `e` (unconstrained, can be negative!) violates `ensures result >= 0`
    {
        const TelosVerifyOutcome res = TelosVerifier::verify(make_div_and_unwrap_mod(true));
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        const auto* d = find_diag(res.diagnostics, "PostconditionNotMet");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
        }
    }
}

// ============================================================================
// Test 3: insight_analysis IFDS Taint Analysis
// ============================================================================

void test_ifds_taint_analysis() {
    using namespace telos;

    auto make_taint_base = []() {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "taint_mod";

        ExternFuncDecl src;
        src.id = "extern:read_untrusted";
        src.c_name = "read_untrusted";
        src.ret_type = TelosType{TypeKind::StrZ};
        src.effects = EffectBits::Ffi | EffectBits::Io;
        src.taint_role = TaintRole::Source;
        mod.externs.push_back(std::move(src));

        ExternFuncDecl san;
        san.id = "extern:sanitize_sql";
        san.c_name = "sanitize_sql";
        san.params = {ParamDecl{"raw", TelosType{TypeKind::StrZ}}};
        san.ret_type = TelosType{TypeKind::StrZ};
        san.effects = EffectBits::Ffi;
        san.taint_role = TaintRole::Sanitizer;
        mod.externs.push_back(std::move(san));

        ExternFuncDecl sink;
        sink.id = "extern:exec_sql";
        sink.c_name = "exec_sql";
        sink.params = {ParamDecl{"query", TelosType{TypeKind::StrZ}}};
        sink.ret_type = TelosType{TypeKind::I32};
        sink.effects = EffectBits::Ffi | EffectBits::Io;
        sink.taint_role = TaintRole::Sink;
        mod.externs.push_back(std::move(sink));

        return mod;
    };

    // 3a. Direct Source -> Sink fails TaintViolation
    {
        TelosModule mod = make_taint_base();
        FuncDecl fn;
        fn.id = "fn:direct_taint";
        fn.name = "direct_taint";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Ffi | EffectBits::Io;
        fn.body.push_back(Stmt::Let{
            "raw",
            TelosType{TypeKind::StrZ},
            Expr::make_call("extern:read_untrusted", {}),
        });
        fn.body.push_back(Stmt::Return{
            Expr::make_call("extern:exec_sql", {Expr::make_var("raw")}),
        });
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.taint_violations == 1);
        const auto* d = find_diag(res.diagnostics, "TaintViolation");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == dendron::synth::SynthStage::Validate);
        }

        // Non-strict mode passes while still recording taint_violations == 1
        TelosVerifyOptions lenient;
        lenient.strict_taint = false;
        const TelosVerifyOutcome lenient_res = TelosVerifier::verify(mod, lenient);
        CHECK(lenient_res.ok);
        CHECK(lenient_res.verified.has_value());
        CHECK(lenient_res.report.taint_violations == 1);
    }

    // 3b. Multi-hop DFG: let copy = raw; exec_sql(copy) -> fails TaintViolation
    {
        TelosModule mod = make_taint_base();
        FuncDecl fn;
        fn.id = "fn:multihop_taint";
        fn.name = "multihop_taint";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Ffi | EffectBits::Io;
        fn.body.push_back(Stmt::Let{
            "raw",
            TelosType{TypeKind::StrZ},
            Expr::make_call("extern:read_untrusted", {}),
        });
        fn.body.push_back(Stmt::Let{
            "copy",
            TelosType{TypeKind::StrZ},
            Expr::make_var("raw"),
        });
        fn.body.push_back(Stmt::Return{
            Expr::make_call("extern:exec_sql", {Expr::make_var("copy")}),
        });
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(res.report.taint_violations == 1);
        CHECK(find_diag(res.diagnostics, "TaintViolation") != nullptr);
    }

    // 3c. Sanitized flow: read_untrusted() -> sanitize_sql(raw) -> exec_sql(clean) -> PASSES!
    {
        TelosModule mod = make_taint_base();
        FuncDecl fn;
        fn.id = "fn:sanitized_flow";
        fn.name = "sanitized_flow";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Ffi | EffectBits::Io;
        fn.body.push_back(Stmt::Let{
            "raw",
            TelosType{TypeKind::StrZ},
            Expr::make_call("extern:read_untrusted", {}),
        });
        fn.body.push_back(Stmt::Let{
            "clean",
            TelosType{TypeKind::StrZ},
            Expr::make_call("extern:sanitize_sql", {Expr::make_var("raw")}),
        });
        fn.body.push_back(Stmt::Return{
            Expr::make_call("extern:exec_sql", {Expr::make_var("clean")}),
        });
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.taint_violations == 0);
        CHECK(res.diagnostics.empty());
    }

    // 3d. Interprocedural taint: read_untrusted() -> pass_through(raw) -> exec_sql(forwarded)
    {
        TelosModule mod = make_taint_base();
        FuncDecl helper;
        helper.id = "fn:pass_through";
        helper.name = "pass_through";
        helper.export_c = false;
        helper.params = {ParamDecl{"s", TelosType{TypeKind::StrZ}}};
        helper.ret_type = TelosType{TypeKind::StrZ};
        helper.body.push_back(Stmt::Return{Expr::make_var("s")});
        mod.functions.push_back(std::move(helper));

        FuncDecl fn;
        fn.id = "fn:interproc_taint";
        fn.name = "interproc_taint";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Ffi | EffectBits::Io;
        fn.body.push_back(Stmt::Let{
            "raw",
            TelosType{TypeKind::StrZ},
            Expr::make_call("extern:read_untrusted", {}),
        });
        fn.body.push_back(Stmt::Let{
            "forwarded",
            TelosType{TypeKind::StrZ},
            Expr::make_call("fn:pass_through", {Expr::make_var("raw")}),
        });
        fn.body.push_back(Stmt::Return{
            Expr::make_call("extern:exec_sql", {Expr::make_var("forwarded")}),
        });
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(res.report.taint_violations == 1);
        CHECK(find_diag(res.diagnostics, "TaintViolation") != nullptr);
    }
}

// ============================================================================
// Test 4: insight_analysis IDE Typestate Analysis
// ============================================================================

void test_ide_typestate_analysis() {
    using namespace telos;

    auto make_handle_file_base = []() {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "typestate_handle_mod";

        ExternFuncDecl open_f;
        open_f.id = "extern:open_file";
        open_f.c_name = "open_file";
        open_f.ret_type = TelosType::make_handle("File");
        open_f.effects = EffectBits::Ffi | EffectBits::Io;
        open_f.typestate_op = TypestateOp::Open;
        mod.externs.push_back(std::move(open_f));

        ExternFuncDecl read_f;
        read_f.id = "extern:read_file";
        read_f.c_name = "read_file";
        read_f.params = {ParamDecl{"f", TelosType::make_ref(TelosType::make_handle("File"))}};
        read_f.ret_type = TelosType{TypeKind::I32};
        read_f.effects = EffectBits::Ffi | EffectBits::Io;
        read_f.typestate_op = TypestateOp::Use;
        mod.externs.push_back(std::move(read_f));

        ExternFuncDecl close_f;
        close_f.id = "extern:close_file";
        close_f.c_name = "close_file";
        close_f.params = {ParamDecl{"f", TelosType::make_handle("File")}};
        close_f.ret_type = TelosType{TypeKind::Void};
        close_f.effects = EffectBits::Ffi | EffectBits::Io;
        close_f.typestate_op = TypestateOp::Close;
        mod.externs.push_back(std::move(close_f));

        return mod;
    };

    auto make_copy_fd_base = []() {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "typestate_fd_mod";

        ExternFuncDecl open_fd;
        open_fd.id = "extern:open_fd";
        open_fd.c_name = "open_fd";
        open_fd.ret_type = TelosType{TypeKind::I32};
        open_fd.effects = EffectBits::Ffi | EffectBits::Io;
        open_fd.typestate_op = TypestateOp::Open;
        mod.externs.push_back(std::move(open_fd));

        ExternFuncDecl read_fd;
        read_fd.id = "extern:read_fd";
        read_fd.c_name = "read_fd";
        read_fd.params = {ParamDecl{"fd", TelosType{TypeKind::I32}}};
        read_fd.ret_type = TelosType{TypeKind::I32};
        read_fd.effects = EffectBits::Ffi | EffectBits::Io;
        read_fd.typestate_op = TypestateOp::Use;
        mod.externs.push_back(std::move(read_fd));

        ExternFuncDecl close_fd;
        close_fd.id = "extern:close_fd";
        close_fd.c_name = "close_fd";
        close_fd.params = {ParamDecl{"fd", TelosType{TypeKind::I32}}};
        close_fd.ret_type = TelosType{TypeKind::Void};
        close_fd.effects = EffectBits::Ffi | EffectBits::Io;
        close_fd.typestate_op = TypestateOp::Close;
        mod.externs.push_back(std::move(close_fd));

        return mod;
    };

    // 4a. Valid lifecycle: open_file() -> read_file(borrow f) -> close_file(f) -> PASSES!
    {
        TelosModule mod = make_handle_file_base();
        FuncDecl fn;
        fn.id = "fn:valid_file_ops";
        fn.name = "valid_file_ops";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Ffi | EffectBits::Io;
        fn.body.push_back(Stmt::Let{
            "f",
            TelosType::make_handle("File"),
            Expr::make_call("extern:open_file", {}),
        });
        fn.body.push_back(Stmt::Let{
            "n",
            TelosType{TypeKind::I32},
            Expr::make_call("extern:read_file", {Expr::make_borrow("f")}),
        });
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("extern:close_file", {Expr::make_var("f")}),
        });
        fn.body.push_back(Stmt::Return{Expr::make_var("n")});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.report.typestate_violations == 0);
        CHECK(res.diagnostics.empty());
    }

    // 4b. ResourceLeak (straight-line forgetting close_file) -> FAILS TypestateViolation
    {
        TelosModule mod = make_handle_file_base();
        FuncDecl fn;
        fn.id = "fn:leak_straight";
        fn.name = "leak_straight";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Ffi | EffectBits::Io;
        fn.body.push_back(Stmt::Let{
            "f",
            TelosType::make_handle("File"),
            Expr::make_call("extern:open_file", {}),
        });
        fn.body.push_back(Stmt::Let{
            "n",
            TelosType{TypeKind::I32},
            Expr::make_call("extern:read_file", {Expr::make_borrow("f")}),
        });
        fn.body.push_back(Stmt::Return{Expr::make_var("n")});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.typestate_violations == 1);
        CHECK(has_diag_containing(res.diagnostics, "TypestateViolation", "RESOURCE_LEAK"));

        // Non-strict typestate passes while reporting typestate_violations == 1
        TelosVerifyOptions lenient;
        lenient.strict_typestate = false;
        const TelosVerifyOutcome lenient_res = TelosVerifier::verify(mod, lenient);
        CHECK(lenient_res.ok);
        CHECK(lenient_res.verified.has_value());
        CHECK(lenient_res.report.typestate_violations == 1);
    }

    // 4c. ResourceLeak on an early-return branch -> FAILS TypestateViolation (RESOURCE_LEAK)
    {
        TelosModule mod = make_handle_file_base();
        FuncDecl fn;
        fn.id = "fn:leak_early_return";
        fn.name = "leak_early_return";
        fn.export_c = true;
        fn.params = {ParamDecl{"abort_early", TelosType{TypeKind::Bool}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Ffi | EffectBits::Io;
        fn.body.push_back(Stmt::Let{
            "f",
            TelosType::make_handle("File"),
            Expr::make_call("extern:open_file", {}),
        });
        Stmt::If early;
        early.cond = Expr::make_var("abort_early");
        early.then_body.push_back(Stmt::Return{Expr::make_i32(-1)});
        fn.body.push_back(std::move(early));
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("extern:close_file", {Expr::make_var("f")}),
        });
        fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.typestate_violations == 1);
        CHECK(has_diag_containing(res.diagnostics, "TypestateViolation", "RESOURCE_LEAK"));
    }

    // 4d. UseAfterClose on Copy i32 fd -> FAILS TypestateViolation (USE_AFTER_CLOSE)
    {
        TelosModule mod = make_copy_fd_base();
        FuncDecl fn;
        fn.id = "fn:use_after_close_fd";
        fn.name = "use_after_close_fd";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Ffi | EffectBits::Io;
        fn.body.push_back(Stmt::Let{
            "fd",
            TelosType{TypeKind::I32},
            Expr::make_call("extern:open_fd", {}),
        });
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("extern:close_fd", {Expr::make_var("fd")}),
        });
        fn.body.push_back(Stmt::Return{
            Expr::make_call("extern:read_fd", {Expr::make_var("fd")}),
        });
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.typestate_violations == 1);
        CHECK(has_diag_containing(res.diagnostics, "TypestateViolation", "USE_AFTER_CLOSE"));
    }

    // 4e. DoubleClose on Copy i32 fd -> FAILS TypestateViolation (DOUBLE_CLOSE)
    {
        TelosModule mod = make_copy_fd_base();
        FuncDecl fn;
        fn.id = "fn:double_close_fd";
        fn.name = "double_close_fd";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Ffi | EffectBits::Io;
        fn.body.push_back(Stmt::Let{
            "fd",
            TelosType{TypeKind::I32},
            Expr::make_call("extern:open_fd", {}),
        });
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("extern:close_fd", {Expr::make_var("fd")}),
        });
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("extern:close_fd", {Expr::make_var("fd")}),
        });
        fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(!res.ok);
        CHECK(!res.verified.has_value());
        CHECK(res.report.typestate_violations == 1);
        CHECK(has_diag_containing(res.diagnostics, "TypestateViolation", "DOUBLE_CLOSE"));
    }

    // 4f. Interprocedural factory idiom: open_wrapper() returns handle<File> without false leak;
    //     caller closing it passes; caller forgetting to close fails with RESOURCE_LEAK!
    {
        auto make_factory_mod = [&](bool caller_closes) {
            TelosModule mod = make_handle_file_base();

            FuncDecl factory;
            factory.id = "fn:open_wrapper";
            factory.name = "open_wrapper";
            factory.export_c = false;
            factory.ret_type = TelosType::make_handle("File");
            factory.effects = EffectBits::Ffi | EffectBits::Io;
            factory.body.push_back(Stmt::Let{
                "f",
                TelosType::make_handle("File"),
                Expr::make_call("extern:open_file", {}),
            });
            factory.body.push_back(Stmt::Return{Expr::make_var("f")});
            mod.functions.push_back(std::move(factory));

            FuncDecl caller;
            caller.id = "fn:caller";
            caller.name = "caller";
            caller.export_c = true;
            caller.ret_type = TelosType{TypeKind::I32};
            caller.effects = EffectBits::Ffi | EffectBits::Io;
            caller.body.push_back(Stmt::Let{
                "h",
                TelosType::make_handle("File"),
                Expr::make_call("fn:open_wrapper", {}),
            });
            if (caller_closes) {
                caller.body.push_back(Stmt::ExprStmt{
                    Expr::make_call("extern:close_file", {Expr::make_var("h")}),
                });
            }
            caller.body.push_back(Stmt::Return{Expr::make_i32(0)});
            mod.functions.push_back(std::move(caller));
            return mod;
        };

        const TelosVerifyOutcome clean_res = TelosVerifier::verify(make_factory_mod(true));
        CHECK(clean_res.ok);
        CHECK(clean_res.verified.has_value());
        CHECK(clean_res.report.typestate_violations == 0);

        const TelosVerifyOutcome leak_res = TelosVerifier::verify(make_factory_mod(false));
        CHECK(!leak_res.ok);
        CHECK(leak_res.report.typestate_violations == 1);
        CHECK(has_diag_containing(leak_res.diagnostics, "TypestateViolation", "RESOURCE_LEAK"));
    }
}

// ============================================================================
// Test 5: Enum Match Fallthrough Merge, DerefAssign, and While FieldSet Havoc
// ============================================================================

void test_enum_match_deref_and_fieldset_while_havoc() {
    using namespace telos;

    // 5a. Custom EnumDecl + non-returning Match arms merged via ite_symval
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "enum_match_merge";
        mod.enums.push_back(EnumDecl{
            "Status",
            {
                VariantDecl{"Ok", std::nullopt},
                VariantDecl{"Fail", TelosType{TypeKind::I32}},
            },
        });

        FuncDecl fn;
        fn.id = "fn:status_code";
        fn.name = "status_code";
        fn.export_c = true;
        fn.params = {ParamDecl{"st", TelosType::make_enum("Status")}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(0)));

        fn.body.push_back(Stmt::Let{"out", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        std::vector<MatchArm> arms;
        arms.emplace_back("Ok", std::nullopt, std::vector<Stmt>{Stmt::Assign{"out", Expr::make_i32(0)}});
        {
            Stmt::If if_pos;
            if_pos.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("c"), Expr::make_i32(0));
            if_pos.then_body.push_back(Stmt::Assign{"out", Expr::make_var("c")});
            if_pos.else_body.push_back(Stmt::Assign{"out", Expr::make_i32(1)});
            std::vector<Stmt> fail_body;
            fail_body.push_back(std::move(if_pos));
            arms.emplace_back("Fail", std::string("c"), std::move(fail_body));
        }
        fn.body.push_back(Stmt::make_match(Expr::make_var("st"), std::move(arms)));
        fn.body.push_back(Stmt::Return{Expr::make_var("out")});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome res = TelosVerifier::verify(mod);
        CHECK(res.ok);
        CHECK(res.verified.has_value());
        CHECK(res.diagnostics.empty());
    }

    // 5b. Deref + DerefAssign on mut_ref<i32>
    {
        auto make_bump = [](bool with_requires) {
            TelosModule mod;
            mod.ir_version = 3;
            mod.module_name = "deref_assign_mod";
            FuncDecl fn;
            fn.id = "fn:bump";
            fn.name = "bump";
            fn.export_c = true;
            fn.effects = EffectBits::WriteMem;
            fn.params = {ParamDecl{"c", TelosType::make_mut_ref(TelosType{TypeKind::I32})}};
            fn.ret_type = TelosType{TypeKind::Void};
            if (with_requires) {
                fn.requires_exprs.push_back(Expr::make_binary(
                    BinaryOp::Lt,
                    Expr::make_deref(Expr::make_var("c")),
                    Expr::make_i32(1000)));
            }
            fn.body.push_back(Stmt::make_deref_assign(
                "c",
                Expr::make_binary(
                    BinaryOp::Add, Expr::make_deref(Expr::make_var("c")), Expr::make_i32(1))));
            mod.functions.push_back(std::move(fn));
            return mod;
        };

        const TelosVerifyOutcome ok_res = TelosVerifier::verify(make_bump(true));
        CHECK(ok_res.ok);
        CHECK(ok_res.report.overflow_proved);

        TelosVerifyOptions strict_all;
        strict_all.verify_all_functions_overflow = true;
        const TelosVerifyOutcome fail_res = TelosVerifier::verify(make_bump(false), strict_all);
        CHECK(!fail_res.ok);
        CHECK(find_diag(fail_res.diagnostics, "SignedOverflow") != nullptr);
    }

    // 5c. FieldSet inside While loop properly havocs outer struct variable
    {
        auto make_counter_loop = [](bool wrong_ensures) {
            TelosModule mod;
            mod.ir_version = 3;
            mod.module_name = "fieldset_havoc_mod";
            mod.structs.push_back(StructDecl{
                "Counter",
                {FieldDecl{"n", TelosType{TypeKind::I32}}},
            });

            FuncDecl fn;
            fn.id = "fn:count_to";
            fn.name = "count_to";
            fn.export_c = true;
            fn.params = {ParamDecl{"k", TelosType{TypeKind::I32}}};
            fn.ret_type = TelosType{TypeKind::I32};
            fn.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("k"), Expr::make_i32(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("k"), Expr::make_i32(1000))));
            fn.ensures_exprs.push_back(Expr::make_binary(
                BinaryOp::Eq,
                Expr::make_var("result"),
                wrong_ensures ? Expr::make_i32(0) : Expr::make_var("k")));

            fn.body.push_back(Stmt::Let{
                "c",
                TelosType::make_struct("Counter"),
                Expr::make_struct_init("Counter", {Expr::make_i32(0)}),
            });

            std::vector<Expr> invs;
            invs.push_back(Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::Lte, Expr::make_i32(0), Expr::make_field_get(Expr::make_var("c"), "n")),
                Expr::make_binary(
                    BinaryOp::Lte, Expr::make_field_get(Expr::make_var("c"), "n"), Expr::make_var("k"))));

            std::vector<Stmt> body;
            body.push_back(Stmt::make_field_set(
                "c",
                "n",
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("c"), "n"),
                    Expr::make_i32(1))));

            fn.body.push_back(Stmt::make_while(
                Expr::make_binary(
                    BinaryOp::Lt, Expr::make_field_get(Expr::make_var("c"), "n"), Expr::make_var("k")),
                std::move(invs),
                Expr::make_binary(
                    BinaryOp::Sub, Expr::make_var("k"), Expr::make_field_get(Expr::make_var("c"), "n")),
                std::move(body)));
            fn.body.push_back(Stmt::Return{Expr::make_field_get(Expr::make_var("c"), "n")});
            mod.functions.push_back(std::move(fn));
            return mod;
        };

        const TelosVerifyOutcome ok_res = TelosVerifier::verify(make_counter_loop(false));
        CHECK(ok_res.ok);
        CHECK(ok_res.report.loops_proved == 1);

        const TelosVerifyOutcome fail_res = TelosVerifier::verify(make_counter_loop(true));
        CHECK(!fail_res.ok);
        CHECK(find_diag(fail_res.diagnostics, "PostconditionNotMet") != nullptr);
    }
}

}  // namespace

int main() {
    test_slice_bounds_valid_and_off_by_one();
    test_struct_mutref_and_result_match_vcs();
    test_ifds_taint_analysis();
    test_ide_typestate_analysis();
    test_enum_match_deref_and_fieldset_while_havoc();

    std::cout << "test_telos_security: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
