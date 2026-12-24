#include "telos/ir.hpp"
#include "telos/vc_prover.hpp"
#include "telos/verifier.hpp"

#include "dendron/synth.hpp"

#include <nlohmann/json.hpp>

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
// Test 1: Bitwise, Shift (ShiftOutOfRange), Unsigned & Signed Remainder VCs
// ============================================================================

void test_bitwise_shift_and_rem_vcs() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 1a. Valid u32 mask/xor/shift with requires s < 32u -> PASSES
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "u32_shift_ok";

        FuncDecl fn;
        fn.id = "fn:mix_u32";
        fn.name = "mix_u32";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"x", TelosType{TypeKind::U32}},
            ParamDecl{"s", TelosType{TypeKind::U32}},
        };
        fn.ret_type = TelosType{TypeKind::U32};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("s"), Expr::make_u32(32u)));
        // Non-tautological ensures: result == (((x & 0xFFu) << s) ^ (~x >> s))
        Expr masked = Expr::make_binary(BinaryOp::BitAnd, Expr::make_var("x"), Expr::make_u32(0xFFu));
        Expr shifted_l = Expr::make_binary(BinaryOp::Shl, std::move(masked), Expr::make_var("s"));
        Expr inv = Expr::make_unary(UnaryOp::BitNot, Expr::make_var("x"));
        Expr shifted_r = Expr::make_binary(BinaryOp::Shr, std::move(inv), Expr::make_var("s"));
        Expr xored = Expr::make_binary(BinaryOp::BitXor, shifted_l.clone(), shifted_r.clone());
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), xored.clone()));
        fn.body.push_back(Stmt::Return{std::move(xored)});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.diagnostics.empty());
    }

    // 1b. Unguarded u32 x << s -> ShiftOutOfRange with concrete witness_json (s >= 32)
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "u32_shift_unguarded";

        FuncDecl fn;
        fn.id = "fn:bad_shift";
        fn.name = "bad_shift";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"x", TelosType{TypeKind::U32}},
            ParamDecl{"s", TelosType{TypeKind::U32}},
        };
        fn.ret_type = TelosType{TypeKind::U32};
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Shl, Expr::make_var("x"), Expr::make_var("s"))});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        const auto* d = find_diag(out.diagnostics, "ShiftOutOfRange");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            CHECK(!d->witness_json.empty());
            auto j = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!j.is_discarded());
            CHECK(j.contains("s"));
            if (j.contains("s") && j["s"].is_number_unsigned()) {
                CHECK(j["s"].get<uint32_t>() >= 32u);
            }
        }
    }

    // 1c. Constant out-of-range x << 32u -> ShiftOutOfRange
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "u32_shift_const_oob";

        FuncDecl fn;
        fn.id = "fn:shift32";
        fn.name = "shift32";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::U32}}};
        fn.ret_type = TelosType{TypeKind::U32};
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Shl, Expr::make_var("x"), Expr::make_u32(32u))});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(find_diag(out.diagnostics, "ShiftOutOfRange") != nullptr);
    }

    // 1d. Signed i32 shift missing s >= 0 -> ShiftOutOfRange with negative s witness
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "i32_shift_neg";

        FuncDecl fn;
        fn.id = "fn:ashr_bad";
        fn.name = "ashr_bad";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"x", TelosType{TypeKind::I32}},
            ParamDecl{"s", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("s"), Expr::make_i32(32)));
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Shr, Expr::make_var("x"), Expr::make_var("s"))});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        const auto* d = find_diag(out.diagnostics, "ShiftOutOfRange");
        CHECK(d != nullptr);
        if (d != nullptr) {
            auto j = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!j.is_discarded());
            CHECK(j.contains("s"));
            if (j.contains("s") && j["s"].is_number_integer()) {
                CHECK(j["s"].get<int32_t>() < 0);
            }
        }
    }

    // 1e. Unsigned u64 remainder: unguarded -> DivByZero; with requires b != 0u -> PASSES (wrapping + ok)
    {
        TelosModule bad_mod;
        bad_mod.ir_version = 4;
        bad_mod.module_name = "u64_rem_bad";
        {
            FuncDecl fn;
            fn.id = "fn:rem_u64";
            fn.name = "rem_u64";
            fn.export_c = true;
            fn.params = {
                ParamDecl{"a", TelosType{TypeKind::U64}},
                ParamDecl{"b", TelosType{TypeKind::U64}},
            };
            fn.ret_type = TelosType{TypeKind::U64};
            fn.body.push_back(Stmt::Return{
                Expr::make_binary(BinaryOp::Rem, Expr::make_var("a"), Expr::make_var("b"))});
            bad_mod.functions.push_back(std::move(fn));
        }
        const TelosVerifyOutcome bad_out = TelosVerifier::verify(bad_mod);
        CHECK(!bad_out.ok);
        CHECK(find_diag(bad_out.diagnostics, "DivByZero") != nullptr);

        TelosModule ok_mod = bad_mod;
        ok_mod.module_name = "u64_rem_ok";
        ok_mod.functions[0].requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Neq, Expr::make_var("b"), Expr::make_u64(0ULL)));
        const TelosVerifyOutcome ok_out = TelosVerifier::verify(ok_mod);
        CHECK(ok_out.ok);

        // Also check unsigned wrapping arithmetic (u64 a + b never triggers SignedOverflow!)
        TelosModule wrap_mod;
        wrap_mod.ir_version = 4;
        wrap_mod.module_name = "u64_wrap_ok";
        {
            FuncDecl fn;
            fn.id = "fn:wrap_u64";
            fn.name = "wrap_u64";
            fn.export_c = true;
            fn.params = {
                ParamDecl{"a", TelosType{TypeKind::U64}},
                ParamDecl{"b", TelosType{TypeKind::U64}},
            };
            fn.ret_type = TelosType{TypeKind::U64};
            fn.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("b"), Expr::make_u64(16ULL)));
            fn.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("result"), Expr::make_u64(16ULL)));
            fn.body.push_back(Stmt::Return{Expr::make_binary(
                BinaryOp::Rem,
                Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_u64(1ULL)),
                Expr::make_var("b"))});
            wrap_mod.functions.push_back(std::move(fn));
        }
        const TelosVerifyOutcome wrap_out = TelosVerifier::verify(wrap_mod);
        CHECK(wrap_out.ok);
    }

    // 1f. Signed i32 remainder: requires b != 0 still fails SignedOverflow (INT32_MIN % -1)
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "i32_rem_ovf";

        FuncDecl fn;
        fn.id = "fn:rem_i32";
        fn.name = "rem_i32";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Neq, Expr::make_var("b"), Expr::make_i32(0)));
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Rem, Expr::make_var("a"), Expr::make_var("b"))});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome bad_out = TelosVerifier::verify(mod);
        CHECK(!bad_out.ok);
        const auto* d = find_diag(bad_out.diagnostics, "SignedOverflow");
        CHECK(d != nullptr);
        if (d != nullptr) {
            auto j = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!j.is_discarded());
            CHECK(j["a"] == std::numeric_limits<int32_t>::min());
            CHECK(j["b"] == -1);
        }

        // Guard !(a == INT32_MIN && b == -1) -> PASSES
        mod.functions[0].requires_exprs.push_back(Expr::make_unary(
            UnaryOp::Not,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::Eq, Expr::make_var("a"), Expr::make_i32(std::numeric_limits<int32_t>::min())),
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("b"), Expr::make_i32(-1)))));
        const TelosVerifyOutcome ok_out = TelosVerifier::verify(mod);
        CHECK(ok_out.ok);
    }
}

// ============================================================================
// Test 2: IEEE-754 f32/f64 & Cast<T> VCs
// ============================================================================

void test_ieee754_fp_and_cast_vcs() {
    using namespace telos;

    // 2a. f64 contract proof: requires x == 2.0, ensures result == 4.0 for x * 2.0
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "f64_ok";

        FuncDecl fn;
        fn.id = "fn:double_x";
        fn.name = "double_x";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::F64}}};
        fn.ret_type = TelosType{TypeKind::F64};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("x"), Expr::make_f64(2.0)));
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_f64(4.0)));
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Mul, Expr::make_var("x"), Expr::make_f64(2.0))});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);

        // 2b. Buggy f64 postcondition (result == 5.0) -> PostconditionNotMet with numeric witness
        mod.functions[0].ensures_exprs[0] =
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_f64(5.0));
        const TelosVerifyOutcome bad_out = TelosVerifier::verify(mod);
        CHECK(!bad_out.ok);
        const auto* d = find_diag(bad_out.diagnostics, "PostconditionNotMet");
        CHECK(d != nullptr);
        if (d != nullptr) {
            auto j = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!j.is_discarded());
            CHECK(j.contains("x"));
            CHECK(j.contains("result"));
        }
    }

    // 2c. f32 negation & subtraction
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "f32_ok";

        FuncDecl fn;
        fn.id = "fn:neg_f32";
        fn.name = "neg_f32";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::F32}}};
        fn.ret_type = TelosType{TypeKind::F32};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("x"), Expr::make_f32(1.5f)));
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_f32(-1.5f)));
        fn.body.push_back(Stmt::Return{Expr::make_unary(UnaryOp::Neg, Expr::make_var("x"))});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
    }

    // 2d. Cast<u64>(x: u32) widening proof: result < 4294967296u64
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "cast_u32_to_u64";

        FuncDecl fn;
        fn.id = "fn:widen_u32";
        fn.name = "widen_u32";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::U32}}};
        fn.ret_type = TelosType{TypeKind::U64};
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Lt, Expr::make_var("result"), Expr::make_u64(4294967296ULL)));
        fn.body.push_back(Stmt::Return{
            Expr::make_cast(TelosType{TypeKind::U64}, Expr::make_var("x"))});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
    }

    // 2e. IEEE-754 NaN semantics: f64 (x == x) is NOT always true because NaN != NaN!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "f64_nan_eq";

        FuncDecl fn;
        fn.id = "fn:self_eq_f64";
        fn.name = "self_eq_f64";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::F64}}};
        fn.ret_type = TelosType{TypeKind::Bool};
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_bool(true)));
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("x"), Expr::make_var("x"))});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        const auto* d = find_diag(out.diagnostics, "PostconditionNotMet");
        CHECK(d != nullptr);
        if (d != nullptr) {
            auto j = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!j.is_discarded());
            CHECK(j.contains("x"));
            if (j.contains("x") && j["x"].is_string()) {
                CHECK(j["x"].get<std::string>() == "NaN");
            }
        }
    }
}

// ============================================================================
// Test 3: mut_slice<T>, buf<T>, box<T>, SliceSet & BufAlloc VCs
// ============================================================================

void test_mut_slice_buf_and_box_vcs() {
    using namespace telos;

    // 3a. Valid fill_slice loop with SliceSet -> PASSES (slice_bounds_proved >= 1)
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "fill_slice_ok";

        FuncDecl fn;
        fn.id = "fn:fill_slice";
        fn.name = "fill_slice";
        fn.export_c = true;
        fn.effects = EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})},
            ParamDecl{"val", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::Void};

        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(
                BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")))));

        std::vector<Stmt> body;
        body.push_back(Stmt::make_slice_set("s", Expr::make_var("i"), Expr::make_var("val")));
        body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i")),
            std::move(body)));
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.slice_bounds_proved >= 1);
        CHECK(out.report.loops_proved == 1);
    }

    // 3b. Off-by-one while (i <= slice_len(s)) with SliceSet -> SliceOutOfBounds + witness
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "fill_slice_oob";

        FuncDecl fn;
        fn.id = "fn:fill_slice_oob";
        fn.name = "fill_slice_oob";
        fn.export_c = true;
        fn.effects = EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})},
            ParamDecl{"val", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::Void};

        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(
                BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")))));

        std::vector<Stmt> body;
        body.push_back(Stmt::make_slice_set("s", Expr::make_var("i"), Expr::make_var("val")));
        body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i")),
            std::move(body)));
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        const auto* d = find_diag(out.diagnostics, "SliceOutOfBounds");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(!d->witness_json.empty());
        }
    }

    // 3c. SliceSet z3::store read-after-write proof: slice_set(s, 0, 42); ensures slice_index(s, 0) == 42
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "slice_raw_proof";

        FuncDecl fn;
        fn.id = "fn:write_first";
        fn.name = "write_first";
        fn.export_c = true;
        fn.effects = EffectBits::WriteMem;
        fn.params = {ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gt, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(0)));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0)),
            Expr::make_i32(42)));
        fn.body.push_back(Stmt::make_slice_set("s", Expr::make_i64(0), Expr::make_i32(42)));
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome ok_out = TelosVerifier::verify(mod);
        CHECK(ok_out.ok);

        // Mutating value to 99 must fail PostconditionNotMet!
        mod.functions[0].body[0] =
            Stmt::make_slice_set("s", Expr::make_i64(0), Expr::make_i32(99));
        const TelosVerifyOutcome bad_out = TelosVerifier::verify(mod);
        CHECK(!bad_out.ok);
        CHECK(find_diag(bad_out.diagnostics, "PostconditionNotMet") != nullptr);
    }

    // 3d. BufAlloc without requires n >= 0 -> NegativeAllocSize + witness;
    //     with requires n > 0 + Match Ok(b) writing & reading b[0] -> PASSES!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "buf_alloc_vc";

        FuncDecl fn;
        fn.id = "fn:alloc_first";
        fn.name = "alloc_first";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::I32};

        fn.body.push_back(Stmt::Let{
            "res",
            TelosType::make_result(TelosType::make_buf(TelosType{TypeKind::I32}),
                                   TelosType{TypeKind::I32}),
            Expr::make_buf_alloc(TelosType{TypeKind::I32}, Expr::make_var("n")),
        });

        std::vector<MatchArm> arms;
        {
            std::vector<Stmt> ok_body;
            ok_body.push_back(Stmt::make_slice_set("b", Expr::make_i64(0), Expr::make_i32(77)));
            ok_body.push_back(Stmt::Return{
                Expr::make_slice_index(Expr::make_var("b"), Expr::make_i64(0))});
            arms.emplace_back("Ok", std::string("b"), std::move(ok_body));
        }
        {
            std::vector<Stmt> err_body;
            err_body.push_back(Stmt::Return{Expr::make_i32(-1)});
            arms.emplace_back("Err", std::string("e"), std::move(err_body));
        }
        fn.body.push_back(Stmt::make_match(Expr::make_var("res"), std::move(arms)));
        mod.functions.push_back(std::move(fn));

        // Without requires n >= 0 -> NegativeAllocSize
        const TelosVerifyOutcome bad_out = TelosVerifier::verify(mod);
        CHECK(!bad_out.ok);
        const auto* d = find_diag(bad_out.diagnostics, "NegativeAllocSize");
        CHECK(d != nullptr);
        if (d != nullptr) {
            auto j = nlohmann::json::parse(d->witness_json, nullptr, false);
            CHECK(!j.is_discarded());
            CHECK(j.contains("n"));
            if (j.contains("n") && j["n"].is_number_integer()) {
                CHECK(j["n"].get<int64_t>() < 0);
            }
        }

        // With requires n > 0 and ensures result == 77 || result == -1 -> PASSES!
        mod.functions[0].requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("n"), Expr::make_i64(0)));
        mod.functions[0].ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Or,
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i32(77)),
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i32(-1))));
        const TelosVerifyOutcome ok_out = TelosVerifier::verify(mod);
        CHECK(ok_out.ok);
        CHECK(ok_out.report.slice_bounds_proved >= 2);
    }

    // 3e. BoxNew + Match + Deref contract proof -> PASSES
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "box_vc";

        FuncDecl fn;
        fn.id = "fn:box_roundtrip";
        fn.name = "box_roundtrip";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Or,
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i32(42)),
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i32(-1))));
        fn.body.push_back(Stmt::Let{
            "res",
            TelosType::make_result(TelosType::make_box(TelosType{TypeKind::I32}),
                                   TelosType{TypeKind::I32}),
            Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(42)),
        });
        std::vector<MatchArm> arms;
        arms.emplace_back("Ok", std::string("p"),
                          std::vector<Stmt>{Stmt::Return{Expr::make_deref(Expr::make_var("p"))}});
        arms.emplace_back("Err", std::string("e"),
                          std::vector<Stmt>{Stmt::Return{Expr::make_i32(-1)}});
        fn.body.push_back(Stmt::make_match(Expr::make_var("res"), std::move(arms)));
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
    }

    // 3f. BufAsMutSlice call havocs slice_data while preserving slice_len!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "buf_as_mut_slice_havoc";

        FuncDecl mutator;
        mutator.id = "fn:clobber";
        mutator.name = "clobber";
        mutator.effects = EffectBits::WriteMem;
        mutator.params = {ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})}};
        mutator.ret_type = TelosType{TypeKind::Void};
        mutator.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gt, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(0)));
        mutator.body.push_back(Stmt::make_slice_set("s", Expr::make_i64(0), Expr::make_i32(99)));
        mod.functions.push_back(std::move(mutator));

        FuncDecl caller;
        caller.id = "fn:caller_havoc";
        caller.name = "caller_havoc";
        caller.export_c = true;
        caller.effects = EffectBits::Alloc | EffectBits::WriteMem;
        caller.params = {ParamDecl{"n", TelosType{TypeKind::I64}}};
        caller.ret_type = TelosType{TypeKind::I32};
        caller.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("n"), Expr::make_i64(0)));
        caller.body.push_back(Stmt::Let{
            "res",
            TelosType::make_result(TelosType::make_buf(TelosType{TypeKind::I32}),
                                   TelosType{TypeKind::I32}),
            Expr::make_buf_alloc(TelosType{TypeKind::I32}, Expr::make_var("n")),
        });
        std::vector<MatchArm> arms;
        {
            std::vector<Stmt> ok_body;
            ok_body.push_back(Stmt::make_slice_set("b", Expr::make_i64(0), Expr::make_i32(42)));
            ok_body.push_back(Stmt::ExprStmt{
                Expr::make_call("fn:clobber", {Expr::make_buf_as_mut_slice("b")})});
            // Indexing b[0] after clobber must still pass bounds (len preserved!)
            ok_body.push_back(Stmt::Return{
                Expr::make_slice_index(Expr::make_var("b"), Expr::make_i64(0))});
            arms.emplace_back("Ok", std::string("b"), std::move(ok_body));
        }
        arms.emplace_back("Err", std::string("e"),
                          std::vector<Stmt>{Stmt::Return{Expr::make_i32(-1)}});
        caller.body.push_back(Stmt::make_match(Expr::make_var("res"), std::move(arms)));
        mod.functions.push_back(std::move(caller));

        // Without asserting result == 42: bounds proof succeeds!
        const TelosVerifyOutcome ok_out = TelosVerifier::verify(mod);
        CHECK(ok_out.ok);

        // Claiming result == 42 || result == -1 MUST fail because clobber havoced slice_data!
        mod.functions[1].ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Or,
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i32(42)),
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i32(-1))));
        const TelosVerifyOutcome fail_out = TelosVerifier::verify(mod);
        CHECK(!fail_out.ok);
        CHECK(find_diag(fail_out.diagnostics, "PostconditionNotMet") != nullptr);
    }
}

// ============================================================================
// Test 4: insight::ConcurrencyAnalyzer DeadlockCycle, DoubleLock & Valid Locks
// ============================================================================

void test_concurrency_analyzer_deadlock_and_double_lock() {
    using namespace telos;

    auto make_two_mutex_module = [](std::string name) {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = std::move(name);
        mod.globals.push_back(GlobalDecl{
            "g:m_a", "m_a", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});
        mod.globals.push_back(GlobalDecl{
            "g:m_b", "m_b", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});
        return mod;
    };

    // 4a. Direct AB/BA DeadlockCycle across 2 functions -> ConcurrencyViolation (DeadlockCycle)
    {
        TelosModule mod = make_two_mutex_module("deadlock_ab_ba");

        FuncDecl fab;
        fab.id = "fn:worker_ab";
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
        fba.id = "fn:worker_ba";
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

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.concurrency_violations >= 1);
        CHECK(has_diag_containing(out.diagnostics, "ConcurrencyViolation", "DeadlockCycle"));

        // strict_concurrency = false -> succeeds while still reporting concurrency_violations >= 1
        TelosVerifyOptions relaxed;
        relaxed.strict_concurrency = false;
        const TelosVerifyOutcome relaxed_out = TelosVerifier::verify(mod, relaxed);
        CHECK(relaxed_out.ok);
        CHECK(relaxed_out.report.concurrency_violations >= 1);
    }

    // 4b. Interprocedural AB/BA DeadlockCycle (f1 locks m_a -> calls helper_b; f2 locks m_b -> calls helper_a)
    {
        TelosModule mod = make_two_mutex_module("deadlock_interproc");

        FuncDecl helper_a;
        helper_a.id = "fn:helper_a";
        helper_a.name = "helper_a";
        helper_a.effects = EffectBits::Lock;
        helper_a.ret_type = TelosType{TypeKind::Void};
        helper_a.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m_a"), "ga", {Stmt::make_deref_assign("ga", Expr::make_i64(10))}));
        mod.functions.push_back(std::move(helper_a));

        FuncDecl helper_b;
        helper_b.id = "fn:helper_b";
        helper_b.name = "helper_b";
        helper_b.effects = EffectBits::Lock;
        helper_b.ret_type = TelosType{TypeKind::Void};
        helper_b.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m_b"), "gb", {Stmt::make_deref_assign("gb", Expr::make_i64(20))}));
        mod.functions.push_back(std::move(helper_b));

        FuncDecl f1;
        f1.id = "fn:f1";
        f1.name = "f1";
        f1.export_c = true;
        f1.effects = EffectBits::Lock;
        f1.ret_type = TelosType{TypeKind::Void};
        f1.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m_a"), "ga", {Stmt::ExprStmt{Expr::make_call("fn:helper_b")}}));
        mod.functions.push_back(std::move(f1));

        FuncDecl f2;
        f2.id = "fn:f2";
        f2.name = "f2";
        f2.export_c = true;
        f2.effects = EffectBits::Lock;
        f2.ret_type = TelosType{TypeKind::Void};
        f2.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m_b"), "gb", {Stmt::ExprStmt{Expr::make_call("fn:helper_a")}}));
        mod.functions.push_back(std::move(f2));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.concurrency_violations >= 1);
        CHECK(has_diag_containing(out.diagnostics, "ConcurrencyViolation", "DeadlockCycle"));
    }

    // 4c. Interprocedural DoubleLock on global m_a
    {
        TelosModule mod = make_two_mutex_module("double_lock_global");

        FuncDecl inner;
        inner.id = "fn:inner";
        inner.name = "inner";
        inner.effects = EffectBits::Lock;
        inner.ret_type = TelosType{TypeKind::Void};
        inner.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m_a"), "g2", {Stmt::make_deref_assign("g2", Expr::make_i64(7))}));
        mod.functions.push_back(std::move(inner));

        FuncDecl outer;
        outer.id = "fn:outer";
        outer.name = "outer";
        outer.export_c = true;
        outer.effects = EffectBits::Lock;
        outer.ret_type = TelosType{TypeKind::Void};
        outer.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m_a"), "g1", {Stmt::ExprStmt{Expr::make_call("fn:inner")}}));
        mod.functions.push_back(std::move(outer));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.concurrency_violations >= 1);
        CHECK(has_diag_containing(out.diagnostics, "ConcurrencyViolation", "DoubleLock"));
    }

    // 4d. Interprocedural DoubleLock through ref<mutex<i64>> parameter aliasing global m_a:
    //     entry() calls mid(borrow(m_a)); mid(m) locks m then calls inner_global() which locks m_a!
    //     Passes TelosBorrowChecker (m is abstract ref<mutex<i64>>), caught by ConcurrencyAnalyzer!
    {
        TelosModule mod = make_two_mutex_module("double_lock_ref_param");

        FuncDecl inner_global;
        inner_global.id = "fn:inner_global";
        inner_global.name = "inner_global";
        inner_global.effects = EffectBits::Lock;
        inner_global.ret_type = TelosType{TypeKind::Void};
        inner_global.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m_a"), "g2", {Stmt::make_deref_assign("g2", Expr::make_i64(9))}));
        mod.functions.push_back(std::move(inner_global));

        FuncDecl mid;
        mid.id = "fn:mid_ref";
        mid.name = "mid_ref";
        mid.effects = EffectBits::Lock;
        mid.params = {ParamDecl{
            "m", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))}};
        mid.ret_type = TelosType{TypeKind::Void};
        mid.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m"), "g1", {Stmt::ExprStmt{Expr::make_call("fn:inner_global")}}));
        mod.functions.push_back(std::move(mid));

        FuncDecl entry;
        entry.id = "fn:entry_ref";
        entry.name = "entry_ref";
        entry.export_c = true;
        entry.effects = EffectBits::Lock;
        entry.ret_type = TelosType{TypeKind::Void};
        entry.body.push_back(
            Stmt::ExprStmt{Expr::make_call("fn:mid_ref", {Expr::make_borrow("m_a")})});
        mod.functions.push_back(std::move(entry));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.concurrency_violations >= 1);
        CHECK(has_diag_containing(out.diagnostics, "ConcurrencyViolation", "DoubleLock"));
    }

    // 4e. Valid ordered lock hierarchy (m_a -> m_b in both functions) + early return inside with_lock
    //     + spawn/join + atomic_fetch_add -> PASSES (concurrency_violations == 0)!
    {
        TelosModule mod = make_two_mutex_module("valid_lock_hierarchy");
        mod.globals.push_back(GlobalDecl{
            "g:cnt", "g_cnt", TelosType::make_atomic(TelosType{TypeKind::I64}), Expr::make_i64(0)});

        FuncDecl worker1;
        worker1.id = "fn:worker1";
        worker1.name = "worker1";
        worker1.effects = EffectBits::Lock;
        worker1.params = {ParamDecl{"flag", TelosType{TypeKind::Bool}}};
        worker1.ret_type = TelosType{TypeKind::I64};
        {
            Stmt::If early_ret;
            early_ret.cond = Expr::make_var("flag");
            early_ret.then_body.push_back(Stmt::Return{Expr::make_i64(42)});

            worker1.body.push_back(Stmt::make_with_lock(
                Expr::make_var("m_a"), "ga",
                {std::move(early_ret),
                 Stmt::make_with_lock(
                     Expr::make_var("m_b"), "gb",
                     {Stmt::make_deref_assign("ga", Expr::make_i64(1)),
                      Stmt::make_deref_assign("gb", Expr::make_i64(2))})}));
            worker1.body.push_back(Stmt::Return{Expr::make_atomic_fetch_add(
                Expr::make_var("g_cnt"), Expr::make_i64(1), MemoryOrder::AcqRel)});
        }
        mod.functions.push_back(std::move(worker1));

        FuncDecl worker2;
        worker2.id = "fn:worker2";
        worker2.name = "worker2";
        worker2.effects = EffectBits::Lock;
        worker2.ret_type = TelosType{TypeKind::I64};
        worker2.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m_a"), "ga",
            {Stmt::make_with_lock(
                Expr::make_var("m_b"), "gb",
                {Stmt::make_deref_assign("ga", Expr::make_i64(3)),
                 Stmt::make_deref_assign("gb", Expr::make_i64(4))})}));
        worker2.body.push_back(Stmt::Return{Expr::make_i64(7)});
        mod.functions.push_back(std::move(worker2));

        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.effects = EffectBits::Lock | EffectBits::Thread;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.body.push_back(Stmt::Let{
            "t1",
            TelosType::make_thread_handle(TelosType{TypeKind::I64}),
            Expr::make_spawn("fn:worker1", {Expr::make_bool(true)}),
        });
        main_fn.body.push_back(Stmt::Let{
            "t2",
            TelosType::make_thread_handle(TelosType{TypeKind::I64}),
            Expr::make_spawn("fn:worker2"),
        });
        main_fn.body.push_back(Stmt::Let{"r1", TelosType{TypeKind::I64}, Expr::make_join("t1")});
        main_fn.body.push_back(Stmt::Let{"r2", TelosType{TypeKind::I64}, Expr::make_join("t2")});
        main_fn.body.push_back(Stmt::Return{Expr::make_cast(
            TelosType{TypeKind::I32},
            Expr::make_binary(BinaryOp::Add, Expr::make_var("r1"), Expr::make_var("r2")))});
        mod.functions.push_back(std::move(main_fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.concurrency_violations == 0);
        CHECK(out.diagnostics.empty());
    }

    // 4f. Local mutex AB/BA DeadlockCycle passed via ref<mutex<i64>> across Spawn -> DeadlockCycle!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "local_spawn_deadlock";

        FuncDecl wab;
        wab.id = "fn:wab";
        wab.name = "wab";
        wab.effects = EffectBits::Lock;
        wab.params = {
            ParamDecl{"a", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))},
            ParamDecl{"b", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))},
        };
        wab.ret_type = TelosType{TypeKind::Void};
        wab.body.push_back(Stmt::make_with_lock(
            Expr::make_var("a"), "ga",
            {Stmt::make_with_lock(
                Expr::make_var("b"), "gb",
                {Stmt::make_deref_assign("ga", Expr::make_i64(1))})}));
        mod.functions.push_back(std::move(wab));

        FuncDecl wba;
        wba.id = "fn:wba";
        wba.name = "wba";
        wba.effects = EffectBits::Lock;
        wba.params = {
            ParamDecl{"x", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))},
            ParamDecl{"y", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))},
        };
        wba.ret_type = TelosType{TypeKind::Void};
        wba.body.push_back(Stmt::make_with_lock(
            Expr::make_var("x"), "gx",
            {Stmt::make_with_lock(
                Expr::make_var("y"), "gy",
                {Stmt::make_deref_assign("gx", Expr::make_i64(2))})}));
        mod.functions.push_back(std::move(wba));

        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.effects = EffectBits::Lock | EffectBits::Thread;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.body.push_back(Stmt::Let{
            "m1", TelosType::make_mutex(TelosType{TypeKind::I64}),
            Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0))});
        main_fn.body.push_back(Stmt::Let{
            "m2", TelosType::make_mutex(TelosType{TypeKind::I64}),
            Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0))});
        main_fn.body.push_back(Stmt::Let{
            "t1", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:wab", {Expr::make_borrow("m1"), Expr::make_borrow("m2")})});
        main_fn.body.push_back(Stmt::Let{
            "t2", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:wba", {Expr::make_borrow("m2"), Expr::make_borrow("m1")})});
        main_fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t1")});
        main_fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t2")});
        main_fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mod.functions.push_back(std::move(main_fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.concurrency_violations >= 1);
        CHECK(has_diag_containing(out.diagnostics, "ConcurrencyViolation", "DeadlockCycle"));
    }

    // 4g. WithLock VC soundness: havocs inner value on lock entry, tracks mutations inside critical section
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "with_lock_havoc_vc";
        mod.globals.push_back(GlobalDecl{
            "g:m", "g_m", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});

        // Reading global mutex without writing cannot prove result == 0 (havoced on lock entry!)
        FuncDecl fn_read;
        fn_read.id = "fn:read_mtx";
        fn_read.name = "read_mtx";
        fn_read.export_c = true;
        fn_read.effects = EffectBits::Lock;
        fn_read.ret_type = TelosType{TypeKind::I64};
        fn_read.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i64(0)));
        fn_read.body.push_back(Stmt::make_with_lock(
            Expr::make_var("g_m"), "g", {Stmt::Return{Expr::make_deref(Expr::make_var("g"))}}));
        mod.functions.push_back(std::move(fn_read));

        const TelosVerifyOutcome bad_out = TelosVerifier::verify(mod);
        CHECK(!bad_out.ok);
        CHECK(find_diag(bad_out.diagnostics, "PostconditionNotMet") != nullptr);

        // Writing 99 inside critical section and returning *g proves ensures result == 99!
        mod.functions[0].ensures_exprs[0] =
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i64(99));
        mod.functions[0].body[0] = Stmt::make_with_lock(
            Expr::make_var("g_m"), "g",
            {Stmt::make_deref_assign("g", Expr::make_i64(99)),
             Stmt::Return{Expr::make_deref(Expr::make_var("g"))}});
        const TelosVerifyOutcome ok_out = TelosVerifier::verify(mod);
        CHECK(ok_out.ok);
    }
}

// ============================================================================
// Test 5: Stage-2 Review Soundness & Context-Sensitivity Regressions
// ============================================================================

void test_review_soundness_and_context_sensitivity() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 5a. Passing MutSlice & MutRef via Expr::Var to a callee with ensures:
    //     Must havoc & rebind so stale postcondition fails AND no ex-falso collapse occurs!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "mut_slice_var_call_havoc";

        FuncDecl set_zero;
        set_zero.id = "fn:set_zero";
        set_zero.name = "set_zero";
        set_zero.effects = EffectBits::WriteMem;
        set_zero.params = {ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})}};
        set_zero.ret_type = TelosType{TypeKind::Void};
        set_zero.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gt, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(0)));
        set_zero.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0)),
            Expr::make_i32(0)));
        set_zero.body.push_back(Stmt::make_slice_set("s", Expr::make_i64(0), Expr::make_i32(0)));
        mod.functions.push_back(std::move(set_zero));

        FuncDecl caller;
        caller.id = "fn:caller_slice";
        caller.name = "caller_slice";
        caller.export_c = true;
        caller.effects = EffectBits::WriteMem;
        caller.params = {ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})}};
        caller.ret_type = TelosType{TypeKind::Void};
        caller.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gt, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(0)));
        caller.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0)),
            Expr::make_i32(0)));
        caller.body.push_back(Stmt::make_slice_set("s", Expr::make_i64(0), Expr::make_i32(42)));
        caller.body.push_back(
            Stmt::ExprStmt{Expr::make_call("fn:set_zero", {Expr::make_var("s")})});
        mod.functions.push_back(std::move(caller));

        // True postcondition s[0] == 0 PASSES
        CHECK(TelosVerifier::verify(mod).ok);

        // Stale postcondition s[0] == 42 FAILS
        mod.functions[1].ensures_exprs[0] = Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0)),
            Expr::make_i32(42));
        const TelosVerifyOutcome stale_out = TelosVerifier::verify(mod);
        CHECK(!stale_out.ok);
        CHECK(find_diag(stale_out.diagnostics, "PostconditionNotMet") != nullptr);

        // Bogus postcondition s[0] == 999 FAILS (no ex-falso collapse!)
        mod.functions[1].ensures_exprs[0] = Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0)),
            Expr::make_i32(999));
        const TelosVerifyOutcome exfalso_out = TelosVerifier::verify(mod);
        CHECK(!exfalso_out.ok);
        CHECK(find_diag(exfalso_out.diagnostics, "PostconditionNotMet") != nullptr);
    }

    // 5a-ii. Passing MutRef via Expr::Var to a callee with ensures:
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "mut_ref_var_call_havoc";

        FuncDecl reset_zero;
        reset_zero.id = "fn:reset_zero";
        reset_zero.name = "reset_zero";
        reset_zero.effects = EffectBits::WriteMem;
        reset_zero.params = {ParamDecl{"r", TelosType::make_mut_ref(TelosType{TypeKind::I32})}};
        reset_zero.ret_type = TelosType{TypeKind::Void};
        reset_zero.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq, Expr::make_deref(Expr::make_var("r")), Expr::make_i32(0)));
        reset_zero.body.push_back(Stmt::make_deref_assign("r", Expr::make_i32(0)));
        mod.functions.push_back(std::move(reset_zero));

        FuncDecl caller;
        caller.id = "fn:caller_ref";
        caller.name = "caller_ref";
        caller.export_c = true;
        caller.effects = EffectBits::WriteMem;
        caller.params = {ParamDecl{"r", TelosType::make_mut_ref(TelosType{TypeKind::I32})}};
        caller.ret_type = TelosType{TypeKind::Void};
        caller.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq, Expr::make_deref(Expr::make_var("r")), Expr::make_i32(0)));
        caller.body.push_back(Stmt::make_deref_assign("r", Expr::make_i32(42)));
        caller.body.push_back(
            Stmt::ExprStmt{Expr::make_call("fn:reset_zero", {Expr::make_var("r")})});
        mod.functions.push_back(std::move(caller));

        CHECK(TelosVerifier::verify(mod).ok);

        mod.functions[1].ensures_exprs[0] = Expr::make_binary(
            BinaryOp::Eq, Expr::make_deref(Expr::make_var("r")), Expr::make_i32(999));
        const TelosVerifyOutcome exfalso_out = TelosVerifier::verify(mod);
        CHECK(!exfalso_out.ok);
        CHECK(find_diag(exfalso_out.diagnostics, "PostconditionNotMet") != nullptr);
    }

    // 5b. Float-to-Int Cast Safety VC (FloatCastOutOfRange)
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "float_cast_safety";

        FuncDecl fn;
        fn.id = "fn:f64_to_i32";
        fn.name = "f64_to_i32";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::F64}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{
            Expr::make_cast(TelosType{TypeKind::I32}, Expr::make_var("x"))});
        mod.functions.push_back(std::move(fn));

        // Unguarded cast<i32>(x: f64) -> FloatCastOutOfRange with witness
        const TelosVerifyOutcome bad_out = TelosVerifier::verify(mod);
        CHECK(!bad_out.ok);
        const auto* d = find_diag(bad_out.diagnostics, "FloatCastOutOfRange");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            CHECK(!d->witness_json.empty());
        }

        // Guarded requires x >= -100.0 && x <= 100.0 -> PASSES!
        mod.functions[0].requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_f64(-100.0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("x"), Expr::make_f64(100.0))));
        CHECK(TelosVerifier::verify(mod).ok);

        // Unsigned f32 -> u32: unguarded fails FloatCastOutOfRange, guarded passes
        TelosModule umod;
        umod.ir_version = 4;
        umod.module_name = "f32_to_u32_safety";
        FuncDecl ufn;
        ufn.id = "fn:f32_to_u32";
        ufn.name = "f32_to_u32";
        ufn.export_c = true;
        ufn.params = {ParamDecl{"x", TelosType{TypeKind::F32}}};
        ufn.ret_type = TelosType{TypeKind::U32};
        ufn.body.push_back(Stmt::Return{
            Expr::make_cast(TelosType{TypeKind::U32}, Expr::make_var("x"))});
        umod.functions.push_back(std::move(ufn));

        const TelosVerifyOutcome ubad = TelosVerifier::verify(umod);
        CHECK(!ubad.ok);
        CHECK(find_diag(ubad.diagnostics, "FloatCastOutOfRange") != nullptr);

        umod.functions[0].requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_f32(0.0f)),
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_f32(1000.0f))));
        CHECK(TelosVerifier::verify(umod).ok);
    }

    // 5c. No false-positive DeadBranch on f64 NaN check `if (x != x)` and u64 `if (u == UINT64_MAX)`
    //     or wrapping `if (u + 1u == 0u)`!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "no_false_dead_branch_fp_u64";

        FuncDecl fn;
        fn.id = "fn:check_nan_and_u64";
        fn.name = "check_nan_and_u64";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"x", TelosType{TypeKind::F64}},
            ParamDecl{"u", TelosType{TypeKind::U64}},
        };
        fn.ret_type = TelosType{TypeKind::I32};

        Stmt::If if_nan;
        if_nan.cond = Expr::make_binary(BinaryOp::Neq, Expr::make_var("x"), Expr::make_var("x"));
        if_nan.then_body.push_back(Stmt::Return{Expr::make_i32(1)});
        fn.body.push_back(std::move(if_nan));

        Stmt::If if_max;
        if_max.cond = Expr::make_binary(
            BinaryOp::Eq, Expr::make_var("u"), Expr::make_u64(std::numeric_limits<uint64_t>::max()));
        if_max.then_body.push_back(Stmt::Return{Expr::make_i32(2)});
        fn.body.push_back(std::move(if_max));

        Stmt::If if_wrap;
        if_wrap.cond = Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_binary(BinaryOp::Add, Expr::make_var("u"), Expr::make_u64(1ULL)),
            Expr::make_u64(0ULL));
        if_wrap.then_body.push_back(Stmt::Return{Expr::make_i32(3)});
        fn.body.push_back(std::move(if_wrap));

        fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.dead_branches == 0);
    }

    // 5d. Context-sensitive polymorphic ref<mutex<i64>> helper:
    //     (a) Valid reuse: h(borrow(m_a)) then with_lock(m_a) { h(borrow(m_b)) } -> PASSES!
    //     (b) Real DoubleLock on second callsite: f1 calls h(borrow(m_b)), f2 holds m_a & calls h(borrow(m_a)) -> FAILS!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "poly_mutex_valid";
        mod.globals.push_back(GlobalDecl{
            "g:m_a", "m_a", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});
        mod.globals.push_back(GlobalDecl{
            "g:m_b", "m_b", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});

        FuncDecl helper;
        helper.id = "fn:h";
        helper.name = "h";
        helper.effects = EffectBits::Lock;
        helper.params = {ParamDecl{
            "m", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))}};
        helper.ret_type = TelosType{TypeKind::Void};
        helper.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m"), "g", {Stmt::make_deref_assign("g", Expr::make_i64(1))}));
        mod.functions.push_back(std::move(helper));

        FuncDecl f_ok;
        f_ok.id = "fn:f_ok";
        f_ok.name = "f_ok";
        f_ok.export_c = true;
        f_ok.effects = EffectBits::Lock;
        f_ok.ret_type = TelosType{TypeKind::Void};
        f_ok.body.push_back(Stmt::ExprStmt{Expr::make_call("fn:h", {Expr::make_borrow("m_a")})});
        f_ok.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m_a"), "ga",
            {Stmt::ExprStmt{Expr::make_call("fn:h", {Expr::make_borrow("m_b")})}}));
        mod.functions.push_back(std::move(f_ok));

        const TelosVerifyOutcome ok_out = TelosVerifier::verify(mod);
        CHECK(ok_out.ok);
        CHECK(ok_out.report.concurrency_violations == 0);

        // (b) Now add f2 holding m_a and calling h(borrow(m_a)) while f1 calls h(borrow(m_b))!
        TelosModule bad_mod;
        bad_mod.ir_version = 4;
        bad_mod.module_name = "poly_mutex_double_lock";
        bad_mod.globals = mod.globals;
        bad_mod.functions.push_back(mod.functions[0]);  // helper h(m)

        FuncDecl f1;
        f1.id = "fn:f1";
        f1.name = "f1";
        f1.export_c = true;
        f1.effects = EffectBits::Lock;
        f1.ret_type = TelosType{TypeKind::Void};
        f1.body.push_back(Stmt::ExprStmt{Expr::make_call("fn:h", {Expr::make_borrow("m_b")})});
        bad_mod.functions.push_back(std::move(f1));

        // Alias m_a via mid_dl(m) (BorrowChecker forbids borrow(m_a) directly inside
        // with_lock(m_a)) so BorrowChecker allows it and ConcurrencyAnalyzer catches DoubleLock!
        FuncDecl mid;
        mid.id = "fn:mid_dl";
        mid.name = "mid_dl";
        mid.effects = EffectBits::Lock;
        mid.params = {ParamDecl{
            "m", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))}};
        mid.ret_type = TelosType{TypeKind::Void};
        mid.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m"), "gm",
            {Stmt::ExprStmt{Expr::make_call("fn:h", {Expr::make_var("m")})}}));
        bad_mod.functions.push_back(std::move(mid));

        FuncDecl f2_real;
        f2_real.id = "fn:f2";
        f2_real.name = "f2";
        f2_real.export_c = true;
        f2_real.effects = EffectBits::Lock;
        f2_real.ret_type = TelosType{TypeKind::Void};
        f2_real.body.push_back(
            Stmt::ExprStmt{Expr::make_call("fn:mid_dl", {Expr::make_borrow("m_a")})});
        bad_mod.functions.push_back(std::move(f2_real));

        const TelosVerifyOutcome bad_out = TelosVerifier::verify(bad_mod);
        CHECK(!bad_out.ok);
        CHECK(bad_out.report.concurrency_violations >= 1);
        CHECK(has_diag_containing(bad_out.diagnostics, "ConcurrencyViolation", "DoubleLock"));
    }

    // 5e. Root export_c fn foo(m: ref<mutex<i64>>) holding m and calling helper(m) -> DoubleLock!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "root_ref_mutex_double_lock";

        FuncDecl helper;
        helper.id = "fn:helper";
        helper.name = "helper";
        helper.effects = EffectBits::Lock;
        helper.params = {ParamDecl{
            "m", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))}};
        helper.ret_type = TelosType{TypeKind::Void};
        helper.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m"), "g", {Stmt::make_deref_assign("g", Expr::make_i64(5))}));
        mod.functions.push_back(std::move(helper));

        FuncDecl foo;
        foo.id = "fn:foo";
        foo.name = "foo";
        foo.export_c = true;
        foo.effects = EffectBits::Lock;
        foo.params = {ParamDecl{
            "m", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))}};
        foo.ret_type = TelosType{TypeKind::Void};
        foo.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m"), "g1",
            {Stmt::ExprStmt{Expr::make_call("fn:helper", {Expr::make_var("m")})}}));
        mod.functions.push_back(std::move(foo));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.concurrency_violations >= 1);
        CHECK(has_diag_containing(out.diagnostics, "ConcurrencyViolation", "DoubleLock"));
    }

    // 5f. Field-sensitive struct-embedded mutexes: struct Pair { m1: mutex<i64>; m2: mutex<i64>; }
    //     AB/BA DeadlockCycle across spawned workers sharing borrow(pair) -> ConcurrencyViolation!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "struct_embedded_mutex_deadlock";
        mod.structs.push_back(StructDecl{
            "Pair",
            {FieldDecl{"m1", TelosType::make_mutex(TelosType{TypeKind::I64})},
             FieldDecl{"m2", TelosType::make_mutex(TelosType{TypeKind::I64})}},
        });

        const TelosType ref_pair = TelosType::make_ref(TelosType::make_struct("Pair"));

        FuncDecl lock_m1;
        lock_m1.id = "fn:lock_m1";
        lock_m1.name = "lock_m1";
        lock_m1.effects = EffectBits::Lock;
        lock_m1.params = {ParamDecl{"p", ref_pair}};
        lock_m1.ret_type = TelosType{TypeKind::Void};
        lock_m1.body.push_back(Stmt::make_with_lock(
            Expr::make_field_get(Expr::make_var("p"), "m1"), "g",
            {Stmt::make_deref_assign("g", Expr::make_i64(1))}));
        mod.functions.push_back(std::move(lock_m1));

        FuncDecl lock_m2;
        lock_m2.id = "fn:lock_m2";
        lock_m2.name = "lock_m2";
        lock_m2.effects = EffectBits::Lock;
        lock_m2.params = {ParamDecl{"p", ref_pair}};
        lock_m2.ret_type = TelosType{TypeKind::Void};
        lock_m2.body.push_back(Stmt::make_with_lock(
            Expr::make_field_get(Expr::make_var("p"), "m2"), "g",
            {Stmt::make_deref_assign("g", Expr::make_i64(2))}));
        mod.functions.push_back(std::move(lock_m2));

        FuncDecl wab;
        wab.id = "fn:pair_ab";
        wab.name = "pair_ab";
        wab.effects = EffectBits::Lock;
        wab.params = {ParamDecl{"p", ref_pair}};
        wab.ret_type = TelosType{TypeKind::Void};
        wab.body.push_back(Stmt::make_with_lock(
            Expr::make_field_get(Expr::make_var("p"), "m1"), "g1",
            {Stmt::ExprStmt{Expr::make_call("fn:lock_m2", {Expr::make_var("p")})}}));
        mod.functions.push_back(std::move(wab));

        FuncDecl wba;
        wba.id = "fn:pair_ba";
        wba.name = "pair_ba";
        wba.effects = EffectBits::Lock;
        wba.params = {ParamDecl{"p", ref_pair}};
        wba.ret_type = TelosType{TypeKind::Void};
        wba.body.push_back(Stmt::make_with_lock(
            Expr::make_field_get(Expr::make_var("p"), "m2"), "g2",
            {Stmt::ExprStmt{Expr::make_call("fn:lock_m1", {Expr::make_var("p")})}}));
        mod.functions.push_back(std::move(wba));

        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.effects = EffectBits::Lock | EffectBits::Thread;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.body.push_back(Stmt::Let{
            "s", TelosType::make_struct("Pair"),
            Expr::make_struct_init(
                "Pair",
                {Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0)),
                 Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0))}),
        });
        main_fn.body.push_back(Stmt::Let{
            "t1", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:pair_ab", {Expr::make_borrow("s")})});
        main_fn.body.push_back(Stmt::Let{
            "t2", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:pair_ba", {Expr::make_borrow("s")})});
        main_fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t1")});
        main_fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t2")});
        main_fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mod.functions.push_back(std::move(main_fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.concurrency_violations >= 1);
        CHECK(has_diag_containing(out.diagnostics, "ConcurrencyViolation", "DeadlockCycle"));
    }

    // 5g. keep_pos(r: mut_ref<i32>) requires *r > 0 && *r < 100 ensures *r > 0 -> NO false TautologicalPostcondition!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "mut_ref_non_tautological_ensures";

        FuncDecl fn;
        fn.id = "fn:keep_pos";
        fn.name = "keep_pos";
        fn.export_c = true;
        fn.effects = EffectBits::WriteMem;
        fn.params = {ParamDecl{"r", TelosType::make_mut_ref(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gt, Expr::make_deref(Expr::make_var("r")), Expr::make_i32(0)),
            Expr::make_binary(BinaryOp::Lt, Expr::make_deref(Expr::make_var("r")), Expr::make_i32(100))));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Gt, Expr::make_deref(Expr::make_var("r")), Expr::make_i32(0)));
        fn.body.push_back(Stmt::make_deref_assign(
            "r",
            Expr::make_binary(BinaryOp::Add, Expr::make_deref(Expr::make_var("r")), Expr::make_i32(1))));
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(find_diag(out.diagnostics, "TautologicalPostcondition") == nullptr);
    }

    // 5h. Asynchronous Spawn inside WithLock followed by Join outside -> NO false DoubleLock!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "spawn_inside_with_lock_join_outside";
        mod.globals.push_back(GlobalDecl{
            "g:m_a", "m_a", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});

        FuncDecl worker;
        worker.id = "fn:worker_locks_ma";
        worker.name = "worker_locks_ma";
        worker.effects = EffectBits::Lock;
        worker.ret_type = TelosType{TypeKind::Void};
        worker.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m_a"), "g", {Stmt::make_deref_assign("g", Expr::make_i64(11))}));
        mod.functions.push_back(std::move(worker));

        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.effects = EffectBits::Lock | EffectBits::Thread;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::Void}), std::nullopt});
        main_fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m_a"), "ga",
            {Stmt::make_deref_assign("ga", Expr::make_i64(1)),
             Stmt::Assign{"t", Expr::make_spawn("fn:worker_locks_ma")}}));
        main_fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t")});
        main_fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mod.functions.push_back(std::move(main_fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.concurrency_violations == 0);
    }

    // 5i. SliceSet in a While loop on with_lock guard of mutex<buf<i32>> -> proves bounds cleanly!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "while_slice_set_on_with_lock_buf_guard";

        FuncDecl fn;
        fn.id = "fn:fill_locked_buf";
        fn.name = "fill_locked_buf";
        fn.export_c = true;
        fn.effects = EffectBits::Lock;
        fn.params = {ParamDecl{
            "m", TelosType::make_ref(TelosType::make_mutex(
                     TelosType::make_buf(TelosType{TypeKind::I32})))}};
        fn.ret_type = TelosType{TypeKind::Void};

        std::vector<Stmt> lock_body;
        lock_body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(
                BinaryOp::Lte, Expr::make_var("i"), Expr::make_buf_len(Expr::make_var("g")))));

        std::vector<Stmt> loop_body;
        loop_body.push_back(Stmt::make_slice_set("g", Expr::make_var("i"), Expr::make_i32(7)));
        loop_body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        lock_body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("i"), Expr::make_buf_len(Expr::make_var("g"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_buf_len(Expr::make_var("g")), Expr::make_var("i")),
            std::move(loop_body)));

        fn.body.push_back(Stmt::make_with_lock(Expr::make_var("m"), "g", std::move(lock_body)));
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.loops_proved == 1);
        CHECK(out.report.slice_bounds_proved >= 1);
    }
}

void test_v8_condvar_and_rwlock_discipline() {
    using namespace telos;
    std::cout << "  [6] test_v8_condvar_and_rwlock_discipline...\n";

    // 6a. condvar_wait outside with_lock -> MUST fail with CondVarWaitWithoutLock
    {
        TelosModule mod;
        mod.ir_version = 8;
        mod.module_name = "v8_cv_no_lock";
        mod.globals.push_back(GlobalDecl{
            "g:m", "g_m", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});
        mod.globals.push_back(GlobalDecl{
            "g:cv", "g_cv", TelosType::make_condvar(), Expr::make_condvar_new()});

        FuncDecl fn;
        fn.id = "fn:bad";
        fn.name = "bad";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::make_condvar_wait(Expr::make_var("g_cv"), Expr::make_var("g_m")));
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.concurrency_violations >= 1);
        CHECK(has_diag_containing(out.diagnostics, "CondVarWaitWithoutLock", "with_lock"));
    }

    // 6b. condvar_wait_timeout holding wrong mutex -> MUST fail with CondVarWaitWithoutLock
    {
        TelosModule mod;
        mod.ir_version = 8;
        mod.module_name = "v8_cv_wrong_lock";
        mod.globals.push_back(GlobalDecl{
            "g:m1", "g_m1", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});
        mod.globals.push_back(GlobalDecl{
            "g:m2", "g_m2", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});
        mod.globals.push_back(GlobalDecl{
            "g:cv", "g_cv", TelosType::make_condvar(), Expr::make_condvar_new()});

        FuncDecl fn;
        fn.id = "fn:wrong";
        fn.name = "wrong";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::Bool};
        fn.body.push_back(Stmt::Let{"w", TelosType{TypeKind::Bool}, Expr::make_bool(false)});
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("g_m1"), "g1",
            {Stmt::Assign{"w", Expr::make_condvar_wait_timeout(
                                   Expr::make_var("g_cv"),
                                   Expr::make_var("g_m2"),
                                   Expr::make_i64(1000))}}));
        fn.body.push_back(Stmt::Return{Expr::make_var("w")});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.concurrency_violations >= 1);
        CHECK(has_diag_containing(out.diagnostics, "CondVarWaitWithoutLock", "with_lock"));
    }

    // 6c. condvar_wait inside matching with_lock through Arc<Mutex<i64>> -> PASSES!
    {
        TelosModule mod;
        mod.ir_version = 8;
        mod.module_name = "v8_cv_arc_ok";

        FuncDecl fn;
        fn.id = "fn:wait_ok";
        fn.name = "wait_ok";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::Lock | EffectBits::ReadMem;
        fn.params = {
            ParamDecl{"m", TelosType::make_arc(TelosType::make_mutex(TelosType{TypeKind::I64}))},
            ParamDecl{"cv", TelosType::make_arc(TelosType::make_condvar())},
        };
        fn.ret_type = TelosType{TypeKind::Bool};
        fn.body.push_back(Stmt::Let{"woke", TelosType{TypeKind::Bool}, Expr::make_bool(false)});
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_arc_deref(Expr::make_var("m")), "g",
            {Stmt::make_condvar_wait(
                 Expr::make_arc_deref(Expr::make_var("cv")),
                 Expr::make_arc_deref(Expr::make_var("m"))),
             Stmt::Assign{"woke", Expr::make_condvar_wait_timeout(
                                      Expr::make_arc_deref(Expr::make_var("cv")),
                                      Expr::make_arc_deref(Expr::make_var("m")),
                                      Expr::make_i64(5000))}}));
        fn.body.push_back(Stmt::Return{Expr::make_var("woke")});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.concurrency_violations == 0);
    }

    // 6d. RwLock read-to-write upgrade deadlock (`with_read_lock rw { with_write_lock rw { ... } }`) -> REJECTED!
    {
        TelosModule mod;
        mod.ir_version = 8;
        mod.module_name = "v8_rwlock_upgrade_deadlock";
        mod.globals.push_back(GlobalDecl{
            "g:rw", "g_rw", TelosType::make_rwlock(TelosType{TypeKind::I64}), Expr::make_i64(0)});

        FuncDecl fn;
        fn.id = "fn:upgrade";
        fn.name = "upgrade";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::make_with_read_lock(
            Expr::make_var("g_rw"), "r",
            {Stmt::make_with_write_lock(
                Expr::make_var("g_rw"), "w",
                {Stmt::make_deref_assign("w", Expr::make_i64(42))})}));
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.concurrency_violations >= 1 || !out.diagnostics.empty());
    }

    // 6e. Valid RwLock read and sequential write -> PASSES!
    {
        TelosModule mod;
        mod.ir_version = 8;
        mod.module_name = "v8_rwlock_ok";
        mod.globals.push_back(GlobalDecl{
            "g:rw", "g_rw", TelosType::make_rwlock(TelosType{TypeKind::I64}), Expr::make_i64(1)});

        FuncDecl fn;
        fn.id = "fn:rw_ok";
        fn.name = "rw_ok";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Let{"v", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::make_with_read_lock(
            Expr::make_var("g_rw"), "r",
            {Stmt::Assign{"v", Expr::make_deref(Expr::make_var("r"))}}));
        fn.body.push_back(Stmt::make_with_write_lock(
            Expr::make_var("g_rw"), "w",
            {Stmt::make_deref_assign("w", Expr::make_i64(99))}));
        fn.body.push_back(Stmt::Return{Expr::make_var("v")});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(out.ok);
        CHECK(out.report.concurrency_violations == 0);
    }
}

}  // namespace

int main() {
    test_bitwise_shift_and_rem_vcs();
    test_ieee754_fp_and_cast_vcs();
    test_mut_slice_buf_and_box_vcs();
    test_concurrency_analyzer_deadlock_and_double_lock();
    test_review_soundness_and_context_sensitivity();
    test_v8_condvar_and_rwlock_discipline();

    std::cout << "test_telos_concurrency: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
