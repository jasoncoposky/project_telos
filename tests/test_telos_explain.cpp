#include "telos/codec.hpp"
#include "telos/contract_explainer.hpp"
#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/verifier.hpp"

#include <nlohmann/json.hpp>

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <set>
#include <string>
#include <string_view>
#include <vector>

using namespace telos;

namespace {

int g_pass = 0;
int g_fail = 0;

#define CHECK(cond)                                                               \
    do {                                                                          \
        if (cond) {                                                               \
            ++g_pass;                                                             \
        } else {                                                                  \
            ++g_fail;                                                             \
            std::cerr << "FAIL " << __FILE__ << ":" << __LINE__ << ": " #cond     \
                      << "\n";                                                    \
        }                                                                         \
    } while (0)

bool contains_str(const std::vector<std::string>& vec, std::string_view needle) {
    for (const auto& s : vec) {
        if (s == needle) {
            return true;
        }
    }
    return false;
}

int64_t parse_i64_arg(const ConcreteWitnessExample& ex, std::string_view name) {
    for (const auto& [k, v] : ex.args) {
        if (k == name) {
            return std::stoll(v);
        }
    }
    return 0;
}

// ============================================================================
// 1. Plain-English AST rendering + Effect Chips + Loops + Security Notes
// ============================================================================

void test_english_rendering_and_effects() {
    // Range idiom: (and (gte a lo) (lte a hi))
    {
        Expr e = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("a"), Expr::make_var("lo")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("a"), Expr::make_var("hi")));
        CHECK(render_expr_english(e) == "a is between lo and hi (inclusive)");
    }

    // Half-open range idiom with slice_len: (and (gte x 0) (lt x (slice_len s)))
    {
        Expr e = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i64(0)),
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("x"), Expr::make_slice_len(Expr::make_var("s"))));
        CHECK(render_expr_english(e) == "x is in [0, s.len)");
    }

    // Result variable, arithmetic, bitwise, field, deref, slice_index, vec_len, cast, call
    {
        Expr e = Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_var("result"),
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_field_get(Expr::make_var("pt"), "x"),
                Expr::make_slice_index(Expr::make_var("buf"), Expr::make_i64(0))));
        CHECK(render_expr_english(e) == "return value == pt.x + buf[0]");
    }
    {
        Expr e = Expr::make_binary(
            BinaryOp::Gte,
            Expr::make_deref(Expr::make_var("p")),
            Expr::make_vec_len(Expr::make_var("items")));
        CHECK(render_expr_english(e) == "*p >= items.len");
    }
    {
        Expr e = Expr::make_binary(
            BinaryOp::BitAnd,
            Expr::make_cast(TelosType{TypeKind::U64}, Expr::make_var("n")),
            Expr::make_u64(7));
        CHECK(render_expr_english(e) == "n as u64 & 7");
    }
    {
        Expr e = Expr::make_unary(
            UnaryOp::Not,
            Expr::make_binary(BinaryOp::Neq, Expr::make_var("a"), Expr::make_var("b")));
        CHECK(render_expr_english(e) == "not (a != b)");
    }
    {
        Expr e = Expr::make_call("helper", {Expr::make_var("x"), Expr::make_i32(1)});
        CHECK(render_expr_english(e) == "helper(x, 1)");
    }

    // Build a module with Pure, ReadMem, Alloc+Io functions, plus loop & taint metadata
    TelosModule mod;
    mod.ir_version = 5;
    mod.module_name = "effects_demo";

    // Pure function with loop invariant + decreases
    {
        FuncDecl fn;
        fn.id = "fn_sum_to";
        fn.name = "sum_to";
        fn.visibility = Visibility::Public;
        fn.params = {{"n", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.effects = EffectBits::Pure;
        fn.taint_role = TaintRole::Sanitizer;
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i64(100))));
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)));

        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            {
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i64(0)),
                    Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("n"))),
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("acc"), Expr::make_i64(0)),
                Expr::make_binary(
                    BinaryOp::Lte,
                    Expr::make_var("acc"),
                    Expr::make_binary(BinaryOp::Mul, Expr::make_var("i"), Expr::make_i64(100))),
            },
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
            {
                Stmt::Assign{
                    "acc",
                    Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_var("i")),
                },
                Stmt::Assign{
                    "i",
                    Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1)),
                },
            }));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));
    }

    // ReadMem function
    {
        FuncDecl fn;
        fn.id = "fn_first_byte";
        fn.name = "first_byte";
        fn.visibility = Visibility::Public;
        fn.params = {{"s", TelosType::make_slice(TelosType{TypeKind::U8})}};
        fn.ret_type = TelosType{TypeKind::U8};
        fn.effects = EffectBits::ReadMem;
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gt, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(0)));
        fn.body.push_back(
            Stmt::Return{Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0))});
        mod.functions.push_back(std::move(fn));
    }

    // Alloc + Io function (also private to test filtering)
    {
        FuncDecl fn;
        fn.id = "fn_alloc_io";
        fn.name = "alloc_io_helper";
        fn.visibility = Visibility::Private;
        fn.visibility_explicit = true;
        fn.params = {{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Alloc | EffectBits::Io;
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});
        mod.functions.push_back(std::move(fn));
    }

    TelosVerifyOptions vopts;
    vopts.strict_dead_code = false;  // allow unreferenced private alloc_io_helper for visibility filter test
    const auto ver = TelosVerifier::verify(mod, vopts);
    if (!ver.ok) {
        for (const auto& d : ver.diagnostics) {
            std::cerr << "  verify diag [" << d.code << "] " << d.json_path << ": " << d.message << "\n";
        }
    }
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    // Default (include_private = false): only 2 public functions
    {
        const ContractExplanationReport rep = explain_module_contracts_static(*ver.verified);
        CHECK(rep.ok);
        CHECK(rep.functions.size() == 2);

        const auto& sum_fn = rep.functions[0];
        CHECK(sum_fn.fn_name == "sum_to");
        CHECK(sum_fn.signature_display == "fn sum_to(n: i64) -> i64");
        CHECK(contains_str(sum_fn.allowed_effects, "Pure (no side effects)"));
        CHECK(contains_str(sum_fn.forbidden_effects, "No heap allocation"));
        CHECK(contains_str(sum_fn.forbidden_effects, "No I/O"));
        CHECK(contains_str(sum_fn.forbidden_effects, "No C FFI"));
        CHECK(contains_str(sum_fn.forbidden_effects, "No memory mutation"));
        CHECK(contains_str(sum_fn.forbidden_effects, "No locking/threading"));
        CHECK(sum_fn.requires_english.size() == 1);
        CHECK(sum_fn.requires_english[0] == "n is between 0 and 100 (inclusive)");
        CHECK(!sum_fn.loop_summaries.empty());
        CHECK(sum_fn.loop_summaries[0].find("terminates via decreasing n - i") != std::string::npos);
        CHECK(!sum_fn.security_notes.empty());
        CHECK(sum_fn.security_notes[0].find("Taint sanitizer") != std::string::npos);

        // Near-miss rejected inputs for 0 <= n <= 100 should hit both -1 and 101!
        CHECK(sum_fn.rejected_examples.size() >= 2);
        bool saw_neg1 = false;
        bool saw_101 = false;
        for (const auto& rej : sum_fn.rejected_examples) {
            CHECK(!rej.evaluated_jit);
            CHECK(!rej.violated_clause.empty());
            const int64_t nv = parse_i64_arg(rej, "n");
            if (nv < 0) {
                saw_neg1 = true;
            }
            if (nv > 100) {
                saw_101 = true;
            }
        }
        CHECK(saw_neg1);
        CHECK(saw_101);

        const auto& slice_fn = rep.functions[1];
        CHECK(slice_fn.fn_name == "first_byte");
        CHECK(contains_str(slice_fn.allowed_effects, "Read memory"));
        CHECK(contains_str(slice_fn.forbidden_effects, "No heap allocation"));
        CHECK(contains_str(slice_fn.forbidden_effects, "No memory mutation"));
        CHECK(slice_fn.strength == ContractStrength::Unconstrained);
        CHECK(!slice_fn.valid_examples.empty());
        CHECK(!slice_fn.rejected_examples.empty());
    }

    // fn_filter matches private function explicitly
    {
        ContractExplainOptions opts;
        opts.fn_filter = "alloc_io_helper";
        const ContractExplanationReport rep = explain_module_contracts_static(*ver.verified, opts);
        CHECK(rep.ok);
        CHECK(rep.functions.size() == 1);
        CHECK(rep.functions[0].fn_name == "alloc_io_helper");
        CHECK(!rep.functions[0].is_public);
        CHECK(contains_str(rep.functions[0].allowed_effects, "Heap allocation"));
        CHECK(contains_str(rep.functions[0].allowed_effects, "I/O"));
        CHECK(!contains_str(rep.functions[0].forbidden_effects, "No heap allocation"));
        CHECK(!contains_str(rep.functions[0].forbidden_effects, "No I/O"));
        CHECK(contains_str(rep.functions[0].forbidden_effects, "No C FFI"));
    }
}

// ============================================================================
// 2. Concrete Z3 Witness Synthesis + ORC LLJIT Observed Output (clamp & abs_diff)
// ============================================================================

TelosModule make_clamp_and_abs_diff_module() {
    TelosModule mod;
    mod.ir_version = 5;
    mod.module_name = "math_utils";

    // fn clamp(x: i64, lo: i64, hi: i64) -> i64
    // requires: lo <= hi
    // ensures: result >= lo && result <= hi
    {
        FuncDecl fn;
        fn.id = "fn_clamp";
        fn.name = "clamp";
        fn.visibility = Visibility::Public;
        fn.export_c = true;
        fn.params = {
            {"x", TelosType{TypeKind::I64}},
            {"lo", TelosType{TypeKind::I64}},
            {"hi", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.effects = EffectBits::Pure;
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("lo"), Expr::make_var("hi")));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_var("lo")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("result"), Expr::make_var("hi"))));

        fn.body.push_back(Stmt::If{
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_var("lo")),
            {Stmt::Return{Expr::make_var("lo")}},
            {},
        });
        fn.body.push_back(Stmt::If{
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_var("hi")),
            {Stmt::Return{Expr::make_var("hi")}},
            {},
        });
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});
        mod.functions.push_back(std::move(fn));
    }

    // fn abs_diff(a: i64, b: i64) -> i64
    // requires: a >= -1000000 && a <= 1000000 && b >= -1000000 && b <= 1000000
    // ensures: result >= 0 && ((a >= b && result == a - b) || (a < b && result == b - a))
    {
        FuncDecl fn;
        fn.id = "fn_abs_diff";
        fn.name = "abs_diff";
        fn.visibility = Visibility::Public;
        fn.export_c = true;
        fn.params = {
            {"a", TelosType{TypeKind::I64}},
            {"b", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.effects = EffectBits::Pure;
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("a"), Expr::make_i64(-1000000)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("a"), Expr::make_i64(1000000))));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("b"), Expr::make_i64(-1000000)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("b"), Expr::make_i64(1000000))));
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Or,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("a"), Expr::make_var("b")),
                Expr::make_binary(
                    BinaryOp::Eq,
                    Expr::make_var("result"),
                    Expr::make_binary(BinaryOp::Sub, Expr::make_var("a"), Expr::make_var("b")))),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("a"), Expr::make_var("b")),
                Expr::make_binary(
                    BinaryOp::Eq,
                    Expr::make_var("result"),
                    Expr::make_binary(BinaryOp::Sub, Expr::make_var("b"), Expr::make_var("a"))))));

        fn.body.push_back(Stmt::If{
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("a"), Expr::make_var("b")),
            {Stmt::Return{
                Expr::make_binary(BinaryOp::Sub, Expr::make_var("a"), Expr::make_var("b"))}},
            {},
        });
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("b"), Expr::make_var("a"))});
        mod.functions.push_back(std::move(fn));
    }

    return mod;
}

void test_witness_synthesis_and_jit_outputs() {
    const TelosModule mod = make_clamp_and_abs_diff_module();
    const auto ver = TelosVerifier::verify(mod);
    if (!ver.ok) {
        for (const auto& d : ver.diagnostics) {
            std::cerr << "  verify diag [" << d.code << "] " << d.json_path << ": " << d.message << "\n";
        }
    }
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    ContractExplainOptions opts;
    opts.max_valid_examples = 5;
    opts.max_rejected_examples = 3;
    const ContractExplanationReport rep =
        TelosLlvmBackend::explain_module_contracts_jit(*ver.verified, opts);

    CHECK(rep.ok);
    CHECK(rep.functions.size() == 2);

    // Verify clamp witnesses & exact JIT outputs
    const auto& clamp_exp = rep.functions[0];
    CHECK(clamp_exp.fn_name == "clamp");
    CHECK(clamp_exp.valid_examples.size() >= 3);
    std::set<std::string> clamp_seen;
    for (const auto& ex : clamp_exp.valid_examples) {
        CHECK(clamp_seen.insert(ex.summary).second);  // strictly distinct
        CHECK(ex.evaluated_jit);
        const int64_t x = parse_i64_arg(ex, "x");
        const int64_t lo = parse_i64_arg(ex, "lo");
        const int64_t hi = parse_i64_arg(ex, "hi");
        CHECK(lo <= hi);
        const int64_t expected = std::clamp(x, lo, hi);
        CHECK(ex.observed_output == std::to_string(expected));
    }

    // Verify clamp rejected near-miss: lo > hi
    CHECK(!clamp_exp.rejected_examples.empty());
    {
        const auto& rej = clamp_exp.rejected_examples[0];
        CHECK(rej.kind == "near_miss_rejected");
        CHECK(!rej.evaluated_jit);
        CHECK(!rej.violated_clause.empty());
        CHECK(rej.violated_clause.find("lo <= hi") != std::string::npos);
        const int64_t lo = parse_i64_arg(rej, "lo");
        const int64_t hi = parse_i64_arg(rej, "hi");
        CHECK(lo > hi);
    }

    // Verify abs_diff witnesses & exact JIT outputs
    const auto& diff_exp = rep.functions[1];
    CHECK(diff_exp.fn_name == "abs_diff");
    CHECK(diff_exp.valid_examples.size() >= 3);
    std::set<std::string> diff_seen;
    for (const auto& ex : diff_exp.valid_examples) {
        CHECK(diff_seen.insert(ex.summary).second);
        CHECK(ex.evaluated_jit);
        const int64_t a = parse_i64_arg(ex, "a");
        const int64_t b = parse_i64_arg(ex, "b");
        const int64_t expected = (a >= b) ? (a - b) : (b - a);
        CHECK(ex.observed_output == std::to_string(expected));
    }
    CHECK(!diff_exp.rejected_examples.empty());
}

// ============================================================================
// 3. Strength Grading & SpecAmbiguity Q&A (--with-mutations)
// ============================================================================

void test_strength_grading_and_spec_ambiguity_qa() {
    TelosModule mod;
    mod.ir_version = 5;
    mod.module_name = "strength_mod";

    // (a) Unconstrained function (no ensures)
    {
        FuncDecl fn;
        fn.id = "fn_unconstrained";
        fn.name = "unconstrained_inc";
        fn.visibility = Visibility::Public;
        fn.params = {{"x", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.effects = EffectBits::Pure;
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i64(1000)));
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i64(1))});
        mod.functions.push_back(std::move(fn));
    }

    // (b) Under-specified function: weak ensures (result >= 0) on a branchy function
    //     fn weak_score(x: i64) -> i64: if (x < 10) return 0; else return 1;
    //     Mutating `<` to `<=` still satisfies `result >= 0` and diverges on x == 10!
    {
        FuncDecl fn;
        fn.id = "fn_weak_score";
        fn.name = "weak_score";
        fn.visibility = Visibility::Public;
        fn.params = {{"x", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.effects = EffectBits::Pure;
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)));
        fn.body.push_back(Stmt::If{
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i64(10)),
            {Stmt::Return{Expr::make_i64(0)}},
            {},
        });
        fn.body.push_back(Stmt::Return{Expr::make_i64(1)});
        mod.functions.push_back(std::move(fn));
    }

    // (c) Tightly specified function: ensures pins exact value for every input
    {
        FuncDecl fn;
        fn.id = "fn_tight_abs";
        fn.name = "tight_abs";
        fn.visibility = Visibility::Public;
        fn.params = {{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Pure;
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Gt,
            Expr::make_var("x"),
            Expr::make_i32(std::numeric_limits<int32_t>::min())));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Or,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(0)),
                Expr::make_binary(
                    BinaryOp::Eq,
                    Expr::make_var("result"),
                    Expr::make_unary(UnaryOp::Neg, Expr::make_var("x")))),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i32(0)),
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_var("x")))));
        fn.body.push_back(Stmt::If{
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(0)),
            {Stmt::Return{Expr::make_unary(UnaryOp::Neg, Expr::make_var("x"))}},
            {},
        });
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});
        mod.functions.push_back(std::move(fn));
    }

    const auto ver = TelosVerifier::verify(mod);
    if (!ver.ok) {
        for (const auto& d : ver.diagnostics) {
            std::cerr << "  verify diag [" << d.code << "] " << d.json_path << ": " << d.message << "\n";
        }
    }
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    ContractExplainOptions opts;
    opts.with_mutations = true;
    opts.max_mutants_per_fn = 16;
    const ContractExplanationReport rep =
        TelosLlvmBackend::explain_module_contracts_jit(*ver.verified, opts);

    CHECK(rep.ok);
    CHECK(rep.functions.size() == 3);

    // (a) Unconstrained stays Unconstrained even with mutations audited
    const auto& unc = rep.functions[0];
    CHECK(unc.fn_name == "unconstrained_inc");
    CHECK(unc.strength == ContractStrength::Unconstrained);
    CHECK(contract_strength_name(unc.strength) == "unconstrained");

    // (b) Under-specified downgrades to Partial with SpecAmbiguity Q&A + parseable suggested_test_sexpr
    const auto& weak = rep.functions[1];
    CHECK(weak.fn_name == "weak_score");
    CHECK(weak.mutations_audited);
    CHECK(weak.total_mutants >= 1);
    CHECK(weak.strength == ContractStrength::Partial);
    CHECK(contract_strength_name(weak.strength) == "partial");
    CHECK(!weak.ambiguity_questions.empty());

    bool verified_suggested_test = false;
    for (const auto& q : weak.ambiguity_questions) {
        CHECK(!q.mutant_id.empty());
        CHECK(!q.question_text.empty());
        CHECK(!q.suggested_test_sexpr.empty());
        if (!q.suggested_test_sexpr.empty()) {
            // Splice suggested_test_sexpr into the module's S-expr and verify it parses & passes JIT!
            std::string mod_sexpr = encode_sexpr(mod);
            const size_t close_pos = mod_sexpr.rfind(')');
            CHECK(close_pos != std::string::npos);
            if (close_pos != std::string::npos) {
                mod_sexpr.insert(close_pos, "\n  " + q.suggested_test_sexpr + "\n");
                const auto dec = decode_sexpr(mod_sexpr);
                CHECK(dec.ok);
                if (dec.ok) {
                    const auto v2 = TelosVerifier::verify(dec.value);
                    CHECK(v2.ok);
                    if (v2.ok && v2.verified.has_value()) {
                        const auto tr = TelosLlvmBackend::run_tests_jit(*v2.verified);
                        CHECK(tr.ok);
                        CHECK(tr.passed_tests >= 1);
                        verified_suggested_test = true;
                    }
                }
            }
        }
    }
    CHECK(verified_suggested_test);

    // (c) Tightly specified stays Strong with 0 ambiguities
    const auto& tight = rep.functions[2];
    CHECK(tight.fn_name == "tight_abs");
    CHECK(tight.mutations_audited);
    CHECK(tight.total_mutants >= 1);
    CHECK(tight.strength == ContractStrength::Strong);
    CHECK(contract_strength_name(tight.strength) == "strong");
    CHECK(tight.ambiguity_questions.empty());

    // 4. JSON & Markdown serialization checks
    const nlohmann::json j = contract_explanation_to_json(rep);
    CHECK(j["ok"].get<bool>() == true);
    CHECK(j["workspace_or_module"].get<std::string>() == "strength_mod");
    CHECK(j["functions"].is_array());
    CHECK(j["functions"].size() == 3);
    CHECK(j["functions"][0]["strength"].get<std::string>() == "unconstrained");
    CHECK(j["functions"][1]["strength"].get<std::string>() == "partial");
    CHECK(j["functions"][1]["ambiguity_questions"].is_array());
    CHECK(!j["functions"][1]["ambiguity_questions"].empty());
    CHECK(j["functions"][2]["strength"].get<std::string>() == "strong");

    // Round-trip JSON dump/parse
    const nlohmann::json reparsed = nlohmann::json::parse(j.dump());
    CHECK(reparsed == j);

    // Markdown output checks
    const std::string md = contract_explanation_to_markdown(rep);
    CHECK(md.find("# Contract Explanation: strength_mod") != std::string::npos);
    CHECK(md.find("fn weak_score(x: i64) -> i64") != std::string::npos);
    CHECK(md.find("**PARTIAL**") != std::string::npos);
    CHECK(md.find("**STRONG**") != std::string::npos);
    CHECK(md.find("Spec Ambiguity Audit") != std::string::npos);
    CHECK(md.find("```telos") != std::string::npos);
}

// ============================================================================
// 4. Multi-Module Workspace explain_workspace_contracts_jit
// ============================================================================

void test_workspace_explain_jit() {
    // Module A: core_math exports clamp(x, lo, hi)
    TelosModule mod_a;
    mod_a.ir_version = 5;
    mod_a.module_name = "core_math";
    {
        FuncDecl fn;
        fn.id = "fn_clamp";
        fn.name = "clamp";
        fn.visibility = Visibility::Public;
        fn.params = {
            {"x", TelosType{TypeKind::I64}},
            {"lo", TelosType{TypeKind::I64}},
            {"hi", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.effects = EffectBits::Pure;
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("lo"), Expr::make_var("hi")));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_var("lo")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("result"), Expr::make_var("hi"))));
        fn.body.push_back(Stmt::If{
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_var("lo")),
            {Stmt::Return{Expr::make_var("lo")}},
            {},
        });
        fn.body.push_back(Stmt::If{
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_var("hi")),
            {Stmt::Return{Expr::make_var("hi")}},
            {},
        });
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});
        mod_a.functions.push_back(std::move(fn));
    }

    // Module B: pct_service imports core_math and exposes clamp_percent(v: i64) -> i64
    TelosModule mod_b;
    mod_b.ir_version = 5;
    mod_b.module_name = "pct_service";
    mod_b.imports.push_back(ImportDecl{"core_math", "cm", {}});
    {
        FuncDecl fn;
        fn.id = "fn_clamp_pct";
        fn.name = "clamp_percent";
        fn.visibility = Visibility::Public;
        fn.params = {{"v", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.effects = EffectBits::Pure;
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("result"), Expr::make_i64(100))));
        fn.body.push_back(Stmt::Return{Expr::make_call(
            "cm::fn_clamp",
            {Expr::make_var("v"), Expr::make_i64(0), Expr::make_i64(100)})});
        mod_b.functions.push_back(std::move(fn));
    }

    const auto ws_ver = TelosVerifier::verify_workspace({mod_a, mod_b});
    CHECK(ws_ver.ok);
    CHECK(ws_ver.verified.has_value());
    if (!ws_ver.verified.has_value()) {
        return;
    }

    // Whole workspace explanation with cross-module JIT execution
    {
        ContractExplainOptions opts;
        opts.max_valid_examples = 4;
        const ContractExplanationReport rep =
            TelosLlvmBackend::explain_workspace_contracts_jit(*ws_ver.verified, {}, opts);
        CHECK(rep.ok);
        CHECK(rep.workspace_or_module == "workspace");
        CHECK(rep.functions.size() == 2);

        const FunctionContractExplanation* pct_exp = nullptr;
        for (const auto& f : rep.functions) {
            if (f.fn_name == "clamp_percent") {
                pct_exp = &f;
            }
        }
        CHECK(pct_exp != nullptr);
        if (pct_exp != nullptr) {
            CHECK(pct_exp->module_name == "pct_service");
            CHECK(pct_exp->ensures_english.size() == 1);
            CHECK(pct_exp->ensures_english[0] == "return value is between 0 and 100 (inclusive)");
            CHECK(pct_exp->valid_examples.size() >= 3);
            for (const auto& ex : pct_exp->valid_examples) {
                CHECK(ex.evaluated_jit);
                const int64_t v = parse_i64_arg(ex, "v");
                const int64_t expected = std::clamp<int64_t>(v, 0, 100);
                CHECK(ex.observed_output == std::to_string(expected));
            }
        }
    }

    // Scoped module_filter
    {
        const ContractExplanationReport rep =
            TelosLlvmBackend::explain_workspace_contracts_jit(*ws_ver.verified, "pct_service");
        CHECK(rep.ok);
        CHECK(rep.workspace_or_module == "pct_service");
        CHECK(rep.functions.size() == 1);
        CHECK(rep.functions[0].fn_name == "clamp_percent");
    }

    // Unknown module_filter fails cleanly
    {
        const ContractExplanationReport rep =
            TelosLlvmBackend::explain_workspace_contracts_jit(*ws_ver.verified, "does_not_exist");
        CHECK(!rep.ok);
        CHECK(!rep.error.empty());
    }
}

// ============================================================================
// 5. Vacuous, Tautological, Zero-Arg JIT, and include_private Edge Cases
// ============================================================================

void test_vacuous_tautological_and_zero_arg() {
    TelosModule mod;
    mod.ir_version = 5;
    mod.module_name = "edge_cases_mod";

    // Vacuous: requires x > 10 && x < 5
    {
        FuncDecl fn;
        fn.id = "fn_vacuous";
        fn.name = "impossible_fn";
        fn.visibility = Visibility::Public;
        fn.params = {{"x", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.effects = EffectBits::Pure;
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i64(10)));
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i64(5)));
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i64(0)));
        fn.body.push_back(Stmt::Return{Expr::make_i64(0)});
        mod.functions.push_back(std::move(fn));
    }

    // Tautological: ensures result == result
    {
        FuncDecl fn;
        fn.id = "fn_taut";
        fn.name = "tautological_fn";
        fn.visibility = Visibility::Public;
        fn.params = {{"x", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.effects = EffectBits::Pure;
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_var("result")));
        fn.body.push_back(Stmt::Return{Expr::make_var("x")});
        mod.functions.push_back(std::move(fn));
    }

    // Zero-arg private function
    {
        FuncDecl fn;
        fn.id = "fn_answer";
        fn.name = "answer";
        fn.visibility = Visibility::Private;
        fn.visibility_explicit = true;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.effects = EffectBits::Pure;
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("result"), Expr::make_i64(42)));
        fn.body.push_back(Stmt::Return{Expr::make_i64(42)});
        mod.functions.push_back(std::move(fn));
    }

    TelosVerifyOptions vopts;
    vopts.strict_dead_code = false;
    vopts.strict_dead_branches = false;
    vopts.strict_tautological_ensures = false;
    vopts.verify_contracts = false;
    const auto ver = TelosVerifier::verify(mod, vopts);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    ContractExplainOptions opts;
    opts.include_private = true;
    const ContractExplanationReport rep =
        TelosLlvmBackend::explain_module_contracts_jit(*ver.verified, opts);
    CHECK(rep.ok);
    CHECK(rep.functions.size() == 3);

    CHECK(rep.functions[0].fn_name == "impossible_fn");
    CHECK(rep.functions[0].strength == ContractStrength::Vacuous);
    CHECK(contract_strength_name(rep.functions[0].strength) == "vacuous");
    CHECK(rep.functions[0].valid_examples.empty());

    CHECK(rep.functions[1].fn_name == "tautological_fn");
    CHECK(rep.functions[1].strength == ContractStrength::Tautological);
    CHECK(contract_strength_name(rep.functions[1].strength) == "tautological");

    CHECK(rep.functions[2].fn_name == "answer");
    CHECK(!rep.functions[2].is_public);
    CHECK(rep.functions[2].valid_examples.size() == 1);
    CHECK(rep.functions[2].valid_examples[0].evaluated_jit);
    CHECK(rep.functions[2].valid_examples[0].observed_output == "42");
}

// ============================================================================
// 6. Flux-Style Struct Refinement Invariant Surfacing & Witness Synthesis
// ============================================================================

void test_struct_refinement_invariants_explain() {
    TelosModule mod;
    mod.ir_version = 12;
    mod.module_name = "refined_explain_mod";

    {
        StructDecl span;
        span.name = "StrSpan";
        span.visibility = Visibility::Public;
        span.fields = {
            FieldDecl{"off", TelosType{TypeKind::I64}},
            FieldDecl{"len", TelosType{TypeKind::I64}},
        };
        span.invariants = {
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("off"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("len"), Expr::make_i64(0)),
        };
        mod.structs.push_back(std::move(span));
    }

    {
        StructDecl rng;
        rng.name = "Range";
        rng.visibility = Visibility::Public;
        rng.fields = {
            FieldDecl{"lo", TelosType{TypeKind::I64}},
            FieldDecl{"hi", TelosType{TypeKind::I64}},
        };
        rng.invariants = {
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("lo"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("lo"), Expr::make_var("hi")),
        };
        mod.structs.push_back(std::move(rng));
    }

    // Function taking StrSpan with NO explicit requires; returns i64 with ensures result >= 0
    {
        FuncDecl fn;
        fn.id = "fn:span_len";
        fn.name = "span_len";
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"span", TelosType::make_struct("StrSpan")}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.effects = EffectBits::Pure;
        fn.ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)));
        fn.body.push_back(Stmt::Return{Expr::make_field_get(Expr::make_var("span"), "len")});
        mod.functions.push_back(std::move(fn));
    }

    // Function returning refined Range with NO explicit ensures -> still graded Strong!
    {
        FuncDecl fn;
        fn.id = "fn:make_unit_range";
        fn.name = "make_unit_range";
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType::make_struct("Range");
        fn.effects = EffectBits::Pure;
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i64(0)));
        fn.body.push_back(Stmt::Return{
            Expr::make_struct_init("Range", {Expr::make_var("x"), Expr::make_var("x")})});
        mod.functions.push_back(std::move(fn));
    }

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const ContractExplanationReport rep = explain_module_contracts_static(*ver.verified);
    CHECK(rep.ok);
    CHECK(rep.functions.size() == 2);

    // 1. span_len: parameter struct invariants surfaced in requires_english / requires_sexpr + witnesses
    const auto& f_span = rep.functions[0];
    CHECK(f_span.fn_name == "span_len");
    CHECK(f_span.requires_english.size() == 2);
    CHECK(f_span.requires_sexpr.size() == 2);
    bool has_off_inv = false;
    bool has_len_inv = false;
    for (const auto& s : f_span.requires_english) {
        if (s.find("[type StrSpan on param span] span.off >= 0") != std::string::npos) {
            has_off_inv = true;
        }
        if (s.find("[type StrSpan on param span] span.len >= 0") != std::string::npos) {
            has_len_inv = true;
        }
    }
    CHECK(has_off_inv);
    CHECK(has_len_inv);
    CHECK(!f_span.valid_examples.empty());
    for (const auto& vex : f_span.valid_examples) {
        // Every synthesized valid example must satisfy StrSpan's off >= 0 && len >= 0 invariants
        CHECK(vex.summary.find("-") == std::string::npos);
    }
    CHECK(!f_span.rejected_examples.empty());
    bool has_struct_boundary_rej = false;
    for (const auto& rex : f_span.rejected_examples) {
        if (rex.violated_clause.find("[type StrSpan on param span]") != std::string::npos) {
            has_struct_boundary_rej = true;
        }
    }
    CHECK(has_struct_boundary_rej);

    // 2. make_unit_range: return type struct invariants surfaced in ensures_english + Strong grade
    const auto& f_mk = rep.functions[1];
    CHECK(f_mk.fn_name == "make_unit_range");
    CHECK(f_mk.ensures_english.size() == 2);
    CHECK(f_mk.ensures_sexpr.size() == 2);
    CHECK(f_mk.strength == ContractStrength::Strong);
    bool has_ret_inv = false;
    for (const auto& s : f_mk.ensures_english) {
        if (s.find("[type Range on return value]") != std::string::npos) {
            has_ret_inv = true;
        }
    }
    CHECK(has_ret_inv);

    // 3. Markdown output contains both param and return struct invariants
    const std::string md = contract_explanation_to_markdown(rep);
    CHECK(md.find("[type StrSpan on param span] span.off >= 0") != std::string::npos);
    CHECK(md.find("[type Range on return value]") != std::string::npos);

    // 4. Cross-module workspace explain surfaces imported struct invariants
    TelosModule consumer;
    consumer.ir_version = 12;
    consumer.module_name = "refined_consumer_mod";
    consumer.imports.push_back(ImportDecl{"refined_explain_mod", "re", {}});
    {
        FuncDecl fn;
        fn.id = "fn:id_range";
        fn.name = "id_range";
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"r", TelosType::make_struct("re::Range")}};
        fn.ret_type = TelosType::make_struct("re::Range");
        fn.effects = EffectBits::Pure;
        fn.body.push_back(Stmt::Return{Expr::make_var("r")});
        consumer.functions.push_back(std::move(fn));
    }

    const auto ws_ver = TelosVerifier::verify_workspace({mod, consumer});
    CHECK(ws_ver.ok);
    CHECK(ws_ver.verified.has_value());
    if (ws_ver.verified.has_value()) {
        const ContractExplanationReport ws_rep =
            TelosLlvmBackend::explain_workspace_contracts_jit(*ws_ver.verified, "refined_consumer_mod");
        CHECK(ws_rep.ok);
        CHECK(ws_rep.functions.size() == 1);
        if (!ws_rep.functions.empty()) {
            const auto& fid = ws_rep.functions[0];
            CHECK(fid.strength == ContractStrength::Strong);
            CHECK(fid.requires_english.size() == 2);
            CHECK(fid.ensures_english.size() == 2);
            CHECK(fid.requires_english[0].find("[type Range on param r]") != std::string::npos);
            CHECK(fid.ensures_english[0].find("[type Range on return value]") != std::string::npos);
        }
    }
}

}  // namespace

int main() {
    test_english_rendering_and_effects();
    test_witness_synthesis_and_jit_outputs();
    test_strength_grading_and_spec_ambiguity_qa();
    test_workspace_explain_jit();
    test_vacuous_tautological_and_zero_arg();
    test_struct_refinement_invariants_explain();

    std::cout << "test_telos_explain: " << g_pass << " passed, " << g_fail << " failed\n";
    return g_fail == 0 ? 0 : 1;
}
