#include "telos/codec.hpp"
#include "telos/graph_gates.hpp"
#include "telos/graph_lower.hpp"
#include "telos/ir.hpp"
#include "telos/vc_prover.hpp"
#include "telos/verifier.hpp"

#include <iostream>
#include <string>
#include <string_view>
#include <vector>

namespace {

int g_passed = 0;
int g_failed = 0;

#define CHECK(cond)                                                                           \
    do {                                                                                      \
        if (cond) {                                                                           \
            ++g_passed;                                                                       \
        } else {                                                                              \
            ++g_failed;                                                                       \
            std::cerr << "FAIL [" << __FILE__ << ":" << __LINE__ << "]: " << #cond << "\n";   \
        }                                                                                     \
    } while (0)

bool has_diag(const telos::TelosVerifyOutcome& out, std::string_view code) {
    for (const auto& d : out.diagnostics) {
        if (d.code == code) {
            return true;
        }
    }
    return false;
}

telos::TelosModule parse_sexpr_or_fail(std::string_view src) {
    const auto dec = telos::decode_sexpr(src);
    if (!dec.ok) {
        ++g_failed;
        std::cerr << "FAIL decode_sexpr: ";
        for (const auto& d : dec.diagnostics) {
            std::cerr << d.code << " (" << d.json_path << "): " << d.message << "; ";
        }
        std::cerr << "\n";
        return {};
    }
    return dec.value;
}

void dump_diags(const telos::TelosVerifyOutcome& out, const char* label) {
    if (!out.diagnostics.empty()) {
        std::cerr << "Diagnostics for " << label << ":\n";
        for (const auto& d : out.diagnostics) {
            std::cerr << "  [" << d.code << "] " << d.json_path << ": " << d.message << "\n";
        }
    }
}

// ============================================================================
// Test 1: All 7 project_insight analyzers fire with non-zero telemetry
// ============================================================================
void test_all_7_insight_analyzers_telemetry() {
    using namespace telos;

    TelosModule mod = parse_sexpr_or_fail(R"(
(module "seven_analyzers" (ir_version 13)
  (struct "Pair" (vis private)
    (field x i64)
    (field y i64))
  (global "g:counter" "counter" (vis private) (atomic i64) (i64 0))
  (fn "fn:inc_global" (name "inc_global") (vis private)
    (params)
    (ret i64)
    (effects read_mem write_mem lock)
    (body
      (let prev i64 (atomic_fetch_add seq_cst (var counter) (i64 1)))
      (ret (var prev))))
  (fn "fn:id_ref" (name "id_ref") (vis private)
    (params (p (ref (box i64))))
    (ret i64)
    (effects read_mem)
    (body
      (ret (deref (deref (var p))))))
  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params (cond bool))
    (ret i64)
    (effects alloc read_mem write_mem lock)
    (body
      (let k i64 (i64 10))
      (let k2 i64 (add (var k) (i64 5)))
      (let pair (struct "Pair") (struct_init "Pair" (i64 1) (i64 2)))
      (field_set pair x (var k2))
      (let px i64 (field (var pair) x))
      (let b_res (result (box i64) i32) (box_new i64 (var px)))
      (let out i64 (i64 0))
      (match (var b_res)
        (arm "Ok" b1
          (let r1 i64 (call "fn:id_ref" (borrow b1)))
          (if (var cond)
            (then (set out (var r1)))
            (else (set out (call "fn:inc_global")))))
        (arm "Err" _
          (set out (i64 -1))))
      (ret (var out)))))
)");

    TelosVerifyOutcome out = TelosVerifier::verify(mod);
    if (!out.ok) dump_diags(out, "test_all_7_insight_analyzers_telemetry");
    CHECK(out.ok);
    CHECK(out.verified.has_value());
    CHECK(out.report.lcp_constants_found > 0);
    CHECK(out.report.alias_edges_materialized > 0);
    CHECK(out.report.memory_ssa_annotations > 0);
    CHECK(out.report.svfg_edges_materialized > 0);
    CHECK(out.report.cdg_edges_materialized > 0);
    CHECK(out.report.modref_cluster_count > 0);
    CHECK(!out.report.provenance_findings.empty());
    if (out.verified.has_value()) {
        CHECK(out.verified->graph().edge_count() == out.report.graph_edges);
    }
}

// ============================================================================
// Test 2: LCP Dead-Branch Pruning (lcp_branches_pruned > 0)
// ============================================================================
void test_lcp_dead_branch_pruning() {
    using namespace telos;

    TelosModule mod = parse_sexpr_or_fail(R"(
(module "lcp_prune" (ir_version 13)
  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params (u i64))
    (ret i64)
    (effects pure)
    (body
      (let a i64 (i64 10))
      (let b i64 (add (mul (var a) (i64 2)) (i64 5)))
      (if (gt (var b) (i64 20))
        (then (ret (var u)))
        (else (ret (i64 0)))))))
)");

    // With strict_dead_branches = true: LCP prunes the infeasible else branch and emits DeadBranch
    {
        TelosVerifyOptions opts;
        opts.strict_dead_branches = true;
        TelosVerifyOutcome out = TelosVerifier::verify(mod, opts);
        CHECK(!out.ok);
        CHECK(has_diag(out, "DeadBranch"));
        CHECK(out.report.lcp_branches_pruned == 1);
        CHECK(out.report.dead_branches == 1);
    }

    // With strict_dead_branches = false: LCP still prunes the branch and verification succeeds
    {
        TelosVerifyOptions opts;
        opts.strict_dead_branches = false;
        TelosVerifyOutcome out = TelosVerifier::verify(mod, opts);
        if (!out.ok) dump_diags(out, "lcp_prune_relaxed");
        CHECK(out.ok);
        CHECK(out.report.lcp_branches_pruned == 1);
        CHECK(out.report.dead_branches == 1);
    }
}

// ============================================================================
// Test 3: SVFG/CSAlias mut_ref Non-Aliasing Precision in Z3 VC Prover + v3 Cache Key
// ============================================================================
void test_svfg_csalias_vc_precision() {
    using namespace telos;

    // 3a. Disjoint local `y` across `mut_ref` call on `x` is proven non-aliased by CSAlias+SVFG
    //     and preserved in Z3 VC proof.
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "svfg_vc_ok" (ir_version 13)
  (fn "fn:bump" (name "bump") (vis private)
    (params (r (mut_ref i64)))
    (ret void)
    (effects write_mem)
    (body
      (deref_set r (i64 99))
      (ret)))
  (fn "fn:caller" (name "caller") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects write_mem)
    (ensures (eq (var result) (i64 20)))
    (body
      (let x i64 (i64 10))
      (let y i64 (i64 20))
      (expr (call "fn:bump" (borrow_mut x)))
      (ret (var y)))))
)");
        CHECK(mod.functions.size() == 2);
        if (mod.functions.size() == 2) {
            auto lowered = lower_to_insight_graph(mod);
            GraphGateOptions gopts;
            GraphGateOutcome go = run_module_graph_gates(
                mod, nullptr, lowered.graph, lowered.node_id_to_json_path, lowered.fn_entry_nodes,
                lowered.branches, gopts);
            CHECK(go.ok);
            const auto it = go.summary.vc_hints.vc_non_aliased_locals.find("fn:caller");
            CHECK(it != go.summary.vc_hints.vc_non_aliased_locals.end());
            if (it != go.summary.vc_hints.vc_non_aliased_locals.end()) {
                CHECK(it->second.contains("y"));
                CHECK(!it->second.contains("x"));
            }

            // Verify proof key sensitivity to vc_hints (telos.proof.v3)
            const std::string k_no_hints =
                compute_fn_proof_key(mod, mod.functions[1], VcProofOptions{}, nullptr, nullptr);
            const std::string k_with_hints = compute_fn_proof_key(
                mod, mod.functions[1], VcProofOptions{}, nullptr, &go.summary.vc_hints);
            CHECK(k_no_hints != k_with_hints);

            TelosVerifyOutcome out = TelosVerifier::verify(mod);
            if (!out.ok) dump_diags(out, "svfg_vc_ok");
            CHECK(out.ok);
            CHECK(out.report.vc_checks_passed > 0);
        }
    }

    // 3b. Raw pointer store re-havocs address-taken `x` (NOT in vc_non_aliased_locals) while
    //     preserving disjoint local `y` (IN vc_non_aliased_locals).
    {
        TelosModule mod_ok = parse_sexpr_or_fail(R"(
(module "svfg_rawptr_ok" (ir_version 13)
  (fn "fn:caller" (name "caller") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects read_mem write_mem ffi)
    (ensures (eq (var result) (i64 20)))
    (body
      (let x u64 (u64 10))
      (let y i64 (i64 20))
      (let px (handle "RawBuf") (var_addr_mut x))
      (set x (u64 10))
      (raw_ptr_store_u64 (var px) (u64 77))
      (ret (var y)))))
)");
        TelosVerifyOutcome out_ok = TelosVerifier::verify(mod_ok);
        if (!out_ok.ok) dump_diags(out_ok, "svfg_rawptr_ok");
        CHECK(out_ok.ok);

        // Negative: claiming `x == 10` after `raw_ptr_store_u64(px, 77)` MUST FAIL because
        // `x` is address-taken and NOT in vc_non_aliased_locals!
        TelosModule mod_bad = parse_sexpr_or_fail(R"(
(module "svfg_rawptr_bad" (ir_version 13)
  (fn "fn:caller" (name "caller") (export_c true) (vis public)
    (params)
    (ret u64)
    (effects read_mem write_mem ffi)
    (ensures (eq (var result) (u64 10)))
    (body
      (let x u64 (u64 10))
      (let px (handle "RawBuf") (var_addr_mut x))
      (set x (u64 10))
      (raw_ptr_store_u64 (var px) (u64 77))
      (ret (var x)))))
)");
        TelosVerifyOutcome out_bad = TelosVerifier::verify(mod_bad);
        CHECK(!out_bad.ok);
        CHECK(has_diag(out_bad, "PostconditionNotMet"));
    }
}

// ============================================================================
// Test 4 & 5: Constant-Time & Secret Implicit-Flow CDG Gate
// ============================================================================
void test_constant_time_gate() {
    using namespace telos;

    // 4. Positive: branchless XOR-OR compare with public slice_len check -> passes with verified == 1
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "ct_positive" (ir_version 13)
  (fn "fn:ct_eq" (name "ct_eq") (export_c true) (vis public) (constant_time true)
    (params (a (slice u8)) (b (slice u8)))
    (ret i32)
    (effects read_mem)
    (body
      (let la i64 (slice_len (var a)))
      (let lb i64 (slice_len (var b)))
      (if (neq (var la) (var lb))
        (then (ret (i32 0)))
        (else))
      (let diff u32 (u32 0))
      (let i i64 (i64 0))
      (while (lt (var i) (var la))
        (invariant (and (gte (var i) (i64 0)) (lte (var i) (var la))))
        (decreases (sub (var la) (var i)))
        (body
          (let ba u32 (cast u32 (slice_index (var a) (var i))))
          (let bb u32 (cast u32 (slice_index (var b) (var i))))
          (set diff (bit_or (var diff) (bit_xor (var ba) (var bb))))
          (set i (add (var i) (i64 1)))))
      (ret (cast i32 (eq (var diff) (u32 0)))))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        if (!out.ok) dump_diags(out, "ct_positive");
        CHECK(out.ok);
        CHECK(out.report.constant_time_fns_verified == 1);
        CHECK(out.report.constant_time_violations == 0);
    }

    // 5a. Negative: secret `if` branch in constant_time fn -> ConstantTimeViolation
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "ct_secret_branch" (ir_version 13)
  (fn "fn:bad_ct" (name "bad_ct") (export_c true) (vis public) (constant_time true)
    (params (k i64))
    (ret i32)
    (effects pure)
    (body
      (if (eq (var k) (i64 0))
        (then (ret (i32 1)))
        (else (ret (i32 0)))))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(has_diag(out, "ConstantTimeViolation"));
        CHECK(out.report.constant_time_violations >= 1);
        CHECK(out.report.constant_time_fns_verified == 0);

        // 5g. Opt-out: strict_constant_time = false -> passes while still counting violations
        TelosVerifyOptions opts;
        opts.strict_constant_time = false;
        TelosVerifyOutcome out_opt = TelosVerifier::verify(mod, opts);
        if (!out_opt.ok) dump_diags(out_opt, "ct_opt_out");
        CHECK(out_opt.ok);
        CHECK(out_opt.report.constant_time_violations >= 1);
    }

    // 5b. Negative: secret slice_index lookup table -> ConstantTimeViolation
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "ct_secret_index" (ir_version 13)
  (fn "fn:sbox" (name "sbox") (export_c true) (vis public) (constant_time true)
    (params (tbl (slice u8)) (idx i64 (secret true)))
    (ret u8)
    (effects read_mem)
    (requires (and (gte (var idx) (i64 0)) (lt (var idx) (slice_len (var tbl)))))
    (body
      (ret (slice_index (var tbl) (var idx))))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(has_diag(out, "ConstantTimeViolation"));
    }

    // 5c. Negative: variable-time div/rem on secret in constant_time fn -> ConstantTimeViolation
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "ct_secret_div" (ir_version 13)
  (fn "fn:bad_div" (name "bad_div") (export_c true) (vis public) (constant_time true)
    (params (k i64 (secret true)) (d i64))
    (ret i64)
    (effects pure)
    (requires (gt (var d) (i64 0)))
    (body
      (ret (div (var k) (var d))))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(has_diag(out, "ConstantTimeViolation"));
    }

    // 5d. Negative: opaque extern call with secret arg in constant_time fn -> ConstantTimeViolation
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "ct_secret_extern" (ir_version 13)
  (extern "ext:opaque_mix" (c_name "opaque_mix")
    (params (x i64))
    (ret i64)
    (effects ffi))
  (fn "fn:bad_ext" (name "bad_ext") (export_c true) (vis public) (constant_time true)
    (params (k i64))
    (ret i64)
    (effects ffi)
    (body
      (ret (call "ext:opaque_mix" (var k))))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(has_diag(out, "ConstantTimeViolation"));
    }

    // 5e. Negative: (secret true) param implicit flow in normal (non-constant_time) fn -> SecretImplicitFlow
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "secret_implicit_flow" (ir_version 13)
  (fn "fn:normal_leak" (name "normal_leak") (export_c true) (vis public)
    (params (key i64 (secret true)))
    (ret i32)
    (effects pure)
    (body
      (if (gt (var key) (i64 42))
        (then (ret (i32 1)))
        (else (ret (i32 0)))))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(has_diag(out, "SecretImplicitFlow"));
        CHECK(out.report.constant_time_violations >= 1);
    }

    // 5f. Negative: interprocedural secret flow into helper branch -> SecretImplicitFlow
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "secret_interproc" (ir_version 13)
  (fn "fn:helper_branch" (name "helper_branch") (vis private)
    (params (v i64))
    (ret i32)
    (effects pure)
    (body
      (if (eq (var v) (i64 0))
        (then (ret (i32 1)))
        (else (ret (i32 0))))))
  (fn "fn:ct_outer" (name "ct_outer") (export_c true) (vis public) (constant_time true)
    (params (k i64))
    (ret i32)
    (effects pure)
    (body
      (ret (call "fn:helper_branch" (var k))))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(has_diag(out, "SecretImplicitFlow"));
        CHECK(out.report.constant_time_fns_verified == 0);
    }
}

// ============================================================================
// Test 6: Mutual Recursion SCC Gate + Joint Z3 `decreases` Proofs
// ============================================================================
void test_mutual_recursion_scc() {
    using namespace telos;

    // 6a. Unproved mutual recursion A -> B -> A rejected with MutualRecursionNoTermination
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "mut_rec_unproved" (ir_version 13)
  (fn "fn:ping" (name "ping") (export_c true) (vis public)
    (params (n i64))
    (ret i64)
    (effects pure)
    (body
      (if (lte (var n) (i64 0))
        (then (ret (i64 0)))
        (else (ret (call "fn:pong" (sub (var n) (i64 1))))))))
  (fn "fn:pong" (name "pong") (vis private)
    (params (n i64))
    (ret i64)
    (effects pure)
    (body
      (if (lte (var n) (i64 0))
        (then (ret (i64 1)))
        (else (ret (call "fn:ping" (sub (var n) (i64 1)))))))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.mutual_recursion_sccs == 1);
        CHECK(has_diag(out, "MutualRecursionNoTermination"));
    }

    // 6b. Valid joint decreases: even(n) <-> odd(n) with `decreases (var n)` accepted & Z3-proved!
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "mut_rec_even_odd" (ir_version 13)
  (fn "fn:is_even" (name "is_even") (export_c true) (vis public)
    (params (n i64))
    (ret bool)
    (effects pure)
    (requires (gte (var n) (i64 0)))
    (decreases (var n))
    (body
      (if (eq (var n) (i64 0))
        (then (ret (bool true)))
        (else (ret (call "fn:is_odd" (sub (var n) (i64 1))))))))
  (fn "fn:is_odd" (name "is_odd") (vis private)
    (params (n i64))
    (ret bool)
    (effects pure)
    (requires (gte (var n) (i64 0)))
    (decreases (var n))
    (body
      (if (eq (var n) (i64 0))
        (then (ret (bool false)))
        (else (ret (call "fn:is_even" (sub (var n) (i64 1)))))))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        if (!out.ok) dump_diags(out, "mut_rec_even_odd");
        CHECK(out.ok);
        CHECK(out.report.mutual_recursion_sccs == 1);
        CHECK(out.report.vc_checks_passed > 0);
    }

    // 6c. Invalid non-decreasing mutual recursion A(n) <-> B(n) rejected by Z3 (FnDecreasesStrict)!
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "mut_rec_non_decreasing" (ir_version 13)
  (fn "fn:a" (name "a") (export_c true) (vis public)
    (params (n i64))
    (ret i64)
    (effects pure)
    (requires (gte (var n) (i64 0)))
    (decreases (var n))
    (body
      (if (eq (var n) (i64 0))
        (then (ret (i64 0)))
        (else (ret (call "fn:b" (var n)))))))
  (fn "fn:b" (name "b") (vis private)
    (params (n i64))
    (ret i64)
    (effects pure)
    (requires (gte (var n) (i64 0)))
    (decreases (var n))
    (body
      (if (eq (var n) (i64 0))
        (then (ret (i64 1)))
        (else (ret (call "fn:a" (sub (var n) (i64 1)))))))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(out.report.mutual_recursion_sccs == 1);
        CHECK(has_diag(out, "FnDecreasesStrict"));
    }
}

// ============================================================================
// Test 7: Lock-Hold Hazard Gate (Self-Deadlock + Blocking Io/Ffi/Thread + Alloc)
// ============================================================================
void test_lock_hold_hazards() {
    using namespace telos;

    // 7a. Nested same-lock re-acquire (direct via run_module_graph_gates, direct RwLock upgrade,
    //     and transitive across helper call) fails closed under DEFAULT options!
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "lock_self_deadlock_direct" (ir_version 13)
  (global "g:mtx" "mtx" (vis private) (mutex i64) (i64 0))
  (fn "fn:bad" (name "bad") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects lock)
    (body
      (let out i64 (i64 0))
      (with_lock (var mtx) g1
        (with_lock (var mtx) g2
          (set out (deref (var g2)))))
      (ret (var out)))))
)");
        auto lowered = lower_to_insight_graph(mod);
        GraphGateOutcome go = run_module_graph_gates(
            mod, nullptr, lowered.graph, lowered.node_id_to_json_path, lowered.fn_entry_nodes,
            lowered.branches, GraphGateOptions{});
        CHECK(!go.ok);
        CHECK(go.summary.lock_hazards >= 1);
        bool saw_lock_diag = false;
        for (const auto& d : go.diagnostics) {
            if (d.code == "LockHoldHazard") saw_lock_diag = true;
        }
        CHECK(saw_lock_diag);
    }

    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "lock_rw_downgrade_direct" (ir_version 13)
  (global "g:rw" "rw" (vis private) (rwlock i64) (i64 0))
  (fn "fn:bad_rw" (name "bad_rw") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects lock)
    (body
      (let out i64 (i64 0))
      (with_write_lock (var rw) w
        (deref_set w (i64 1))
        (with_read_lock (var rw) r
          (set out (deref (var r)))))
      (ret (var out)))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(has_diag(out, "LockHoldHazard"));
        CHECK(out.report.lock_hazards >= 1);
    }

    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "lock_self_deadlock_trans" (ir_version 13)
  (global "g:mtx" "mtx" (vis private) (mutex i64) (i64 0))
  (fn "fn:inner" (name "inner") (vis private)
    (params)
    (ret i64)
    (effects lock)
    (body
      (let v i64 (i64 0))
      (with_lock (var mtx) g
        (set v (deref (var g))))
      (ret (var v))))
  (fn "fn:outer" (name "outer") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects lock)
    (body
      (let v i64 (i64 0))
      (with_lock (var mtx) g
        (set v (call "fn:inner")))
      (ret (var v)))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        CHECK(!out.ok);
        CHECK(has_diag(out, "LockHoldHazard"));
        CHECK(out.report.lock_hazards >= 1);
    }

    // 7b. Direct Io/Ffi under with_lock: recorded in telemetry by default, fail-closed with strict_lock_blocking
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "lock_direct_io" (ir_version 13)
  (global "g:mtx" "mtx" (vis private) (mutex i64) (i64 0))
  (extern "ext:flush_disk" (c_name "flush_disk")
    (params (v i64))
    (ret void)
    (effects io ffi))
  (fn "fn:write_locked" (name "write_locked") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects lock io ffi)
    (body
      (let v i64 (i64 0))
      (with_lock (var mtx) g
        (set v (deref (var g)))
        (expr (call "ext:flush_disk" (var v))))
      (ret (var v)))))
)");
        // Default: passes, records telemetry!
        TelosVerifyOutcome out_def = TelosVerifier::verify(mod);
        if (!out_def.ok) dump_diags(out_def, "lock_direct_io_default");
        CHECK(out_def.ok);
        CHECK(out_def.report.lock_hazards >= 2);
        CHECK(!out_def.report.lock_hazard_findings.empty());

        // Strict blocking: fail-closed with LockHoldHazard!
        TelosVerifyOptions strict_opts;
        strict_opts.strict_lock_blocking = true;
        TelosVerifyOutcome out_strict = TelosVerifier::verify(mod, strict_opts);
        CHECK(!out_strict.ok);
        CHECK(has_diag(out_strict, "LockHoldHazard"));
    }

    // 7c. Transitive Io callee called from with_lock -> rejected under strict_lock_blocking
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "lock_trans_io" (ir_version 13)
  (global "g:mtx" "mtx" (vis private) (mutex i64) (i64 0))
  (extern "ext:log_line" (c_name "log_line")
    (params (v i64))
    (ret void)
    (effects io))
  (fn "fn:helper_log" (name "helper_log") (vis private)
    (params (v i64))
    (ret void)
    (effects io)
    (body
      (expr (call "ext:log_line" (var v)))
      (ret)))
  (fn "fn:outer" (name "outer") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects lock io)
    (body
      (let v i64 (i64 0))
      (with_lock (var mtx) g
        (set v (deref (var g)))
        (expr (call "fn:helper_log" (var v))))
      (ret (var v)))))
)");
        TelosVerifyOptions strict_opts;
        strict_opts.strict_lock_blocking = true;
        TelosVerifyOutcome out = TelosVerifier::verify(mod, strict_opts);
        CHECK(!out.ok);
        CHECK(has_diag(out, "LockHoldHazard"));
    }

    // 7d. Clean lock body passes even under strict_lock_blocking + strict_lock_alloc
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "lock_clean" (ir_version 13)
  (global "g:mtx" "mtx" (vis private) (mutex i64) (i64 0))
  (fn "fn:clean_inc" (name "clean_inc") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects lock)
    (body
      (let v i64 (i64 0))
      (with_lock (var mtx) g
        (set v (deref (var g)))
        (deref_set g (i64 42)))
      (ret (var v)))))
)");
        TelosVerifyOptions strict_opts;
        strict_opts.strict_lock_blocking = true;
        strict_opts.strict_lock_alloc = true;
        TelosVerifyOutcome out = TelosVerifier::verify(mod, strict_opts);
        if (!out.ok) dump_diags(out, "lock_clean");
        CHECK(out.ok);
        CHECK(out.report.lock_hazards == 0);
    }

    // 7e. Alloc under lock: passes when strict_lock_alloc = false, fails when strict_lock_alloc = true
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "lock_alloc" (ir_version 13)
  (global "g:mtx" "mtx" (vis private) (mutex i64) (i64 0))
  (fn "fn:alloc_under_lock" (name "alloc_under_lock") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects lock alloc)
    (body
      (let v i64 (i64 0))
      (with_lock (var mtx) g
        (let br (result (box i64) i32) (box_new i64 (deref (var g))))
        (match (var br)
          (arm "Ok" b (set v (deref (var b))))
          (arm "Err" _ (set v (i64 -1)))))
      (ret (var v)))))
)");
        TelosVerifyOutcome out_def = TelosVerifier::verify(mod);
        if (!out_def.ok) dump_diags(out_def, "lock_alloc_default");
        CHECK(out_def.ok);

        TelosVerifyOptions alloc_opts;
        alloc_opts.strict_lock_alloc = true;
        TelosVerifyOutcome out_strict = TelosVerifier::verify(mod, alloc_opts);
        CHECK(!out_strict.ok);
        CHECK(has_diag(out_strict, "LockHoldHazard"));
    }
}

// ============================================================================
// Test 8: Engineering Budgets (max_stack_depth, strict_hot_loop_hazards, max_modref_clusters)
// ============================================================================
void test_engineering_budgets() {
    using namespace telos;

    // 8a. max_stack_depth (3-deep call chain f1 -> f2 -> f3)
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "stack_depth" (ir_version 13)
  (fn "fn:f3" (name "f3") (vis private)
    (params (x i64))
    (ret i64)
    (effects pure)
    (body (ret (var x))))
  (fn "fn:f2" (name "f2") (vis private)
    (params (x i64))
    (ret i64)
    (effects pure)
    (body (ret (call "fn:f3" (var x)))))
  (fn "fn:f1" (name "f1") (export_c true) (vis public)
    (params (x i64))
    (ret i64)
    (effects pure)
    (body (ret (call "fn:f2" (var x))))))
)");
        TelosVerifyOptions ok_opts;
        ok_opts.max_stack_depth = 3;
        TelosVerifyOutcome out_ok = TelosVerifier::verify(mod, ok_opts);
        if (!out_ok.ok) dump_diags(out_ok, "stack_depth_ok");
        CHECK(out_ok.ok);
        CHECK(out_ok.report.max_call_depth == 3);

        TelosVerifyOptions bad_opts;
        bad_opts.max_stack_depth = 2;
        TelosVerifyOutcome out_bad = TelosVerifier::verify(mod, bad_opts);
        CHECK(!out_bad.ok);
        CHECK(out_bad.report.max_call_depth == 3);
        CHECK(has_diag(out_bad, "StackDepthBudgetExceeded"));
    }

    // 8b. strict_hot_loop_hazards (report-only vs fail-closed)
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "hot_loop" (ir_version 13)
  (fn "fn:loop_alloc" (name "loop_alloc") (export_c true) (vis public)
    (params (n i64))
    (ret i64)
    (effects alloc)
    (requires (and (gte (var n) (i64 0)) (lte (var n) (i64 100))))
    (body
      (let i i64 (i64 0))
      (let acc i64 (i64 0))
      (while (lt (var i) (var n))
        (invariant (and (gte (var i) (i64 0)) (lte (var i) (var n))))
        (decreases (sub (var n) (var i)))
        (body
          (let br (result (box i64) i32) (box_new i64 (var i)))
          (match (var br)
            (arm "Ok" b (set acc (deref (var b))))
            (arm "Err" _ (set acc (i64 -1))))
          (set i (add (var i) (i64 1)))))
      (ret (var acc)))))
)");
        TelosVerifyOutcome out_def = TelosVerifier::verify(mod);
        if (!out_def.ok) dump_diags(out_def, "hot_loop_default");
        CHECK(out_def.ok);
        CHECK(out_def.report.hot_loop_hazards >= 1);
        CHECK(!out_def.report.hot_loop_findings.empty());

        TelosVerifyOptions strict_opts;
        strict_opts.strict_hot_loop_hazards = true;
        TelosVerifyOutcome out_strict = TelosVerifier::verify(mod, strict_opts);
        CHECK(!out_strict.ok);
        CHECK(has_diag(out_strict, "HotLoopHazard"));
    }

    // 8c. max_modref_clusters (passes & exceeds)
    {
        TelosModule mod;
        mod.ir_version = 13;
        mod.module_name = "coupling_budget";
        mod.globals.push_back(GlobalDecl{
            "g:a", "a", TelosType::make_atomic(TelosType{TypeKind::I64}), Expr::make_i64(0),
            Visibility::Private});
        mod.globals.push_back(GlobalDecl{
            "g:b", "b", TelosType::make_atomic(TelosType{TypeKind::I64}), Expr::make_i64(0),
            Visibility::Private});

        FuncDecl fa;
        fa.id = "fn:touch_a";
        fa.name = "touch_a";
        fa.export_c = true;
        fa.visibility = Visibility::Public;
        fa.effects = EffectBits::ReadMem | EffectBits::WriteMem | EffectBits::Lock;
        fa.ret_type = TelosType{TypeKind::I64};
        fa.body.push_back(Stmt::Return{
            Expr::make_atomic_fetch_add(Expr::make_var("a"), Expr::make_i64(1))});
        mod.functions.push_back(std::move(fa));

        FuncDecl fb;
        fb.id = "fn:touch_b";
        fb.name = "touch_b";
        fb.export_c = true;
        fb.visibility = Visibility::Public;
        fb.effects = EffectBits::ReadMem | EffectBits::WriteMem | EffectBits::Lock;
        fb.ret_type = TelosType{TypeKind::I64};
        fb.body.push_back(Stmt::Return{
            Expr::make_atomic_fetch_add(Expr::make_var("b"), Expr::make_i64(1))});
        mod.functions.push_back(std::move(fb));

        TelosVerifyOptions ok_opts;
        ok_opts.max_modref_clusters = 10;
        TelosVerifyOutcome out_ok = TelosVerifier::verify(mod, ok_opts);
        if (!out_ok.ok) dump_diags(out_ok, "coupling_budget_ok");
        CHECK(out_ok.ok);
        CHECK(out_ok.report.modref_cluster_count >= 2);

        TelosVerifyOptions bad_opts;
        bad_opts.max_modref_clusters = 1;
        TelosVerifyOutcome out_bad = TelosVerifier::verify(mod, bad_opts);
        CHECK(!out_bad.ok);
        CHECK(has_diag(out_bad, "CouplingBudgetExceeded"));
    }

    // 8d. Workspace mode graph gates integration check
    {
        TelosModule lib = parse_sexpr_or_fail(R"(
(module "ws_lib" (ir_version 13)
  (fn "fn:leaf" (name "leaf") (vis public)
    (params (x i64))
    (ret i64)
    (effects pure)
    (body (ret (var x)))))
)");
        TelosModule app = parse_sexpr_or_fail(R"(
(module "ws_app" (ir_version 13)
  (import "ws_lib" (as "lib"))
  (fn "fn:mid" (name "mid") (vis private)
    (params (x i64))
    (ret i64)
    (effects pure)
    (body (ret (call "lib::fn:leaf" (var x)))))
  (fn "fn:entry" (name "entry") (export_c true) (vis public)
    (params (x i64))
    (ret i64)
    (effects pure)
    (body
      (let c i64 (i64 5))
      (ret (add (call "fn:mid" (var x)) (var c))))))
)");
        TelosVerifyOptions ok_opts;
        ok_opts.max_stack_depth = 3;
        WorkspaceVerifyOutcome ws_ok = TelosVerifier::verify_workspace({lib, app}, ok_opts);
        CHECK(ws_ok.ok);
        CHECK(ws_ok.report.max_call_depth == 3);
        CHECK(ws_ok.report.lcp_constants_found > 0);
        if (ws_ok.verified.has_value()) {
            CHECK(ws_ok.verified->graph().edge_count() == ws_ok.report.graph_edges);
        }

        TelosVerifyOptions bad_opts;
        bad_opts.max_stack_depth = 2;
        WorkspaceVerifyOutcome ws_bad = TelosVerifier::verify_workspace({lib, app}, bad_opts);
        CHECK(!ws_bad.ok);
        bool saw_stack_diag = false;
        for (const auto& d : ws_bad.diagnostics) {
            if (d.code == "StackDepthBudgetExceeded") saw_stack_diag = true;
        }
        CHECK(saw_stack_diag);
    }
}

// ============================================================================
// Test 9: B1.4 Soundness Hardening Regressions (5 targeted tests)
// ============================================================================
void test_b14_soundness_regressions() {
    using namespace telos;

    // 9a. LCP MUST NOT false-prune branches on parameter-derived locals (Top vs Bottom leak)
    {
        TelosModule mod1 = parse_sexpr_or_fail(R"(
(module "lcp_param_join" (ir_version 13)
  (fn "fn:param_join" (name "param_join") (export_c true) (vis public)
    (params (p i64) (cond bool))
    (ret i64)
    (effects pure)
    (body
      (let x i64 (var p))
      (if (var cond)
        (then (set x (i64 10)))
        (else))
      (if (eq (var x) (i64 10))
        (then (ret (i64 1)))
        (else (ret (i64 2)))))))
)");
        TelosVerifyOptions opts;
        opts.strict_dead_branches = true;
        TelosVerifyOutcome out1 = TelosVerifier::verify(mod1, opts);
        if (!out1.ok) dump_diags(out1, "lcp_param_join");
        CHECK(out1.ok);
        CHECK(out1.report.dead_branches == 0);
        CHECK(out1.report.lcp_branches_pruned == 0);

        // export_c f(p) called internally with f(5) must NOT treat p as Constant(5)!
        TelosModule mod2 = parse_sexpr_or_fail(R"(
(module "lcp_export_param" (ir_version 13)
  (fn "fn:f" (name "f") (export_c true) (vis public)
    (params (p i64))
    (ret i64)
    (effects pure)
    (requires (and (gte (var p) (i64 -1000)) (lte (var p) (i64 1000))))
    (body
      (let x i64 (add (var p) (i64 1)))
      (if (gt (var x) (i64 0))
        (then (ret (i64 1)))
        (else (ret (i64 0))))))
  (fn "fn:caller" (name "caller") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects pure)
    (body (ret (call "fn:f" (i64 5))))))
)");
        TelosVerifyOutcome out2 = TelosVerifier::verify(mod2, opts);
        if (!out2.ok) dump_diags(out2, "lcp_export_param");
        CHECK(out2.ok);
        CHECK(out2.report.dead_branches == 0);
        CHECK(out2.report.lcp_branches_pruned == 0);
    }

    // 9b. Fail-closed raw-ptr havoc without vc_hints + dual-pointer CSAlias/SVFG disjointness
    {
        TelosModule mod_bad = parse_sexpr_or_fail(R"(
(module "vc_raw_nohints" (ir_version 13)
  (fn "fn:stale_x" (name "stale_x") (export_c true) (vis public)
    (params)
    (ret u64)
    (effects read_mem write_mem ffi)
    (ensures (eq (var result) (u64 10)))
    (body
      (let x u64 (u64 10))
      (let px (handle "RawBuf") (var_addr_mut x))
      (set x (u64 10))
      (raw_ptr_store_u64 (var px) (u64 77))
      (ret (var x)))))
)");
        // Direct TelosVcProver with vc_hints == nullptr MUST fail-closed!
        VcProofSummary direct_bad = TelosVcProver::verify_module(
            mod_bad, VcProofOptions{}, nullptr, nullptr, nullptr, nullptr, nullptr);
        CHECK(direct_bad.checks_failed > 0);
        bool bad_has_post = false;
        for (const auto& d : direct_bad.diagnostics) {
            if (d.code == "PostconditionNotMet") bad_has_post = true;
        }
        CHECK(bad_has_post);

        // Dual-pointer module: px -> x, py -> y; store through px MUST preserve y via CSAlias+SVFG,
        // while direct TelosVcProver(..., nullptr) fail-closed havocs BOTH x and y!
        TelosModule mod_dual_y = parse_sexpr_or_fail(R"(
(module "vc_dual_ptr_y" (ir_version 13)
  (fn "fn:dual_y" (name "dual_y") (export_c true) (vis public)
    (params)
    (ret u64)
    (effects read_mem write_mem ffi)
    (ensures (eq (var result) (u64 20)))
    (body
      (let x u64 (u64 10))
      (let y u64 (u64 20))
      (let px (handle "RawBuf") (var_addr_mut x))
      (let py (handle "RawBuf") (var_addr_mut y))
      (set x (u64 10))
      (set y (u64 20))
      (raw_ptr_store_u64 (var px) (u64 77))
      (let _tmp u64 (raw_ptr_load_u64 (var py)))
      (ret (var y)))))
)");
        VcProofSummary direct_dual = TelosVcProver::verify_module(
            mod_dual_y, VcProofOptions{}, nullptr, nullptr, nullptr, nullptr, nullptr);
        CHECK(direct_dual.checks_failed > 0);

        TelosVerifyOutcome full_dual_y = TelosVerifier::verify(mod_dual_y);
        if (!full_dual_y.ok) dump_diags(full_dual_y, "vc_dual_ptr_y");
        CHECK(full_dual_y.ok);
        CHECK(full_dual_y.report.vc_checks_passed >= 1);

        // Companion returning x MUST still fail under TelosVerifier::verify because px aliases x!
        TelosModule mod_dual_x = parse_sexpr_or_fail(R"(
(module "vc_dual_ptr_x" (ir_version 13)
  (fn "fn:dual_x" (name "dual_x") (export_c true) (vis public)
    (params)
    (ret u64)
    (effects read_mem write_mem ffi)
    (ensures (eq (var result) (u64 10)))
    (body
      (let x u64 (u64 10))
      (let y u64 (u64 20))
      (let px (handle "RawBuf") (var_addr_mut x))
      (let py (handle "RawBuf") (var_addr_mut y))
      (set x (u64 10))
      (set y (u64 20))
      (raw_ptr_store_u64 (var px) (u64 77))
      (let _tmp u64 (raw_ptr_load_u64 (var py)))
      (ret (var x)))))
)");
        TelosVerifyOutcome full_dual_x = TelosVerifier::verify(mod_dual_x);
        CHECK(!full_dual_x.ok);
        CHECK(has_diag(full_dual_x, "PostconditionNotMet"));
    }

    // 9c. CT private helper bypass (div / slice_eq / extern) + callsite-sensitive return taint
    {
        // Helper performs variable-time div on secret passed from constant_time caller
        TelosModule mod_div = parse_sexpr_or_fail(R"(
(module "ct_helper_div" (ir_version 13)
  (fn "fn:h_div" (name "h_div") (vis private)
    (params (k i64))
    (ret i64)
    (effects pure)
    (requires (neq (var k) (i64 0)))
    (body (ret (div (i64 100) (var k)))))
  (fn "fn:ct_entry" (name "ct_entry") (export_c true) (vis public)
    (constant_time true)
    (params (secret_k i64 (secret true)))
    (ret i64)
    (effects pure)
    (requires (neq (var secret_k) (i64 0)))
    (body (ret (call "fn:h_div" (var secret_k))))))
)");
        TelosVerifyOutcome out_div = TelosVerifier::verify(mod_div);
        CHECK(!out_div.ok);
        CHECK(has_diag(out_div, "ConstantTimeViolation"));

        // Helper performs short-circuiting slice_eq on secret passed from constant_time caller
        TelosModule mod_seq = parse_sexpr_or_fail(R"(
(module "ct_helper_slice_eq" (ir_version 13)
  (fn "fn:h_eq" (name "h_eq") (vis private)
    (params (a (slice u8)) (b (slice u8)))
    (ret bool)
    (effects read_mem)
    (body (ret (slice_eq (var a) (var b)))))
  (fn "fn:ct_entry" (name "ct_entry") (export_c true) (vis public)
    (constant_time true)
    (params (a (slice u8)) (b (slice u8)))
    (ret bool)
    (effects read_mem)
    (body (ret (call "fn:h_eq" (var a) (var b))))))
)");
        TelosVerifyOutcome out_seq = TelosVerifier::verify(mod_seq);
        CHECK(!out_seq.ok);
        CHECK(has_diag(out_seq, "ConstantTimeViolation"));

        // Helper calls opaque extern with secret passed from constant_time caller
        TelosModule mod_ext = parse_sexpr_or_fail(R"(
(module "ct_helper_extern" (ir_version 13)
  (extern "ext:sink" (c_name "ext_sink")
    (params (x i64))
    (ret i64)
    (effects ffi))
  (fn "fn:h_ext" (name "h_ext") (vis private)
    (params (k i64))
    (ret i64)
    (effects ffi)
    (body (ret (call "ext:sink" (var k)))))
  (fn "fn:ct_entry" (name "ct_entry") (export_c true) (vis public)
    (constant_time true)
    (params (secret_k i64))
    (ret i64)
    (effects ffi)
    (body (ret (call "fn:h_ext" (var secret_k))))))
)");
        TelosVerifyOutcome out_ext = TelosVerifier::verify(mod_ext);
        CHECK(!out_ext.ok);
        CHECK(has_diag(out_ext, "ConstantTimeViolation"));

        // Callsite-sensitive return taint: pure id(x) called with secret AND public args
        // MUST NOT false-flag the public caller branching on id(pub_val)!
        TelosModule mod_id = parse_sexpr_or_fail(R"(
(module "ct_callsite_sensitive" (ir_version 13)
  (fn "fn:id" (name "id") (vis private)
    (params (x i64))
    (ret i64)
    (effects pure)
    (body (ret (var x))))
  (fn "fn:use_secret" (name "use_secret") (export_c true) (vis public)
    (constant_time true)
    (params (k i64 (secret true)))
    (ret i64)
    (effects pure)
    (body (ret (call "fn:id" (var k)))))
  (fn "fn:use_pub" (name "use_pub") (export_c true) (vis public)
    (params (p i64))
    (ret i64)
    (effects pure)
    (body
      (let v i64 (call "fn:id" (var p)))
      (if (eq (var v) (i64 0))
        (then (ret (i64 1)))
        (else (ret (i64 2)))))))
)");
        TelosVerifyOutcome out_id = TelosVerifier::verify(mod_id);
        if (!out_id.ok) dump_diags(out_id, "ct_callsite_sensitive");
        CHECK(out_id.ok);
        CHECK(out_id.report.constant_time_violations == 0);
        CHECK(out_id.report.constant_time_fns_verified == 1);
    }

    // 9d. 2-hop transitive parameter lock self-deadlock (outer locks m -> mid(m) -> leaf(p) locks q)
    {
        TelosModule mod = parse_sexpr_or_fail(R"(
(module "lock_2hop_param" (ir_version 13)
  (global "g:m" "m" (vis private) (mutex i64) (i64 0))
  (fn "fn:leaf" (name "leaf") (vis private)
    (params (q (ref (mutex i64))))
    (ret i64)
    (effects lock)
    (body
      (let v i64 (i64 0))
      (with_lock (var q) g2
        (set v (deref (var g2))))
      (ret (var v))))
  (fn "fn:mid" (name "mid") (vis private)
    (params (p (ref (mutex i64))))
    (ret i64)
    (effects lock)
    (body (ret (call "fn:leaf" (var p)))))
  (fn "fn:outer" (name "outer") (vis private)
    (params (mx (ref (mutex i64))))
    (ret i64)
    (effects lock)
    (body
      (let r i64 (i64 0))
      (with_lock (var mx) g
        (set r (call "fn:mid" (var mx))))
      (ret (var r))))
  (fn "fn:entry" (name "entry") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects lock)
    (body (ret (call "fn:outer" (borrow m))))))
)");
        TelosVerifyOutcome out = TelosVerifier::verify(mod);
        if (out.ok || !has_diag(out, "LockHoldHazard")) {
            dump_diags(out, "lock_2hop_param");
        }
        CHECK(!out.ok);
        CHECK(has_diag(out, "LockHoldHazard"));
        CHECK(out.report.lock_hazards >= 1);
    }

    // 9e. Workspace cross-module SCC key isolation (mod_a SCC fn:alpha <-> fn:helper
    //     also calls imported mod_b::fn:helper with identical local id "fn:helper")
    {
        TelosModule mod_b = parse_sexpr_or_fail(R"(
(module "mod_b" (ir_version 13)
  (fn "fn:helper" (name "helper") (vis public)
    (params (x i64))
    (ret i64)
    (effects pure)
    (requires (and (gte (var x) (i64 0)) (lte (var x) (i64 1000))))
    (ensures (eq (var result) (add (var x) (i64 1))))
    (body (ret (add (var x) (i64 1))))))
)");
        TelosModule mod_a = parse_sexpr_or_fail(R"(
(module "mod_a" (ir_version 13)
  (import "mod_b" (as "b"))
  (fn "fn:alpha" (name "alpha") (export_c true) (vis public)
    (params (n i64))
    (ret i64)
    (effects pure)
    (requires (and (gte (var n) (i64 0)) (lte (var n) (i64 100))))
    (decreases (var n))
    (body
      (if (eq (var n) (i64 0))
        (then (ret (call "b::fn:helper" (i64 0))))
        (else (ret (call "fn:helper" (sub (var n) (i64 1))))))))
  (fn "fn:helper" (name "helper") (vis private)
    (params (n i64))
    (ret i64)
    (effects pure)
    (requires (and (gte (var n) (i64 0)) (lte (var n) (i64 100))))
    (decreases (var n))
    (body
      (if (eq (var n) (i64 0))
        (then (ret (i64 0)))
        (else (ret (call "fn:alpha" (sub (var n) (i64 1)))))))))
)");
        WorkspaceVerifyOutcome ws = TelosVerifier::verify_workspace({mod_b, mod_a});
        if (!ws.ok) {
            std::cerr << "=== ws_scc_key_isolation diagnostics ===\n";
            for (const auto& d : ws.diagnostics) {
                std::cerr << "  [" << d.code << "] " << d.json_path << ": " << d.message << "\n";
            }
        }
        CHECK(ws.ok);
        CHECK(ws.report.mutual_recursion_sccs == 1);
        CHECK(ws.report.vc_checks_failed == 0);
    }
}

}  // namespace

int main() {
    test_all_7_insight_analyzers_telemetry();
    test_lcp_dead_branch_pruning();
    test_svfg_csalias_vc_precision();
    test_constant_time_gate();
    test_mutual_recursion_scc();
    test_lock_hold_hazards();
    test_engineering_budgets();
    test_b14_soundness_regressions();

    std::cout << "test_telos_graph_gates: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
