# Track G2 Design Spec: Explicit FFI & Typed Callback Boundary Contracts + TCB Assumption Auditing

**Date:** 2026-12-31
**Status:** Proposed for User Review
**Scope:** `project_telos` (IR, parser, S-expr/JSON formatters, typechecker, Z3 VC engine, `telos explain`, fixed-point bootstrap) + `project_prisma` (Workspace Contract Audit dashboard TCB visibility)
**Prerequisite:** Milestone G1 (`571463f` — Telos SMT Arrays `QF_ABV`/`AUFBV`, ghost `forall` and `old(...)`)

---

## 1. Problem Statement & Goals

With Milestone G1 complete, `telos verify` proves full functional & byte-slice invariants inside pure Telos code. However, real deployments (Dendron's lowered policy kernels, LithOS C shims, Morphe FFI helpers) cross two unverified boundaries:

1. **Foreign C functions (`extern`):** Today, `(extern ...)` cannot declare `requires` or `ensures`. Callers cannot rely on C helper postconditions (or prove they satisfied C preconditions).
2. **Typed callbacks (`fn_ptr` / `call_indirect`):** Today, `(fn_ptr (params T0 T1 ...) (ret R) (effects ...))` has unnamed parameters and no contract clauses. Callbacks like Dendron's `host_expr_cb` / `value_op_cb` or LithOS/HIPAA hooks are completely black-box to Z3.
3. **Hidden Trust Assumptions (TCB Opacity):** Every `extern` or `fn_ptr` postcondition assumed by Z3 is an **unverified axiom** in the Trusted Computing Base (TCB). Without explicit consistency checks and transitive TCB reporting, a contradictory `extern` `ensures` could cause silent *ex falso* unsoundness, and human auditors reviewing a verified entry point in `telos explain` or Prisma Studio cannot see which external C functions or callbacks the proof trusts.

### Goals
1. Support optional `(requires ...)` and `(ensures ...)` on both `(extern ...)` declarations and `(fn_ptr ...)` types (with optional named parameters in `fn_ptr`), 100% backward-compatible with all existing Telos modules and supporting the full G1 ghost language (`forall`, `old`, `slice_index`, `slice_load_*`, `result`).
2. Enforce boundary contracts symmetrically in Z3: prove `requires` at every `extern` and `call_indirect` call site, havoc `mut_ref`/`mut_slice` arguments cleanly, assume `ensures` with pre-call `old(...)` framing, and prove non-nullability before assuming a contracted `fn_ptr`'s `ensures`.
3. Prevent unsoundness across boundaries via:
   - **Z3 Realizability / Consistency Guard:** Prove `SAT(requires && ensures)` for every contracted `extern` and `fn_ptr` type during `telos verify` (rejecting contradictory axioms with `diag_contract`).
   - **Z3 Behavioral Subtyping:** Prove contravariant `requires` (`dst.requires => src.requires`) and covariant `ensures` (`dst.requires && src.ensures => dst.ensures`) at every `fn_addr` or `fn_ptr` coercion into a contracted `fn_ptr` target.
4. Compute **direct and transitive TCB assumptions** in `telos explain --json` / `ws explain --json` and Markdown output, and surface them clearly in Prisma Studio's right-rail Audit dashboard.
5. Preserve byte-identical `(set-logic QF_BV)\n` (zero proof-cache churn and zero slowdown) for all non-array functions, and keep every `project_telos/self/modules/*.telos` module strictly `< 85,000` bytes.

### Non-Goals (Deferred to Milestone G3)
- Modifying `project_dendron/src/native/telos_lowerer.cpp` to emit policy/callback contracts automatically (G3).
- Retroactively annotating existing `extern` declarations across sibling workspaces (`project_lithos`, `project_morphe*`) (G3 / follow-up).

---

## 2. Syntax, IR & Lossless Round-Trip

### 2.1 Surface S-Expression Syntax

#### Contracted `(extern ...)`
`(extern ...)` accepts optional `(requires <expr> ...)` and `(ensures <expr> ...)` clauses in any order alongside `(c_name ...)`, `(params ...)`, `(ret ...)`, and `(effects ...)`:

```lisp
(extern "ext:redact_c" (c_name "c_redact_range")
  (params (buf (mut_slice u8)) (off i64) (n i64))
  (ret i32)
  (effects read_mem write_mem ffi)
  (requires (gte (var off) (i64 0))
            (gte (var n) (i64 0))
            (lte (add (var off) (var n)) (slice_len (var buf))))
  (ensures (eq (var result) (i32 0))
           (forall (i i64) (range (var off) (add (var off) (var n)))
             (eq (slice_index (var buf) (var i)) (cast u8 (i32 0))))
           (forall (i i64) (range (i64 0) (var off))
             (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i)))))))
```

#### Contracted & Named `(fn_ptr ...)`
Existing unnamed syntax remains 100% valid:
```lisp
(fn_ptr (params u64 i32) (ret i32) (effects read_mem))
```
Named and/or contracted syntax adds optional `(<ident> <type>)` entries inside `(params ...)` plus optional `(requires ...)` and `(ensures ...)`:
```lisp
(fn_ptr
  (params (ctx u64) (op i32) (out (mut_slice u8)))
  (ret i64)
  (effects read_mem write_mem)
  (requires (gte (slice_len (var out)) (i64 24)))
  (ensures (gte (var result) (i64 0))
           (forall (i i64) (range (i64 24) (slice_len (var out)))
             (eq (slice_index (var out) (var i)) (old (slice_index (var out) (var i)))))))
```

**LL(2) Disambiguation inside `(fn_ptr (params ...))`:**
- When the next token is `(` followed by an identifier `id`:
  - If `id` is a built-in type constructor (`ref`, `mut_ref`, `slice`, `mut_slice`, `vec`, `option`, `result`, `struct`, `handle`, `thread_handle`, `fn_ptr`, `stack_buf`, `mutex`, `atomic`, `chan_tx`, `chan_rx`, `arc`, `rwlock`, `condvar`, `arena`), parse a bare unnamed `<type>` (existing path).
  - Otherwise, parse a named parameter `(<id> <type>)`.
- If a `fn_ptr` uses unnamed parameters alongside `(requires ...)` or `(ensures ...)`, unnamed parameters receive empty name spans (and cannot be referenced by name, so contracts reference named parameters). Mixing named and unnamed params in the same `fn_ptr` is permitted and preserved losslessly.

### 2.2 Flat Arena IR Extensions (`self/modules/telos_sh_ir.telos`)

1. **`IrExtern`:** Add 4 `i32` fields (default `0` when absent):
   ```lisp
   (field req_off i32)
   (field req_len i32)
   (field ens_off i32)
   (field ens_len i32)
   ```
2. **Side-table `IrFnPtrSpec` (zero size growth on `IrType`):**
   ```lisp
   (struct "IrFnPtrSpec" (vis public)
     (field params_off i32)
     (field params_len i32)
     (field req_off i32)
     (field req_len i32)
     (field ens_off i32)
     (field ens_len i32)
     (field req_tok_start i32)
     (field req_tok_end i32)
     (field ens_tok_start i32)
     (field ens_tok_end i32)
     (field mod_idx i32)
     (field line i32)
     (field tc_checked i32)
     (field has_named_params i32))
   ```
   - Stored in `WorkspaceIr.fn_ptr_specs: (vec (struct "IrFnPtrSpec"))`.
   - `IrType.fixed_len` for `ty_fn_ptr` stores a **1-based** `spec_id = spec_idx + 1` (`0` = no `IrFnPtrSpec`). All existing `IrType` initializers already pass `(i64 0)`, preserving 100% backward compatibility with zero migration risk.
   - `params_off`/`params_len` index directly into `WorkspaceIr.params` (`IrParam`), reusing the exact same parameter storage as `IrFn` and `IrExtern`.
3. **Coercion obligation table `IrFnPtrCoercion`:**
   ```lisp
   (struct "IrFnPtrCoercion" (vis public)
     (field mod_idx i32)
     (field fn_idx i32)
     (field src_tid i32)
     (field dst_tid i32)
     (field line i32)
     (field col i32))
   ```
   - Stored in `WorkspaceIr.fn_ptr_coercions: (vec (struct "IrFnPtrCoercion"))`.

### 2.3 Acyclic Deferred Parsing of `fn_ptr` Contracts (`telos_sh_parser_ty` -> `telos_sh_parser`)

Because `self/telos.workspace.json` compiles `telos_sh_parser_ty` before `telos_sh_parser_expr`:
- Inside `telos_sh_parser_ty::parse_type`, when `(fn_ptr ...)` contains `(requires ...)` or `(ensures ...)`, `parse_type` records the raw token slice `[tok_start, tok_end)` inside `IrFnPtrSpec` (`req_tok_start`/`req_tok_end`, `ens_tok_start`/`ens_tok_end`) by skipping balanced parentheses in $O(\text{tokens})$ without calling `parse_expr`.
- Immediately before `parse_module` returns in `telos_sh_parser.telos` (while `toks` and `lpool` are still live), a bounded resolution loop scans all newly added `IrFnPtrSpec` entries (`spec_idx` from module start to `vec_len(ws.fn_ptr_specs)`), parses each recorded token range with `pe::fn:parse_expr`, flushes expression IDs into `ws.idx_list`, and populates `req_off`/`req_len`/`ens_off`/`ens_len`.
- Because the loop checks `vec_len(ws.fn_ptr_specs)` dynamically, even nested `(fn_ptr ...)` types appearing inside another `fn_ptr`'s contract are resolved automatically.

### 2.4 Lossless Formatting & JSON IR (`telos_sh_fmt_sexpr`, `telos_sh_fmt_json*`)
- **`telos_sh_fmt_sexpr`:**
  - Emits `(requires ...)` / `(ensures ...)` on `(extern ...)` when `req_len > 0` / `ens_len > 0`.
  - Emits named `(<name> <type>)` params and `(requires ...)` / `(ensures ...)` on `(fn_ptr ...)` when `IrType.fixed_len > 0` and the referenced `IrFnPtrSpec` has named params or contracts; emits identical legacy `(fn_ptr (params T0 T1) ...)` when `fixed_len == 0`.
- **`telos_sh_fmt_json_emit` / `telos_sh_fmt_json` / `telos_sh_fmt_json_expr`:**
  - Emits and parses optional `"requires"` and `"ensures"` arrays on `extern` JSON objects.
  - Emits and parses optional `"param_names"`, `"requires"`, and `"ensures"` on `fn_ptr` JSON type objects (using a helper in `telos_sh_fmt_json_expr.telos` where headroom is ~14.7 KB so `telos_sh_fmt_json_emit.telos` stays safely `< 85,000` B).

---

## 3. Typechecking & Universal Coercion Tracking (`telos_sh_typecheck*`)

### 3.1 Contract Typechecking
1. **`IrExtern`:** In `telos_sh_typecheck.telos`, for every `IrExtern` with `req_len > 0 || ens_len > 0`:
   - Push `ex.params` onto a fresh `scope` (`param_scope_len = plen`), set `ctx.fn_ret_tid = ex.ret_tid`, `ctx.fn_effects = ex.effects`.
   - Typecheck `requires` with `spec_mode = 1` (each clause must be `bool`; `old(...)` and synthetic `result` are rejected).
   - Push synthetic `result` (when `ret_tid` is non-void) and typecheck `ensures` with `spec_mode = 2` (each clause must be `bool`; `old(...)` restricted strictly to `ex.params` and enclosing `forall` binders; ghost `read_mem`-only effect rule applies).
2. **`IrFnPtrSpec`:** In `telos_sh_typecheck.telos` (after resolving module types), iterate `ws.fn_ptr_specs` where `tc_checked == 0` and `mod_idx == cur_mod`:
   - Mark `tc_checked = 1`, resolve `spec.params`, and typecheck `spec.requires` (`spec_mode = 1`) and `spec.ensures` (`spec_mode = 2`) against the enclosing `ty_fn_ptr`'s `ret_tid` and `effects`. (Attach `ret_tid` and `effects` onto `IrFnPtrSpec` directly during `parse_type` so checking `IrFnPtrSpec` is self-contained without reverse-scanning `ws.types`!)

### 3.2 `fn_addr` Contract Attachment & Universal Coercion Recording
1. **`check_fn_addr_resolved` (`telos_sh_typecheck_expr.telos`):**
   - When resolving `(fn_addr "fn:foo")` or `(fn_addr "ext:bar")`, if the referenced `IrFn` or `IrExtern` has `req_len > 0 || ens_len > 0`, allocate an `IrFnPtrSpec` copying its `params_off`/`params_len`/`req_off`/`req_len`/`ens_off`/`ens_len`/`ret_tid`/`effects` and store `spec_idx + 1` in the synthesized `ty_fn_ptr`'s `fixed_len`!
   - Result: every `(fn_addr ...)` automatically carries the exact contract of its target function or extern on its own `ty_fn_ptr` type.
2. **Type compatibility (`types_compat`) & Coercion recording (`expect_eq`):**
   - `types_compat` for `ty_fn_ptr` continues checking arity, parameter types, return type, and effect subtyping (`allow_sub != 0` allows `got.effects ⊆ want.effects`).
   - In `expect_eq(ws, ctx, got, want, line, col)` (the single choke point covering `let`, `set`, `ret`, `call` args, `call_indirect` args, `struct_init`, `ok`/`err`/`some`, `vec_push`/`vec_extend_slice`):
     - Walk structurally through `got` and `want` (handling direct `ty_fn_ptr` as well as wrappers `option`, `result`, `ref`, `mut_ref`, `slice`, `mut_slice`, `vec`):
     - Whenever a covariant `ty_fn_ptr` pair `(g_tid, w_tid)` has `g_spec_id != w_spec_id` and `w_spec` has `req_len > 0 || ens_len > 0`, record `IrFnPtrCoercion(cur_mod, cur_fn, g_tid, w_tid, line, col)`.
     - Whenever an invariant wrapper (`mut_ref`, `mut_slice`, `vec`) contains a `ty_fn_ptr` pair with `g_spec_id != w_spec_id` and either side has a non-empty contract, record **both** `(g_tid -> w_tid)` and `(w_tid -> g_tid)` (contract equivalence required for mutable/invariant containers).
     - **Soundness guarantee:** Zero coercion paths can bypass Z3 behavioral subtyping. Passing an uncontracted `fn_ptr` (where `g_spec_id == 0`) into a contracted `fn_ptr` target records `(g_tid -> w_tid)` with empty `src.ensures`, which Z3 rejects unless `w.ensures` is tautological.

---

## 4. Z3 Verification, Consistency Guard & Behavioral Subtyping

### 4.1 Module Architecture (Respecting the 85 KB Cap & Acyclic DAG)
```
telos_sh_vc_arr_ops  (69.5 KB)  <-- add pure contract-metadata lookup helpers
        │
        ▼
telos_sh_vc_expr     (83.6 KB -> trimmed ~81 KB)  <-- unified 7a/7b/7c call contract check/assume for IrFn, IrExtern, IrFnPtrSpec + contracted call_indirect non-null check
        │
        ▼
telos_sh_vc_ffi      (NEW, ~30–40 KB)  <-- verify_ffi_consistency (SAT check) + verify_fn_ptr_coercions (Z3 behavioral subtyping)
        │
        ▼
telos_sh_vc          (72.6 KB)  <-- invoke vc_ffi during verify_workspace / verify_module
```

### 4.2 Call-Site Verification (`extern` & `call_indirect`)
In `telos_sh_vc_expr.telos` section 7 (`ex_call`, `ex_spawn`, `ex_call_indirect`):
1. **Unified contract lookup** (via helper in `telos_sh_vc_arr_ops`):
   - Direct Telos call (`callee_is_extern == 0`): reads `IrFn.{params, req, ens}`.
   - Extern call (`callee_is_extern == 1`): reads `IrExtern.{params, req, ens}`.
   - Indirect call (`ex_call_indirect`): resolves callee expression's `ty_fn_ptr` `spec_id = fixed_len`; if `spec_id > 0`, reads `IrFnPtrSpec.{params, req, ens}`.
2. **Contracted `call_indirect` non-null check:**
   - When `k == ex_call_indirect` and the resolved `IrFnPtrSpec` has `req_len > 0 || ens_len > 0` (and `chk != 0`), verify `(not (= cb_val #x0000000000000000))` via `check_vc(..., diag_contract)` before assuming `ensures`!
   - Uncontracted `call_indirect` sites (e.g., `telos_sh_cdc`, `morphekv`) keep existing behavior untouched.
3. **7a Pre-call `requires`:** Identical to direct calls — bind formal params to `arg_res` (including G1 array metadata) and prove every `requires` clause with `check_vc(..., diag_contract)`.
4. **7b Havoc:** Snapshot `pre_ares`, havoc all `mut_ref` & `mut_slice` args (and retain G1's raw-pointer FFI havoc for `eff_ffi` calls).
5. **7c Post-call `ensures`:** Identical to direct calls (skipped only when `ex_spawn` or inside `forall` `qvars`) — re-bind post-havoc `mut_ref`/`mut_slice` args, bind `entry` snapshot from `pre_ares` for `(old ...)`, bind `result` to `ret_r`, and assume every `ensures` clause onto `env.pc_spans`.
6. **Lazy SMT Logic Preservation (`fn_needs_arr_model`):**
   - Extend `expr_needs_arr_model` in `telos_sh_vc_arr.telos` to inspect any called `IrExtern` or `ex_call_indirect` `IrFnPtrSpec`'s `requires`/`ensures` clauses for array/slice/quantifier usage.
   - Pure `QF_BV` functions without array contracts keep exact `(set-logic QF_BV)\n` (100% proof-cache hit preservation).

### 4.3 Realizability / Consistency Guard (`telos_sh_vc_ffi::verify_ffi_consistency`)
For every `IrExtern` with `ens_len > 0` and every user-declared `IrFnPtrSpec` (with `ens_len > 0` and `tc_checked != 0`, skipping synthetic `fn_addr` specs whose body is already verified by `verify_fn`):
1. Create a fresh `VcEnv` (enabling `arr_enabled` if the contract uses array/slice/quantifier ops).
2. Declare fresh symbolic parameters for `params_off..params_off+params_len` (plus initial array constants if `arr_enabled != 0`).
3. Assume all `requires` clauses onto `env.pc_spans`, then call `arr_snapshot_entry(env)` (capturing entry scalar & array state for `(old ...)`).
4. Havoc all `mut_ref` and `mut_slice` parameters (creating fresh post-state symbolic values/arrays so `(neq (slice_index buf 0) (old (slice_index buf 0)))` is satisfiable!), and declare a fresh symbolic `result` (if `ret_tid` is non-void).
5. Assume all `ensures` clauses onto `env.pc_spans`.
6. Emit `(check-sat)` via Z3:
   - If Z3 returns `unsat`: emit `diag_contract` (`"contradictory extern/fn_ptr contract (requires && ensures is unsatisfiable)"`) at the declaration's `(mod_idx, line, col)`!
   - If Z3 returns `sat`: consistency proved!
   - If Z3 returns `unknown`: emit `diag_vc_timeout` (fail closed so unprovably consistent axioms never slip silently into the TCB).

### 4.4 Behavioral Subtyping (`telos_sh_vc_ffi::verify_fn_ptr_coercions`)
For every recorded `IrFnPtrCoercion(mod_idx, fn_idx, src_tid, dst_tid, line, col)`:
Let `S` be the contract of `src_tid` (empty `req`/`ens` if `src_tid.fixed_len == 0`) and `D` be the contract of `dst_tid`.
1. **Check 1 — Contravariant Preconditions (`D.requires => S.requires`):**
   - Only needed when `S.req_len > 0`.
   - Create fresh `VcEnv` (`arr_enabled` if either `S` or `D` uses array/quantifier ops), allocate shared symbolic param values `v_0..v_{k-1}` (and shared array constants) bound under `D.params` names, assume all `D.requires`, then rebind the SAME symbolic values `v_0..v_{k-1}` under `S.params` names and prove every `S.requires` clause via `check_goal_expr` / `check_vc(..., diag_contract)`!
2. **Check 2 — Covariant Postconditions (`D.requires && S.ensures => D.ensures`):**
   - Only needed when `D.ens_len > 0`.
   - Using the same shared entry state `v_0..v_{k-1}`:
     - Bind `D.params`, assume `D.requires`.
     - Snapshot entry state for `old(...)` under BOTH `S.params` and `D.params` (same underlying SMT constants/arrays!).
     - Havoc all `mut_ref`/`mut_slice` params into shared post-state symbols `v'_0..v'_{k-1}` and create a shared symbolic `result`.
     - Bind `S.params` to post-state `v'` + entry `S` + `result`, assume all `S.ensures`.
     - Bind `D.params` to post-state `v'` + entry `D` + `result`, and prove every `D.ensures` clause via `check_goal_expr` / `check_vc(..., diag_contract)`!
   - Note: If `S` has no `ensures` (`S.ens_len == 0`) and `D.ens_len > 0` is non-tautological, Check 2 fails cleanly with `diag_contract`!

---

## 5. Transitive TCB Assumption Auditing (`telos_sh_explain_tcb` & Prisma Studio)

### 5.1 Telos `explain` TCB Module (`self/modules/telos_sh_explain_tcb.telos`)
Registered right before `telos_sh_explain.telos` in `self/telos.workspace.json`:
- Given `(ws, mod_idx, fn_idx)`, runs a bounded, cycle-safe BFS/DFS over the workspace call graph starting at `fn_idx`:
  - **Direct Telos call (`ex_call` / `ex_spawn`, `callee_is_extern == 0`):** enqueues `callee_idx` if not visited.
  - **Extern call (`ex_call`, `callee_is_extern == 1`):** records a `TcbEntry`:
    - `kind`: `"extern"`
    - `symbol`: `IrExtern.id_span`
    - `c_name`: `IrExtern.c_name`
    - `module_name`: defining module name
    - `via_fn`: enclosing caller `IrFn.id_span` (same as root `fn_id` when direct)
    - `is_direct`: `true` if encountered directly in root `fn_idx`, `false` if via a callee
    - `has_contract`: `ex.ens_len > 0`
    - `ensures_english` / `ensures_sexpr`: rendered via `telos_sh_explain_render`
  - **Indirect callback call (`ex_call_indirect`):** records a `TcbEntry`:
    - `kind`: `"fn_ptr"`
    - `symbol`: variable/param name if callee expr is `ex_var`, else `"indirect_callback"`
    - `c_name`: `""`
    - `module_name`: caller's module name
    - `via_fn`: enclosing caller `IrFn.id_span`
    - `is_direct`: `true` if direct, `false` if transitive
    - `has_contract`: `spec_id > 0 && spec.ens_len > 0`
    - `ensures_english` / `ensures_sexpr`: rendered from `IrFnPtrSpec.ensures`
- Deduplicates entries by `(kind, symbol, via_fn, is_direct)` and sorts deterministically (`is_direct` desc, `has_contract` asc so uncontracted/opaque risks appear first, `kind` asc, `symbol` asc, `via_fn` asc).

### 5.2 `telos explain --json` & Markdown Output (`telos_sh_explain.telos`)
Adds 4 orthogonal fields to every function JSON object (existing `strength` tiers are preserved unchanged):
```json
{
  "tcb_direct_count": 1,
  "tcb_transitive_count": 2,
  "tcb_uncontracted_count": 1,
  "tcb_assumptions": [
    {
      "kind": "extern",
      "symbol": "ext:redact_c",
      "c_name": "c_redact_range",
      "module_name": "hipaa_ffi",
      "via_fn": "fn:redact_wrapper",
      "is_direct": false,
      "has_contract": true,
      "ensures_english": ["result == 0", "for all i in [off, (off + n)): buf[i] == 0"],
      "ensures_sexpr": ["(eq (var result) (i32 0))", "..."]
    }
  ]
}
```
Markdown output appends `### Trusted Computing Base (Unverified Assumptions)` listing direct/transitive external calls, marking `[CONTRACTED ASSUMPTION]` vs `[OPAQUE / UNCONTRACTED]`, or `_None — 100% pure verified Telos._` when empty.

### 5.3 Prisma Studio Audit Dashboard (`project_prisma`)
- **`src/model/audit-summary.js`:**
  - Extend `summarizeWorkspaceAudit(functions)` with:
    - `tcb_functions`: count of functions with `tcb_assumptions.length > 0`
    - `tcb_total_assumptions`: total TCB assumption entries across functions
    - `tcb_contracted_assumptions`: entries with `has_contract === true`
    - `tcb_uncontracted_assumptions`: entries with `has_contract === false`
  - Keep existing fields 100% backward-compatible (all default to `0` when absent on older explain payloads).
- **`src/components/workspace-audit-panel.js`:**
  - Add `'tcb'` to `VALID_FILTERS` and render a `TCB` filter chip (`TCB (N)`) alongside `All`, `Needs Audit`, `Strong`, `Unconstrained`.
  - Add a compact **TCB Footprint** summary pill in the header (`N contracted · M opaque` or `0 external assumptions`).
  - Render a compact `TCB: N` badge on function rows with `tcb_assumptions.length > 0` (amber tone when `tcb_uncontracted_count > 0`, neutral/info tone when all assumptions carry verified-consistent contracts).
  - Inside each expanded function detail card, render a **Trusted Computing Base Assumptions** section showing direct vs `via <via_fn>`, `extern (<c_name>)` vs `fn_ptr`, contracted/opaque status badge, and the plain-English assumed `ensures` clauses.
- Restart the live `:4174` Prisma Studio bridge after verifying `npm test` passes.

---

## 6. Verification & Regression Test Plan

Append a permanent **`=== [G2] ===`** section to `/home/darkfell/dev/project_telos/tests/test_telos_self_host.sh` (executed automatically on `telos_stage3` inside `telos_self_host_fixed_point` CTest):

- **G2.1 — Syntax, Round-Trip, Explain & Typechecking:**
  - Lossless `fmt --to json` ↔ `fmt --to sexpr` round-trip for contracted `extern` and named/contracted `fn_ptr` (including legacy unnamed `fn_ptr` preservation).
  - `ws explain --json` renders `requires`/`ensures` and TCB assumptions accurately.
  - Negative typechecker rejections (`diag_type_mismatch`): `result` in `extern` `requires`, `old(...)` in `extern` `requires`, `old(result)` in `extern` `ensures`, `old(...)` in `fn_ptr` `requires`, non-bool `fn_ptr` `ensures`.
- **G2.2 — `extern` Boundary Contracts & Consistency Guard:**
  - Positive: caller satisfies `extern` `requires` and uses `extern` `ensures` (including G1 `forall` + `old(...)` byte-slice redaction/framing) to prove caller's own postcondition.
  - Negative 1: caller violates `extern` `requires` -> FAILS (`diag_contract`).
  - Negative 2: contradictory `extern` `ensures` (`(ensures (eq (i32 0) (i32 1)))` and conflicting `result > 10 && result < 5`) -> FAILS consistency guard (`diag_contract`) even when never called!
- **G2.3 — `fn_ptr` Callback Contracts & Z3 Behavioral Subtyping:**
  - Positive: Dendron-style `value_op_cb` / `host_expr_cb` + HIPAA byte-redaction callback — caller proves buffer framing via `call_indirect` `ensures` (with non-null guard), and passing a Telos `(fn_addr "fn:...")` with weaker `requires` and stronger `ensures` PASSES Z3 behavioral subtyping.
  - Negative 1: `call_indirect` violates callback `requires` -> FAILS (`diag_contract`).
  - Negative 2: `call_indirect` on contracted `fn_ptr` without non-null proof (`(fn_ptr_null ...)`) -> FAILS (`diag_contract`).
  - Negative 3: `(fn_addr "fn:weak_impl")` missing required `ensures` passed to contracted `fn_ptr` -> FAILS behavioral subtyping (`diag_contract`).
  - Negative 4: `(fn_addr "fn:strict_req")` with stronger `requires` than callback spec -> FAILS behavioral subtyping (`diag_contract`).
  - Negative 5: uncontracted `fn_ptr` variable passed into contracted `fn_ptr` parameter -> FAILS (`diag_contract`).
  - Negative 6: contradictory `fn_ptr` `ensures` -> FAILS consistency guard (`diag_contract`).
- **G2.4 — Direct & Transitive TCB Auditing:**
  - Pure Telos function -> `tcb_direct_count == 0`, `tcb_transitive_count == 0`, `tcb_assumptions == []`.
  - Direct contracted `extern` caller -> `tcb_direct_count == 1`, `tcb_uncontracted_count == 0`, `has_contract == true`, English `ensures` populated.
  - Transitive wrapper calling helper calling opaque `extern` + contracted `fn_ptr` -> `tcb_transitive_count >= 2`, `tcb_uncontracted_count == 1`, `via_fn` accurate, cycle-safe across mutually recursive helpers.
- **Global Verification Gates:**
  - All `self/modules/*.telos` strictly `< 85,000` B.
  - `ctest --test-dir build --output-on-failure` `2/2` PASS before and after refreshing `bootstrap/telos_stage0.ll.xz` + `.sha256` (bit-for-bit Stage-2 == Stage-3 fixed point).
  - Cold `telos ws verify --dir self --no-cache` shows zero `QF_BV` slowdown (~25s).
  - All 5 sibling Telos workspaces (`project_morphe`, `project_morphekv`, `project_morphekvg`, `project_dendron`, `project_lithos`) verify with `0` failures.
  - `project_prisma` `npm test` passes (all existing 32 tests + new G2 TCB unit tests), and live `:4174` Studio bridge restarted & healthy.
