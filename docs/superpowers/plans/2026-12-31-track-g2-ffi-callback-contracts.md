# Track G2: Explicit FFI & Typed Callback Boundary Contracts + TCB Auditing Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add optional `(requires ...)` / `(ensures ...)` contracts to Telos `(extern ...)` declarations and `(fn_ptr ...)` types (with optional named params), enforce them in Z3 with a realizability/consistency guard and behavioral subtyping, emit direct + transitive TCB assumptions in `telos explain`, and surface TCB footprint & assumptions in Prisma Studio's Audit dashboard.

**Architecture:** `IrExtern` gains contract slice spans while `ty_fn_ptr` links via 1-based `IrType.fixed_len` to a side-table `IrFnPtrSpec` (zero `IrType` bloat) parsed acyclically via deferred token ranges. Typechecking attaches target contracts onto `(fn_addr ...)` and records `IrFnPtrCoercion` obligations at `expect_eq`; VC reuses `telos_sh_vc_expr`'s unified 7a/7b/7c call loop for `IrFn`/`IrExtern`/`IrFnPtrSpec` while a new `telos_sh_vc_ffi` module proves `SAT(requires && ensures)` consistency and Z3 behavioral subtyping. A new `telos_sh_explain_tcb` module walks the call graph for direct & transitive TCB assumptions consumed by `telos_sh_explain` and Prisma Studio (`audit-summary.js` + `workspace-audit-panel.js`).

**Architecture Diagram:**

```mermaid
graph TD
    subgraph "project_telos (Self-Hosted Compiler)"
        IR["telos_sh_ir<br/>IrExtern + IrFnPtrSpec + IrFnPtrCoercion"]
        PTY["telos_sh_parser_ty<br/>LL(2) fn_ptr params + deferred tok ranges"]
        PM["telos_sh_parser<br/>extern contracts + resolve fn_ptr specs"]
        FMT["telos_sh_fmt_sexpr &amp; fmt_json*<br/>lossless S-expr/JSON round-trip"]
        TC["telos_sh_typecheck &amp; typecheck_expr<br/>ghost spec_mode + fn_addr specs + expect_eq coercions"]
        ARR["telos_sh_vc_arr &amp; vc_arr_ops<br/>unified call-contract lookup + lazy array scan"]
        VCE["telos_sh_vc_expr<br/>unified 7a/7b/7c call/extern/call_indirect + non-null"]
        VCF["telos_sh_vc_ffi (NEW)<br/>SAT consistency guard + Z3 subtyping"]
        VC["telos_sh_vc<br/>invoke vc_ffi in verify_workspace"]
        TCB["telos_sh_explain_tcb (NEW)<br/>cycle-safe direct &amp; transitive TCB walk"]
        EXP["telos_sh_explain<br/>JSON + Markdown TCB output"]

        IR --> PTY --> PM --> TC
        PM --> FMT
        TC --> ARR --> VCE --> VCF --> VC
        TC --> TCB --> EXP
    end

    subgraph "project_prisma (Studio Audit Dashboard)"
        AS["src/model/audit-summary.js<br/>TCB workspace rollup"]
        WAP["src/components/workspace-audit-panel.js<br/>TCB pill, filter chip, row badge &amp; inspector"]
        EXP -->|"POST /api/explain/workspace"| AS --> WAP
    end
```

**Tech Stack:** Pure self-hosted Telos IR (`.telos`), Z3 4.8.12 SMT solver (`QF_BV`, `QF_ABV`, `ALL`), LLVM 18 backend, CMake/CTest fixed-point bootstrap (`stage2 == stage3`), zero-dependency Node/Browser ESM (`project_prisma`, `node --test`).

## Global Constraints

- Every module in `/home/darkfell/dev/project_telos/self/modules/*.telos` MUST remain strictly `< 85,000` bytes.
- Every pure `QF_BV` function (no array ops, no `forall`/`old`, no array-contracted extern/callback calls) MUST preserve byte-identical `(set-logic QF_BV)\n` (zero proof-cache churn and zero slowdown).
- Existing legacy unnamed `(fn_ptr (params T0 T1) (ret R) (effects ...))` syntax and uncontracted `(extern ...)` / `(call_indirect ...)` code across `project_telos/self` and all 5 sibling workspaces MUST remain 100% backward-compatible.
- Never kill or disturb running live daemons (`:8080` `lithos_server`, `:8090/:5558` `morphe_cdc_relay`); install binaries atomically (`install -m 755 <src> <dst>.tmp && mv -f <dst>.tmp <dst>`); only restart `:4174` Prisma Studio bridge at the end of Task 6 after `npm test` passes.
- Design spec reference: [2026-12-31-track-g2-ffi-callback-contracts-design.md](file:///home/darkfell/dev/project_telos/docs/superpowers/specs/2026-12-31-track-g2-ffi-callback-contracts-design.md).

---

### Task 1: IR, Acyclic Deferred Parser & Lossless S-expr/JSON Formatters

**Files:**
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_ir.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_parser_ty.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_parser.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_fmt_sexpr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_fmt_json_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_fmt_json_emit.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_fmt_json.telos`

**Interfaces:**
- Consumes: Existing `WorkspaceIr`, `IrExtern`, `IrType`, `IrParam`, `pe::fn:parse_expr`, `lex::Token`.
- Produces:
  - `IrExtern` fields: `req_off`, `req_len`, `ens_off`, `ens_len` (`i32`, default `0`).
  - `IrFnPtrSpec` struct in `WorkspaceIr.fn_ptr_specs`: `params_off`, `params_len`, `req_off`, `req_len`, `ens_off`, `ens_len`, `ret_tid`, `effects`, `req_tok_start`, `req_tok_end`, `ens_tok_start`, `ens_tok_end`, `mod_idx`, `line`, `tc_checked`, `has_named_params`, `is_synthetic` (all `i32`).
  - `IrFnPtrCoercion` struct in `WorkspaceIr.fn_ptr_coercions`: `mod_idx`, `fn_idx`, `src_tid`, `dst_tid`, `line`, `col` (all `i32`).
  - `IrType.fixed_len` holds 1-based `spec_id = spec_idx + 1` (`0` = no spec) for `ty_fn_ptr`.
  - Helper `ir::fn:ws_add_fn_ptr_spec(ws, spec) -> i32` (returns 0-based `spec_idx`, or `-1` on overflow).
  - Lossless S-expr and JSON formatting/parsing for contracted `extern` and named/contracted `fn_ptr`.

- [ ] **Step 1: Extend `telos_sh_ir.telos`**
  1. Add `req_off`, `req_len`, `ens_off`, `ens_len` (`i32`) to `IrExtern` (and update all `struct_init "ir::IrExtern"` call sites in `telos_sh_parser.telos` and `telos_sh_fmt_json.telos` to pass these 4 fields).
  2. Define `IrFnPtrSpec` and `IrFnPtrCoercion` structs:
     ```lisp
     (struct "IrFnPtrSpec" (vis public)
       (field params_off i32)
       (field params_len i32)
       (field req_off i32)
       (field req_len i32)
       (field ens_off i32)
       (field ens_len i32)
       (field ret_tid i32)
       (field effects i32)
       (field req_tok_start i32)
       (field req_tok_end i32)
       (field ens_tok_start i32)
       (field ens_tok_end i32)
       (field mod_idx i32)
       (field line i32)
       (field tc_checked i32)
       (field has_named_params i32)
       (field is_synthetic i32))

     (struct "IrFnPtrCoercion" (vis public)
       (field mod_idx i32)
       (field fn_idx i32)
       (field src_tid i32)
       (field dst_tid i32)
       (field line i32)
       (field col i32))
     ```
  3. Add `(field fn_ptr_specs (vec (struct "IrFnPtrSpec")))` and `(field fn_ptr_coercions (vec (struct "IrFnPtrCoercion")))` to `WorkspaceIr` and initialize both in `ws_new`.
  4. Add `ws_add_fn_ptr_spec` and `ws_add_fn_ptr_coercion` public helpers.

- [ ] **Step 2: Parse named `fn_ptr` params & deferred contract token ranges in `telos_sh_parser_ty.telos`**
  1. Add a private helper `is_type_ctor_kw(lpool, sp) -> bool` returning `true` for the 20 built-in compound type constructors (`ref`, `mut_ref`, `slice`, `mut_slice`, `vec`, `option`, `result`, `struct`, `handle`, `thread_handle`, `fn_ptr`, `stack_buf`, `mutex`, `atomic`, `chan_tx`, `chan_rx`, `arc`, `rwlock`, `condvar`, `arena`).
  2. Add a private helper `skip_balanced_clause(ws, toks, pos, mod_idx, out_start, out_end) -> i32` that records `*out_start = (i32)*pos` and advances across nested `(` / `)` until the matching closing `)` of the clause, recording `*out_end` at the closing `)` and advancing past it (emitting `parse_err` on premature EOF).
  3. Update the `fn_ptr` branch of `parse_type` (`telos_sh_parser_ty.telos:222-265`):
     - Track `p_names: (vec (struct "buf::StrSpan"))`, `has_named: i32 = 0`, `req_s/req_e`, `ens_s/ens_e` (default `-1`), and `fp_line`.
     - Inside `(params ...)`, if current token is `tok_lparen` and `tok[pos+1]` is `tok_ident` with `!is_type_ctor_kw(lpool, tok[pos+1].span)`:
       - Consume `(`, intern the param name into `ws.str_pool`, parse `<type>`, consume `)`, push `(name_sp, pt)` and set `has_named = 1`.
     - Else parse bare `<type>` and push `(span_empty, pt)`.
     - Allow `(requires ...)` and `(ensures ...)` clauses inside `(fn_ptr ...)` (rejecting duplicate `(requires ...)` or `(ensures ...)` cleanly with `add_parse_err`, or supporting single clause per kind via `skip_balanced_clause`).
     - If `has_named != 0 || req_s >= 0 || ens_s >= 0`:
       - Flush `(p_names[i], ptids[i])` into `ws.params` (`spec_poff`, `spec_plen`), push `IrFnPtrSpec` via `ws_add_fn_ptr_spec`, and set `spec_id = (i64)(spec_idx + 1)` as `IrType.fixed_len`!
     - Otherwise keep `IrType.fixed_len = (i64 0)` (byte-identical legacy representation).

- [ ] **Step 3: Parse `extern` contracts and resolve deferred `fn_ptr` contracts in `telos_sh_parser.telos`**
  1. In `parse_extern` (`telos_sh_parser.telos:230-273`):
     - Add `req_v: (vec i32)`, `ens_v: (vec i32)` and accept `(requires ...)` / `(ensures ...)` using the existing `parse_expr_list_clause` helper!
     - Flush `req_v` / `ens_v` into `ws.idx_list` (`r_off/r_len`, `e_off/e_len`) and pass them into `struct_init "ir::IrExtern"`.
  2. Add `resolve_deferred_fn_ptr_specs(ws, toks, lpool, mod_idx, start_spec_idx) -> i32`:
     - Loop `si = start_spec_idx` while `si < vec_len(ws.fn_ptr_specs)` (bounded by `vec_len + 1024` or monotonic `si` against `max_specs` with `decreases`):
     - If `spec.req_tok_start >= 0 && spec.req_tok_end >= spec.req_tok_start`: set local `p = (i64)spec.req_tok_start`, parse expressions via `pe::fn:parse_expr` until `p >= (i64)spec.req_tok_end`, flush into `ws.idx_list`, update `spec.req_off` / `spec.req_len` (and clear `req_tok_start = -1`).
     - Same for `ens_tok_start` / `ens_tok_end` -> `spec.ens_off` / `spec.ens_len`.
     - Invoke `resolve_deferred_fn_ptr_specs` in `parse_module_bytes` right after the module body finishes parsing (while `toks` and `lpool` are still alive, using `start_spec_idx` captured before parsing the module!).

- [ ] **Step 4: Update lossless S-expr and JSON formatters/parsers**
  1. **`telos_sh_fmt_sexpr.telos` (currently `82,570` B — keep additions `< 1.8 KB` so file stays `< 84.5 KB`!):**
     - In `fmt_extern`: if `ext.req_len > 0` emit ` (requires <exprs>)`; if `ext.ens_len > 0` emit ` (ensures <exprs>)` reusing the existing expression-list formatting helper!
     - In `fmt_type` (`ty_fn_ptr` branch, line 208): if `t.fixed_len > 0`, read `IrFnPtrSpec` at `t.fixed_len - 1`; for each param `i`, if `spec.params[i].name.len > 0` emit `(<name> <type>)` else `<type>`; after `(effects ...)`, if `spec.req_len > 0` emit ` (requires ...)` and if `spec.ens_len > 0` emit ` (ensures ...)`.
  2. **`telos_sh_fmt_json_expr.telos` (`70,246` B), `telos_sh_fmt_json_emit.telos` (`82,455` B), `telos_sh_fmt_json.telos` (`62,637` B):**
     - Put JSON `fn_ptr` spec emission/parsing helpers in `telos_sh_fmt_json_expr.telos` (which has ~14.7 KB headroom) or keep `telos_sh_fmt_json_emit.telos` additions under ~1.2 KB:
     - On `extern` JSON object: emit/parse optional `"requires"` and `"ensures"` expression arrays.
     - On `fn_ptr` JSON type object: when `t.fixed_len > 0`, emit `"param_names"` (string array, `""` for unnamed params), `"requires"`, and `"ensures"`; when parsing `fn_ptr` JSON type, if any of `"param_names"` (non-empty), `"requires"`, or `"ensures"` is present, construct `IrFnPtrSpec` and set `IrType.fixed_len = spec_idx + 1`.

- [ ] **Step 5: Verify build, `< 85 KB` cap, and live S-expr/JSON round-trip**
  Run:
  ```bash
  cd /home/darkfell/dev/project_telos
  for f in self/modules/*.telos; do sz=$(wc -c < "$f"); test "$sz" -lt 85000 || { echo "TOO BIG: $f ($sz)"; exit 1; }; done
  ./build/telos ws verify --dir self
  ./build/telos ws build --dir self -O2 --emit-exe /tmp/telos_g2_t1 -L/usr/lib/llvm-18/lib -L/usr/lib/x86_64-linux-gnu -lLLVM-18 -lz3
  # Test fmt --to json -> fmt --to sexpr round-trip on contracted extern + named/contracted fn_ptr + legacy unnamed fn_ptr
  rm -f /tmp/telos_g2_t1
  ```
  Expected: `0` diagnostics, all modules `< 85,000` B, lossless S-expr ↔ JSON round-trip passes.

- [ ] **Step 6: Commit Task 1**
  ```bash
  cd /home/darkfell/dev/project_telos
  git add self/modules/telos_sh_ir.telos self/modules/telos_sh_parser_ty.telos self/modules/telos_sh_parser.telos self/modules/telos_sh_fmt_sexpr.telos self/modules/telos_sh_fmt_json_expr.telos self/modules/telos_sh_fmt_json_emit.telos self/modules/telos_sh_fmt_json.telos
  git commit -m "feat(g2): add extern/fn_ptr contract IR, deferred parser, and S-expr/JSON round-trip"
  ```

---

### Task 2: Ghost Contract Typechecking & Universal `fn_ptr` Coercion Tracking

**Files:**
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_typecheck_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_typecheck.telos`

**Interfaces:**
- Consumes: Task 1 (`IrExtern.{req,ens}`, `IrFnPtrSpec`, `IrFnPtrCoercion`, `ws_add_fn_ptr_spec`, `ws_add_fn_ptr_coercion`).
- Produces:
  - Full ghost `spec_mode` typechecking for `IrExtern` and `IrFnPtrSpec` contracts (reusing G1's `spec_mode = 1` / `spec_mode = 2` and `in_old` param-only rules).
  - `(fn_addr "fn:...")` and `(fn_addr "ext:...")` synthesize a `ty_fn_ptr` carrying a synthetic `IrFnPtrSpec` (`is_synthetic = 1`, `tc_checked = 1`) mirroring the callee's contracts.
  - `expect_eq` records `IrFnPtrCoercion` obligations on `WorkspaceIr.fn_ptr_coercions` for every covariant `ty_fn_ptr` coercion into a contracted target and bidirectional obligations for invariant containers (`vec`, `mut_ref`, `mut_slice`).
  - Expanded self-test cases in `test_sh_typecheck_all()`.

- [ ] **Step 1: Typecheck `IrExtern` and `IrFnPtrSpec` contracts in `telos_sh_typecheck.telos`**
  1. Add helper `check_contract_clauses(ws, ctx, mod_idx, params_off, params_len, ret_tid, eff, req_off, req_len, ens_off, ens_len, line) -> void` that:
     - Builds a fresh `scope: (vec (struct "tce::ScopeVar"))` containing the non-empty named params (`is_ghost_qvar = 0`), sets `ctx.mod_idx = mod_idx`, `ctx.fn_ret_tid = ret_tid`, `ctx.fn_effects = eff`, `ctx.param_scope_len = vec_len(scope)`.
     - Sets `ctx.spec_mode = 1`, `ctx.in_old = 0`, checks each `requires` expression and expects `ty_bool`.
     - If `ret_tid` is non-void, pushes synthetic `result` onto `scope` (after `param_scope_len`, so `old(result)` is automatically rejected by G1's `sidx < param_scope_len` rule!).
     - Sets `ctx.spec_mode = 2`, `ctx.in_old = 0`, checks each `ensures` expression and expects `ty_bool`.
     - Restores `ctx.spec_mode = 0`, `ctx.in_old = 0`.
  2. In `check_module` (`telos_sh_typecheck.telos`), after resolving extern param/return types (lines 88–92), if `ex.req_len > 0 || ex.ens_len > 0`, call `check_contract_clauses(...)` for `ex`.
  3. After resolving all module types/structs/globals/fns, iterate `ws.fn_ptr_specs` where `spec.mod_idx == mod_idx && spec.tc_checked == 0`:
     - Set `spec.tc_checked = 1`, resolve `spec.params` and `spec.ret_tid`, and if `spec.req_len > 0 || spec.ens_len > 0`, call `check_contract_clauses(...)`.
  4. Ensure `ctx.cur_fn_idx` is tracked on `TcCtx` during `check_fn` (`-1` outside functions, `fn_idx` inside `check_fn`) so `expect_eq` can tag recorded `IrFnPtrCoercion` entries with the exact `(mod_idx, fn_idx)`.

- [ ] **Step 2: Attach contracts on `fn_addr` and record coercions in `telos_sh_typecheck_expr.telos`**
  *(Note: `telos_sh_typecheck_expr.telos` is `82,802` B — keep additions compact `< 1.8 KB`, or place the recursive coercion walker helper in `telos_sh_typecheck_conc.telos` / `telos_sh_typecheck.telos` if needed so every module stays strictly `< 85,000` B!)*
  1. In `check_fn_addr_resolved` (`telos_sh_typecheck_expr.telos:1136-1200`):
     - When the resolved `IrFn` (or `IrExtern`) has `req_len > 0 || ens_len > 0`, create a synthetic `IrFnPtrSpec` (`is_synthetic = 1`, `tc_checked = 1`, pointing to the callee's `params_off/params_len/req_off/req_len/ens_off/ens_len/ret_tid/effects`) via `ws_add_fn_ptr_spec`, and pass `(i64)(sidx + 1)` as `fixed_len` to `mk_type(..., ty_fn_ptr, ...)`!
  2. In `expect_eq` (`telos_sh_typecheck_expr.telos:630-638`):
     - Right after `types_compat(ws, got, want, 1, 32)` succeeds, call `record_fn_ptr_coercions(ws, ctx, got, want, 1, line, col, 32)`:
     - If `got` and `want` are both `ty_fn_ptr`:
       - Let `gs = got.fixed_len` and `ws_id = want.fixed_len`.
       - If `gs != ws_id`:
         - If `want` has non-empty contract (`req_len > 0 || ens_len > 0`), push `IrFnPtrCoercion(ctx.mod_idx, ctx.cur_fn_idx, got, want, line, col)`.
         - If `allow_sub == 0` (invariant container) AND `got` has non-empty contract (`req_len > 0 || ens_len > 0`), ALSO push `IrFnPtrCoercion(ctx.mod_idx, ctx.cur_fn_idx, want, got, line, col)`.
     - Recurse into `option`/`result`/`ref`/`slice` (preserving `allow_sub`), `mut_ref`/`mut_slice`/`vec` (passing `allow_sub = 0`).
  3. Also ensure `resolve_type_in_mod` on `ty_fn_ptr` resolves `spec.params` if `fixed_len > 0` so named param types in `IrFnPtrSpec` have resolved `struct_mod`/`struct_idx`!

- [ ] **Step 3: Add Task 2 typechecker tests & verify `< 85 KB` cap**
  1. Add positive & negative typechecker unit cases in `test_sh_typecheck_all` (`telos_sh_typecheck.telos`): valid contracted `extern`, valid named/contracted `fn_ptr`, `fn_addr` coercion recording, and rejections (`result` in `extern` `requires`, `old(...)` in `extern` `requires`, `old(result)` in `extern` `ensures`, `old(...)` in `fn_ptr` `requires`).
  2. Run:
     ```bash
     cd /home/darkfell/dev/project_telos
     for f in self/modules/*.telos; do sz=$(wc -c < "$f"); test "$sz" -lt 85000 || { echo "TOO BIG: $f ($sz)"; exit 1; }; done
     ./build/telos ws verify --dir self
     # Compile and run test_sh_typecheck_all() == 0
     ```
     Expected: `0` diagnostics, all modules `< 85,000` B, `test_sh_typecheck_all() = 0`.

- [ ] **Step 4: Commit Task 2**
  ```bash
  cd /home/darkfell/dev/project_telos
  git add self/modules/telos_sh_typecheck_expr.telos self/modules/telos_sh_typecheck.telos
  git commit -m "feat(g2): typecheck extern/fn_ptr contracts and record fn_ptr behavioral coercions"
  ```

---

### Task 3: Z3 Call-Site Contracts, Consistency Guard & Behavioral Subtyping (`telos_sh_vc_ffi`)

**Files:**
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc_ffi.telos`
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json` (register `telos_sh_vc_ffi` between `telos_sh_vc_expr` and `telos_sh_vc`)
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc_arr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc_arr_ops.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc.telos`

**Interfaces:**
- Consumes: Task 1 & 2 (`IrExtern.{req,ens}`, `IrFnPtrSpec`, `IrFnPtrCoercion`, `vce::fn:eval_expr`, `vce::fn:flatten_and`, `aro::fn:*`, `arr::fn:*`, `smt::fn:*`).
- Produces:
  - `aro::fn:call_contract_meta(ws, e, cb_tid) -> CallContractMeta` (unifies `IrFn`, `IrExtern`, and `IrFnPtrSpec` contract ranges).
  - `vce::fn:eval_expr` section 7 enforces `requires`, havocs `mut_ref`/`mut_slice`, enforces non-null on contracted `call_indirect`, and assumes `ensures` (with `old(...)` framing) uniformly for `IrFn`, `IrExtern`, and contracted `IrFnPtrSpec`.
  - `vcf::fn:verify_ffi_consistency(ws, wc, timeout_ms, strict_overflow) -> void` (proves `SAT(requires && ensures)` for every contracted `IrExtern` and non-synthetic `IrFnPtrSpec`, emitting `diag_contract` on `unsat` and `diag_vc_timeout` on `unknown`).
  - `vcf::fn:verify_fn_ptr_coercions(ws, wc, timeout_ms, strict_overflow) -> void` (proves contravariant `requires` and covariant `ensures` for every recorded `IrFnPtrCoercion`, emitting `diag_contract` on failure).

- [ ] **Step 1: Add unified call-contract metadata lookup & lazy array scan (`telos_sh_vc_arr.telos` & `telos_sh_vc_arr_ops.telos`)**
  1. In `telos_sh_vc_arr_ops.telos` (`69,504` B):
     - Define `CallContractMeta` (`has_contract: i32`, `params_off: i32`, `params_len: i32`, `req_off: i32`, `req_len: i32`, `ens_off: i32`, `ens_len: i32`, `is_indirect: i32`).
     - Implement `call_contract_meta(ws, e, cb_tid) -> CallContractMeta`:
       - Direct `ex_call`/`ex_spawn` with `callee_is_extern == 0` -> populate from `ws.fns[e.callee_idx]`.
       - `ex_call` with `callee_is_extern == 1` -> populate from `ws.externs[e.callee_idx]`.
       - `ex_call_indirect` -> look up `cb_tid` (or `ws.exprs[e.a].type_id`), if `ty_fn_ptr` and `fixed_len > 0`, populate from `ws.fn_ptr_specs[fixed_len - 1]` with `is_indirect = 1`.
     - Add `contract_uses_arr(ws, req_off, req_len, ens_off, ens_len) -> i32` scanning `requires`/`ensures` clauses via `arr::fn:expr_needs_arr_model`.
  2. In `telos_sh_vc_arr.telos` (`54,700` B):
     - Extend `expr_needs_arr_model` so when scanning `ex_call` (`callee_is_extern == 1`) or `ex_call_indirect`, if the callee `IrExtern` or `IrFnPtrSpec` has `requires`/`ensures` clauses that use array/slice/quantifier ops, return `1`!
     - Keep all existing non-array `QF_BV` functions returning `0` so `(set-logic QF_BV)\n` is preserved byte-for-byte!

- [ ] **Step 2: Unify call-site contract enforcement in `telos_sh_vc_expr.telos`**
  *(Keep `telos_sh_vc_expr.telos` strictly `< 85,000` B — currently `83,617` B; use `aro::fn:call_contract_meta` so lines 421–589 shrink/stay ~83–84 KB or offload helper logic to `telos_sh_vc_arr_ops` if needed!)*
  1. Capture `cb_res` when evaluating `e.a` on `ex_call_indirect` (line 395).
  2. Call `cm = aro::fn:call_contract_meta(ws, e, cb_res.tid)`.
  3. On contracted `ex_call_indirect` (`cm.is_indirect != 0 && (cm.req_len > 0 || cm.ens_len > 0) && chk != 0`):
     - Check `(not (= cb_res.val_sp #x0000000000000000))` with `smt::fn:check_vc(..., diag_contract)`!
  4. Update **7a** (`requires` check) to use `cm.params_off`/`cm.params_len`/`cm.req_off`/`cm.req_len` whenever `cm.has_contract != 0` (keeping recursive `self-decreases` check gated on direct `IrFn` calls only).
  5. Update **7c** (`ensures` assume) to use `cm.params_off`/`cm.params_len`/`cm.ens_off`/`cm.ens_len` whenever `cm.has_contract != 0 && k != ex_spawn && vec_len(env.qvars) == 0`!
  6. Note: keep `mut_ref` & `mut_slice` havoc in **7b** running BEFORE **7c** for all calls (including `extern` and `call_indirect`) so `old(...)` in `extern`/`fn_ptr` `ensures` sees pre-call state while post-call references see post-havoc state!

- [ ] **Step 3: Create `self/modules/telos_sh_vc_ffi.telos` and wire into `telos_sh_vc.telos` & `telos.workspace.json`**
  1. Register `telos_sh_vc_ffi` right after `telos_sh_vc_expr` and before `telos_sh_vc` in `self/telos.workspace.json`.
  2. Implement `check_contract_sat(ws, wc, mod_idx, params_off, params_len, ret_tid, req_off, req_len, ens_off, ens_len, line, timeout_ms, strict_overflow) -> void`:
     - Builds a fresh `VcEnv` (setting `arr_enabled = 1` if `req`/`ens` uses array/quantifier ops).
     - Declares symbolic vars + arrays for `params_off..params_len`.
     - Assumes all `requires` clauses (`vce::fn:flatten_and` + `vce::fn:eval_expr` + `pc_push`).
     - Calls `arr::fn:arr_snapshot_entry(env)`.
     - Havocs all `mut_ref` & `mut_slice` params (via `smt::fn:havoc_slot` and `arr::fn:arr_havoc_slot`) so post-call mutation is satisfiable!
     - Declares fresh `result` (when `ret_tid` non-void).
     - Assumes all `ensures` clauses (`vce::fn:flatten_and` + `vce::fn:eval_expr` + `pc_push`).
     - Emits complete SMT-LIB query ending with `(check-sat)\n` and checks Z3 result via `par::fn:z3_check_sat_raw` / `z3_session`:
       - `unsat` -> `ir::fn:ws_add_diag(..., diag_stage_vc, diag_contract, line, 1)`
       - `unknown` -> `ir::fn:ws_add_diag(..., diag_stage_vc, diag_vc_timeout, line, 1)`
       - `sat` -> increment `vc_checks_passed`!
  3. Implement `verify_ffi_consistency(ws, wc, timeout_ms, strict_overflow)`:
     - Iterates all `ws.externs` (in topo module order) with `ens_len > 0` -> `check_contract_sat(...)`.
     - Iterates all `ws.fn_ptr_specs` with `is_synthetic == 0 && tc_checked != 0 && ens_len > 0` -> `check_contract_sat(...)`.
  4. Implement `verify_fn_ptr_coercions(ws, wc, timeout_ms, strict_overflow)`:
     - Iterates every `c` in `ws.fn_ptr_coercions`:
       - Resolves `src` contract `S` (from `src_tid.fixed_len`) and `dst` contract `D` (from `dst_tid.fixed_len`).
       - **Check 1 (Contravariant `requires`):** if `S.req_len > 0`, build fresh `VcEnv` with shared symbolic param values `v_0..v_{k-1}` (and shared arrays), bind under `D.params`, assume `D.requires`, clear/rebind the SAME `v_0..v_{k-1}` under `S.params`, and verify every `S.requires` clause (using goal Skolemization for top-level `forall` + `smt::fn:check_vc(..., diag_contract)`).
       - **Check 2 (Covariant `ensures`):** if `D.ens_len > 0`, build fresh `VcEnv` with shared pre-state `v_0..v_{k-1}`, bind `D.params` & assume `D.requires`, snapshot shared pre-state into `entry_vars`/`entry_arr_meta` under BOTH `S.params` and `D.params`, create shared post-havoc `v'_0..v'_{k-1}` for `mut_ref`/`mut_slice` params + shared `result`, bind `S.params` to `v'` + `result` & assume `S.ensures`, then bind `D.params` to `v'` + `result` and verify every `D.ensures` clause (with top-level `forall` Skolemization + `smt::fn:check_vc(..., diag_contract)`)!
  5. Wire `vcf::fn:verify_ffi_consistency` and `vcf::fn:verify_fn_ptr_coercions` into `verify_workspace_vcs_cached` in `telos_sh_vc.telos` (running cleanly right after function VCs, using the same `wc` proof-cache/session context!).

- [ ] **Step 4: Build `/tmp/telos_g2_t3` and smoke-test positive & negative FFI/callback proofs live**
  Run:
  ```bash
  cd /home/darkfell/dev/project_telos
  for f in self/modules/*.telos; do sz=$(wc -c < "$f"); test "$sz" -lt 85000 || { echo "TOO BIG: $f ($sz)"; exit 1; }; done
  ./build/telos ws verify --dir self
  ./build/telos ws build --dir self -O2 --emit-exe /tmp/telos_g2_t3 -L/usr/lib/llvm-18/lib -L/usr/lib/x86_64-linux-gnu -lLLVM-18 -lz3
  # Verify self/ with /tmp/telos_g2_t3 (confirm 100% QF_BV cache hits!) + smoke-test positive & negative extern/fn_ptr/consistency/subtyping modules
  rm -f /tmp/telos_g2_t3
  ```
  Expected: `0` diagnostics on `self/`, `100%` `QF_BV` proof-cache preservation, positive FFI/callback proofs PASS, contradictory `extern`/`fn_ptr` & weak `fn_addr` negative tests FAIL with `diag_contract`.

- [ ] **Step 5: Commit Task 3**
  ```bash
  cd /home/darkfell/dev/project_telos
  git add self/telos.workspace.json self/modules/telos_sh_vc_arr.telos self/modules/telos_sh_vc_arr_ops.telos self/modules/telos_sh_vc_expr.telos self/modules/telos_sh_vc_ffi.telos self/modules/telos_sh_vc.telos
  git commit -m "feat(g2): enforce extern/fn_ptr contracts, Z3 consistency guard, and behavioral subtyping"
  ```

---

### Task 4: Transitive TCB Assumption Auditing (`telos_sh_explain_tcb` & `telos_sh_explain`)

**Files:**
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_explain_tcb.telos`
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json` (register `telos_sh_explain_tcb` right before `telos_sh_explain`)
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_explain.telos`

**Interfaces:**
- Consumes: `ir::WorkspaceIr`, `IrExtern`, `IrFnPtrSpec`, `er::fn:render_expr_english`, `er::fn:render_expr_sexpr`, `json::fn:*`.
- Produces:
  - `tcb::TcbReport` struct (`direct_count`, `transitive_count`, `uncontracted_count`, `entries`, `pool`, `clauses`).
  - `tcb::fn:collect_fn_tcb(ws, root_fn_idx) -> TcbReport` (cycle-safe BFS over direct + transitive `ex_call`/`ex_spawn`/`ex_call_indirect`, deduplicated & deterministically sorted).
  - `tcb::fn:emit_tcb_json(ws, rep, out)` and `tcb::fn:emit_tcb_markdown(ws, rep, out)`.
  - `telos explain --json` & `ws explain --json` emit `tcb_direct_count`, `tcb_transitive_count`, `tcb_uncontracted_count`, `tcb_assumptions`; Markdown emits `### Trusted Computing Base (Unverified Assumptions)`.

- [ ] **Step 1: Create `self/modules/telos_sh_explain_tcb.telos` and register in `self/telos.workspace.json`**
  1. Define `TcbEntry` (`kind_id: i32` [0 = extern, 1 = fn_ptr], `symbol: StrSpan`, `c_name: StrSpan`, `mod_name: StrSpan`, `via_fn: StrSpan`, `is_direct: i32`, `has_contract: i32`, `eng_off: i32`, `eng_len: i32`, `sexp_off: i32`, `sexp_len: i32`) and `TcbReport`.
  2. Implement recursive expression & statement walker `scan_fn_tcb(ws, cur_fn_idx, is_direct, visited, queue, rep)` that:
     - On `ex_call` / `ex_spawn` with `callee_is_extern == 0`: if `!visited[callee_idx]`, mark visited and push `callee_idx` onto BFS queue.
     - On `ex_call` with `callee_is_extern == 1`: resolve `IrExtern` & its defining module name, render all `ensures` clauses via `er::fn:render_expr_english` & `er::fn:render_expr_sexpr`, and insert deduplicated `TcbEntry` (`kind_id = 0`).
     - On `ex_call_indirect`: extract symbol name (`ex_var` span if callee expr is a variable, else `"indirect_callback"`), resolve callee `ty_fn_ptr` `IrFnPtrSpec`, render any `ensures` clauses, and insert deduplicated `TcbEntry` (`kind_id = 1`).
  3. Sort `rep.entries` deterministically (`is_direct` desc, `has_contract` asc, `kind_id` asc, `symbol` lex asc, `via_fn` lex asc) and compute `direct_count`, `transitive_count`, `uncontracted_count`.
  4. Implement `emit_tcb_json` (emitting `"tcb_direct_count":...,"tcb_transitive_count":...,"tcb_uncontracted_count":...,"tcb_assumptions":[...]`) and `emit_tcb_markdown`.

- [ ] **Step 2: Wire `telos_sh_explain_tcb` into `telos_sh_explain.telos`**
  1. Import `(import "telos_sh_explain_tcb" (as "tcb"))`.
  2. In `emit_one_fn`, compute `let tcb_rep (struct "tcb::TcbReport") (call "tcb::fn:collect_fn_tcb" (var ws) (var fn_idx))`.
  3. In JSON branch (`as_markdown == 0`, line 342), emit `,` + `tcb::fn:emit_tcb_json(ws, borrow tcb_rep, out)`.
  4. In Markdown branch (`as_markdown != 0`), emit `tcb::fn:emit_tcb_markdown(ws, borrow tcb_rep, out)`.

- [ ] **Step 3: Build `/tmp/telos_g2_t4` and verify `ws explain --json` & Markdown TCB output**
  Run:
  ```bash
  cd /home/darkfell/dev/project_telos
  for f in self/modules/*.telos; do sz=$(wc -c < "$f"); test "$sz" -lt 85000 || { echo "TOO BIG: $f ($sz)"; exit 1; }; done
  ./build/telos ws verify --dir self
  ./build/telos ws build --dir self -O2 --emit-exe /tmp/telos_g2_t4 -L/usr/lib/llvm-18/lib -L/usr/lib/x86_64-linux-gnu -lLLVM-18 -lz3
  # Run /tmp/telos_g2_t4 explain --json and --markdown on a temp test module with pure fn, direct extern, transitive wrapper, contracted fn_ptr, and mutual recursion!
  rm -f /tmp/telos_g2_t4
  ```
  Expected: Valid JSON & Markdown output, exact direct/transitive/uncontracted counts, cycle-safe termination, all modules `< 85,000` B.

- [ ] **Step 4: Commit Task 4**
  ```bash
  cd /home/darkfell/dev/project_telos
  git add self/telos.workspace.json self/modules/telos_sh_explain_tcb.telos self/modules/telos_sh_explain.telos
  git commit -m "feat(g2): add direct and transitive TCB assumption auditing to telos explain"
  ```

---

### Task 5: G2.1–G2.4 Regression Suite, Stage-2 == Stage-3 Fixed Point, Bootstrap Refresh & Ecosystem Verification

**Files:**
- Modify: `/home/darkfell/dev/project_telos/tests/test_telos_self_host.sh`
- Refresh: `/home/darkfell/dev/project_telos/bootstrap/telos_stage0.ll.xz` & `.sha256`
- Install (atomic): `/home/darkfell/dev/project_telos/build/telos` & `/home/darkfell/.local/bin/telos`

**Interfaces:**
- Consumes: Tasks 1–4.
- Produces: Permanent automated G2.1–G2.4 suite inside `telos_self_host_fixed_point` CTest, refreshed fixed-point bootstrap seed, updated installed `telos` binary, and verified cross-workspace parity.

- [ ] **Step 1: Append `=== [G2] ===` regression & Dendron/HIPAA showcase suite to `tests/test_telos_self_host.sh`**
  Add 4 test groups (reusing paired `(stage, code)` diagnostic assertions & `rc > 0` crash guards):
  1. **G2.1 (Syntax, Round-Trip, Explain & Typechecking):**
     - Lossless `fmt --to json` ↔ `fmt --to sexpr` round-trip for contracted `extern`, named/contracted `fn_ptr`, and legacy unnamed `fn_ptr`.
     - 5 negative typechecker rejections (`stage="type", code="type_mismatch"`): `result` in `extern` `requires`, `old(...)` in `extern` `requires`, `old(result)` in `extern` `ensures`, `old(...)` in `fn_ptr` `requires`, non-bool `fn_ptr` `ensures`.
  2. **G2.2 (`extern` Contracts & Consistency Guard):**
     - Positive: HIPAA C-FFI `ext:redact_c` with `forall` + `old(...)` byte-framing proves caller's full redaction + frame preservation postcondition.
     - Negative 1: caller violates `extern` `requires` (`stage="vc", code="contract"`).
     - Negative 2: contradictory `extern` `ensures` (`result > 10 && result < 5`, and `0 == 1`) rejected by consistency guard (`stage="vc", code="contract"`), even when never called.
  3. **G2.3 (`fn_ptr` Callback Contracts & Z3 Behavioral Subtyping):**
     - Positive: Dendron-style `value_op_cb` / `host_expr_cb` + HIPAA redaction callback with non-null guard proves caller's buffer preservation; passing stronger `(fn_addr "fn:...")` passes behavioral subtyping.
     - Negative 1: `call_indirect` violates callback `requires` (`stage="vc", code="contract"`).
     - Negative 2: `call_indirect` on contracted `fn_ptr` without non-null proof (`fn_ptr_null`) fails (`stage="vc", code="contract"`).
     - Negative 3: weak `(fn_addr "fn:weak_impl")` missing `ensures` fails behavioral subtyping (`stage="vc", code="contract"`).
     - Negative 4: stricter `(fn_addr "fn:strict_req")` with stronger `requires` fails behavioral subtyping (`stage="vc", code="contract"`).
     - Negative 5: uncontracted `fn_ptr` parameter passed into contracted `fn_ptr` slot fails (`stage="vc", code="contract"`).
     - Negative 6: contradictory `fn_ptr` `ensures` fails consistency guard (`stage="vc", code="contract"`).
  4. **G2.4 (Direct & Transitive TCB Assumption Auditing):**
     - Pure Telos fn (`tcb_direct_count == 0`, `tcb_transitive_count == 0`, `tcb_assumptions == []`).
     - Direct contracted `extern` caller (`tcb_direct_count == 1`, `tcb_uncontracted_count == 0`, `has_contract == True`, English `ensures` non-empty).
     - Transitive wrapper calling mutually recursive helpers + opaque `extern` + contracted `fn_ptr` (`tcb_transitive_count >= 2`, `tcb_uncontracted_count == 1`, accurate `via_fn`, Markdown `### Trusted Computing Base` present).

- [ ] **Step 2: Commit G2 tests, run Stage-2 == Stage-3 fixed-point CTest, refresh bootstrap seed & install atomically**
  1. Commit `tests/test_telos_self_host.sh`.
  2. Enforce `< 85,000` B/module cap across all `self/modules/*.telos`.
  3. Build Stage-1 (`cmake --build build -j$(nproc)`) and run `ctest --test-dir build --output-on-failure` (`2/2` PASS — proves Stage-2 == Stage-3 bit-for-bit AND passes `[G1]` + `[G2]` on `telos_stage3`).
  4. Refresh `bootstrap/telos_stage0.ll.xz` (`xz -9e` from `build/self_host/stage3.ll`) and `bootstrap/telos_stage0.ll.xz.sha256` (`chmod 644`), verify `(cd bootstrap && sha256sum -c telos_stage0.ll.xz.sha256)`.
  5. Rebuild from refreshed Stage-0 seed (`cmake --build build -j$(nproc)`) and re-run `ctest --test-dir build --output-on-failure` (`2/2` PASS).
  6. Atomically install `build/telos` to `/home/darkfell/.local/bin/telos` and confirm `cmp -s build/telos /home/darkfell/.local/bin/telos`.
  7. Benchmark cold `/home/darkfell/dev/project_telos/build/telos ws verify --dir self --no-cache` (~25s, `0` failures).
  8. Verify all 5 sibling workspaces (`project_morphe/telos`, `project_morphekv/telos`, `project_morphekvg/telos`, `project_dendron/telos`, `project_lithos/telos`) -> `0` failures.
  9. Commit `bootstrap/telos_stage0.ll.xz` & `.sha256` (parent pushes after Task 5 review).

---

### Task 6: Prisma Studio Audit Dashboard TCB Integration & Live `:4174` Bridge Restart

**Files:**
- Modify: `/home/darkfell/dev/project_prisma/src/model/audit-summary.js`
- Modify: `/home/darkfell/dev/project_prisma/src/components/workspace-audit-panel.js`
- Modify: `/home/darkfell/dev/project_prisma/src/live/studio.js` (wire `'tcb'` filter if filter state validation exists there)
- Modify: `/home/darkfell/dev/project_prisma/demo/studio.html` (minimal CSS rules for `.audit-tcb-badge`, `.audit-tcb-pill`, `.audit-tcb-list` if styles live inline there)
- Test: `/home/darkfell/dev/project_prisma/tests/contract-audit.test.js`

**Interfaces:**
- Consumes: Task 4 & 5 (`telos ws explain --json` emitting `tcb_direct_count`, `tcb_transitive_count`, `tcb_uncontracted_count`, `tcb_assumptions`).
- Produces:
  - `summarizeWorkspaceAudit` adds `tcb_functions`, `tcb_total_assumptions`, `tcb_contracted_assumptions`, `tcb_uncontracted_assumptions` (backward-compatible default `0`).
  - `filterWorkspaceAuditFunctions` supports `filter: 'tcb'` (matches functions with `tcb_assumptions.length > 0`).
  - `renderWorkspaceAuditPanel` displays TCB summary pill, `TCB` filter chip, per-row `TCB: N` badge (amber when any uncontracted assumption, slate/info when all contracted), and expanded **Trusted Computing Base Assumptions** list (`direct` vs `via <via_fn>`, `extern (<c_name>)` vs `fn_ptr`, contracted/opaque badge, plain-English `ensures`).

- [ ] **Step 1: Write failing unit tests in `/home/darkfell/dev/project_prisma/tests/contract-audit.test.js`**
  Add tests verifying:
  - `summarizeWorkspaceAudit` aggregates `tcb_functions`, `tcb_total_assumptions`, `tcb_contracted_assumptions`, `tcb_uncontracted_assumptions` (and defaults to `0` on legacy payloads without TCB fields).
  - `filterWorkspaceAuditFunctions(..., { filter: 'tcb' })` returns only functions with `tcb_assumptions.length > 0`.
  - `renderWorkspaceAuditPanel` renders the TCB summary pill, `TCB` filter chip, amber vs info `TCB: N` row badges, and expanded assumption details (`ext:redact_c`, `via fn:helper`, `OPAQUE` vs `CONTRACTED`, English `ensures`, HTML-escaped).
  Run `cd /home/darkfell/dev/project_prisma && npm test` and verify the new tests FAIL before implementation.

- [ ] **Step 2: Implement TCB summary & rendering in `audit-summary.js`, `workspace-audit-panel.js`, and Studio styling**
  1. Update `summarizeWorkspaceAudit` in `src/model/audit-summary.js`.
  2. Update `VALID_FILTERS`, `filterWorkspaceAuditFunctions`, and `renderWorkspaceAuditPanel` in `src/components/workspace-audit-panel.js` (keeping semantic accessible markup, zero innerHTML XSS via `esc()`).
  3. Add matching minimal CSS tokens in `demo/studio.html` (or wherever audit panel CSS lives) and verify `src/live/studio.js` passes `'tcb'` filter clicks seamlessly.

- [ ] **Step 3: Run `npm test` and live integration check**
  Run:
  ```bash
  cd /home/darkfell/dev/project_prisma && npm test
  ```
  Expected: All existing 32 tests + all new G2 TCB tests PASS (`0` fail).
  Commit changes in `project_prisma`.

- [ ] **Step 4: Restart live `:4174` Prisma Studio bridge and verify live `/api/explain/workspace` TCB payload**
  - Restart the `:4174` `studio-bridge.mjs` daemon (leaving `:8080` and `:8090/:5558` untouched) pointing at the newly installed `/home/darkfell/dev/project_telos/build/telos`.
  - Smoke-test `GET http://127.0.0.1:4174/api/studio/health` (`200 OK`) and `POST http://127.0.0.1:4174/api/explain/workspace` confirming live `tcb_assumptions` & summary `tcb_functions` fields are returned cleanly!
