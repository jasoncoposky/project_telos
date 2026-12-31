# Track G1: Telos SMT Arrays (`QF_ABV` / `AUFBV`), Ghost `forall` & `old(...)` — Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add per-slice functional SSA SMT Array verification (`QF_ABV` / `AUFBV`), ghost bounded quantifiers `(forall (i i64) (range lo hi) <pred>)`, and pre-state references `(old <expr>)` to `project_telos` with zero slowdown on existing `QF_BV` VCs, and prove real HIPAA (`csv_find_token`, `redact_range`) and Morphe (`write_morphe_header`) buffer content invariants end-to-end.

**Architecture:** Introduce two ghost-only IR v10 expression kinds (`ex_forall = 83`, `ex_old = 84`) enforced exclusively in `requires`/`invariant`/`ensures` by `telos_sh_typecheck*` and erased at codegen. Isolate all SMT Array builders, subslice offset arithmetic, little-endian `slice_load`/`slice_store` byte chains, `str_z` literal byte arrays, `slice_copy` axioms, `if`/`else` array `ite` joins, and loop/call havocking in a new Z3-verified module `self/modules/telos_sh_vc_arr.telos`, with lazy logic escalation (`QF_BV` → `QF_ABV` → `AUFBV`) gated by `fn_needs_arr_model` so all 9,618 existing VCs retain their exact `QF_BV` performance.

**Architecture Diagram:**

```mermaid
graph TD
    subgraph "IR, Parsing, Typechecking & Tooling"
        IR["telos_sh_ir.telos\n(ex_forall=83, ex_old=84)"]
        PE["telos_sh_parser_expr.telos\n(parse forall & old)"]
        TC["telos_sh_typecheck*.telos\n(spec_mode & in_old ghost gates)"]
        FMT["telos_sh_fmt_{sexpr,json*}.telos\n(lossless round-trip)"]
        ER["telos_sh_explain_render.telos\n(English forall/old rendering)"]
        IR --> PE --> TC
        IR --> FMT
        IR --> ER
    end

    subgraph "SMT Verification Engine"
        SMT["telos_sh_vc_smt.telos\n(VcEnv ArrMeta/qvars/entry snapshot\n+ lazy QF_BV/QF_ABV/AUFBV)"]
        ARR["telos_sh_vc_arr.telos (NEW)\n(select/store/load/store_le/zero/\nsubslice/str_z/copy/ite/havoc)"]
        VCE["telos_sh_vc_expr.telos\n(ex_var qvars+old, slice_index/load,\nforall, old, call mut_slice)"]
        VC["telos_sh_vc.telos\n(slice_set/store/copy, if-join,\nwhile-havoc, entry snapshot)"]
        SMT --> ARR --> VCE --> VC
    end
```

**Tech Stack:** Telos IR v10 (self-hosted, Z3 4.8.12 + LLVM 18), Bash/Python self-host test suite (`tests/test_telos_self_host.sh`), CTest.

## Global Constraints

- Every module in `/home/darkfell/dev/project_telos/self/modules/*.telos` MUST remain strictly `< 85,000` bytes.
- Every commit touching `self/modules/*.telos` MUST pass `/home/darkfell/dev/project_telos/build/telos ws verify --dir /home/darkfell/dev/project_telos/self` with `0` diagnostics.
- `telos_sh_parser_expr.telos` is currently `84,211` B — if adding `forall`/`old` would push it `>= 84,500` B, cleanly extract `parse_type` into a dedicated `self/modules/telos_sh_parser_ty.telos` registered right before `telos_sh_parser_expr` in `self/telos.workspace.json` so both stay well under 85 KB.
- Existing functions without array/ghost predicates MUST remain `(set-logic QF_BV)` with zero runtime/codegen changes and zero regression on `self/` verification time (~20–25s cold).
- Final delivery MUST pass Stage-2 == Stage-3 bit-for-bit fixed-point CTest (`2/2` PASS), refresh `bootstrap/telos_stage0.ll.xz` + `.sha256`, install `build/telos` + `~/.local/bin/telos`, and keep all sibling workspaces + `project_prisma` (32/32) green.
- Do NOT stop or disturb healthy background daemons (`studio-bridge :4174`, `lithos_server :8080`, `morphe_cdc_relay :8090/:5558`).

---

### Task 1: IR Constants, Parser, S-Expr/JSON Formatters & English `explain` Rendering for `forall` and `old`

**Files:**
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_ir.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_parser_expr.telos` (and if needed to keep `< 84,500` B: create `self/modules/telos_sh_parser_ty.telos` + register in `self/telos.workspace.json`)
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_fmt_sexpr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_fmt_json_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_fmt_json.telos` (check if expression emitter is in `fmt_json_emit.telos` or `fmt_json.telos`!)
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_explain_render.telos`

**Interfaces:**
- Produces:
  - `ir::fn:ex_forall() -> i32` (`83`), `ir::fn:ex_old() -> i32` (`84`)
  - Parser support for `(forall (<ident> i64) (range <lo> <hi>) <pred>)` and `(old <expr>)`
  - Lossless S-expr ↔ JSON round-trip (`{"kind":"forall","var":"...","lo":...,"hi":...,"body":...}`, `{"kind":"old","expr":...}`)
  - English `explain` rendering: `for all <var> in [<lo>, <hi>): <body>` and `old(<expr>)`

- [ ] **Step 1: Add `fn:ex_forall` (83) and `fn:ex_old` (84) to `telos_sh_ir.telos`**

```lisp
  (fn "fn:ex_forall" (name "ex_forall") (export_c false) (vis public) (params) (ret i32) (effects) (body (ret (i32 83))))
  (fn "fn:ex_old" (name "ex_old") (export_c false) (vis public) (params) (ret i32) (effects) (body (ret (i32 84))))
```

- [ ] **Step 2: Parse `(forall (<var> i64) (range <lo> <hi>) <pred>)` and `(old <expr>)` in `telos_sh_parser_expr.telos`**

Check `wc -c self/modules/telos_sh_parser_expr.telos` (currently 84,211 B). If adding both forms pushes it above `84,500` B, cleanly extract `parse_type` (+ its small helpers) into `self/modules/telos_sh_parser_ty.telos` registered right before `telos_sh_parser_expr` in `self/telos.workspace.json` so both files sit comfortably below `70 KB`.
- `forall`: expect `(` + ident `var_name` + ident `"i64"` + `)` + `(` + ident `"range"` + `lo = parse_expr` + `hi = parse_expr` + `)` + `pred = parse_expr` + `)`. Construct `IrExpr` with `kind = ex_forall`, `span = intern(var_name)`, `a = lo`, `b = hi`, `c = pred`.
- `old`: parse `inner = parse_expr` + `)`. Construct `IrExpr` with `kind = ex_old`, `a = inner`.

- [ ] **Step 3: Add round-trip formatting in `telos_sh_fmt_sexpr.telos`, `telos_sh_fmt_json_expr.telos`, `telos_sh_fmt_json_emit.telos` (wherever JSON expr emission lives), and English rendering in `telos_sh_explain_render.telos`**

- S-expr emit: `(forall (<var> i64) (range <lo> <hi>) <pred>)` and `(old <inner>)`.
- JSON emit & parse: `{"kind":"forall","var":"<var>","lo":<lo>,"hi":<hi>,"body":<pred>}` and `{"kind":"old","expr":<inner>}`.
- `telos_sh_explain_render.telos`: `render_expr_english` renders `for all <var> in [<lo>, <hi>): <pred>` and `old(<inner>)`; `render_expr_sexpr` delegates/handles `ex_forall` and `ex_old`.

- [ ] **Step 4: Verify compilation, module sizes & `fmt` round-trip**

Run:
```bash
cd /home/darkfell/dev/project_telos
for f in self/modules/*.telos; do sz=$(wc -c < "$f"); test "$sz" -lt 85000 || { echo "TOO BIG: $f ($sz)"; exit 1; }; done
./build/telos ws verify --dir self
./build/telos ws build --dir self -O2 --emit-exe /tmp/telos_g1_t1 -L/usr/lib/llvm-18/lib -L/usr/lib/x86_64-linux-gnu -lLLVM-18 -lz3
# Round-trip S-expr -> JSON -> S-expr on a sample module using forall & old
printf '(module "m" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (s (mut_slice u8)) (n i64)) (ret void) (effects read_mem write_mem) (requires (gte (var n) (i64 0)) (lte (var n) (slice_len (var s)))) (ensures (forall (i i64) (range (i64 0) (var n)) (eq (slice_index (var s) (var i)) (old (slice_index (var s) (var i)))))) (body (ret))))\n' \
  | /tmp/telos_g1_t1 fmt --input - --to json \
  | /tmp/telos_g1_t1 fmt --input - --to sexpr
rm -f /tmp/telos_g1_t1
```
Expected: Clean `0` diagnostics, exact lossless `forall`/`old` round-trip, all modules `< 85,000` B.

- [ ] **Step 5: Commit Task 1**

```bash
cd /home/darkfell/dev/project_telos
git add self/telos.workspace.json self/modules/
git commit -m "feat(ir,parser,fmt,explain): add ghost forall and old expression syntax"
```

---

### Task 2: Strict Ghost-Only Typechecking for `forall` and `old` (`telos_sh_typecheck_expr.telos` & `telos_sh_typecheck.telos`)

**Files:**
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_typecheck_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_typecheck.telos`

**Interfaces:**
- Consumes: Task 1 (`ir::fn:ex_forall`, `ir::fn:ex_old`)
- Produces:
  - `TcCtx.spec_mode` (`0` = body, `1` = `requires`/`invariant`, `2` = `ensures`) and `TcCtx.in_old` (`0` / `1`)
  - Strict ghost-only typechecking + `type_id` population on `ex_forall` (`prim_bool`) and `ex_old` (`type_id(inner)`)

- [ ] **Step 1: Extend `TcCtx` and `check_bool_expr_range` in `telos_sh_typecheck_expr.telos` & `telos_sh_typecheck.telos`**

- Add `(field spec_mode i32)` and `(field in_old i32)` to `TcCtx` (initialized to `0`, `0`).
- In `telos_sh_typecheck.telos`, set `ctx.spec_mode = 1` around `requires` and `while` `invariant` checks, `ctx.spec_mode = 2` around `ensures` checks, and always restore `ctx.spec_mode = 0` afterward!
- In `telos_sh_typecheck_expr.telos` `check_expr`:
  - **`ex_var`:** If `ctx.in_old != 0` and `ws_span_eq(ws, e.span, ctx.result_sp)` (and no inner `forall` variable shadows `"result"` — actually disallow `"result"` inside `old`), emit `tc_err` (`diag_type_mismatch`, `"old(...) cannot reference result"`).
  - **`ex_forall`:**
    - If `ctx.spec_mode == 0`: emit `tc_err` (`diag_type_mismatch`) and return `-1`.
    - Check `lo` (`e.a`) and `hi` (`e.b`) both have kind `ty_i64`.
    - Save `vec_len(scope)`, push `(e.span, prim_i64)` onto `scope`, check `pred` (`e.c`) has kind `ty_bool`, `vec_truncate(scope, saved_len)`.
    - Set `expr.type_id = prim_bool` and return `prim_bool`.
  - **`ex_old`:**
    - If `ctx.spec_mode != 2` or `ctx.in_old != 0`: emit `tc_err` (`diag_type_mismatch`) and return `-1`.
    - Set `ctx.in_old = 1`, `inner_tid = check_expr(e.a)`, restore `ctx.in_old = 0`.
    - Set `expr.type_id = inner_tid` and return `inner_tid`.

- [ ] **Step 2: Verify positive & negative typechecking cases**

Build `/tmp/telos_g1_t2`, verify `self/` (`0` diagnostics), and run smoke tests checking:
- Valid `forall` in `requires`/`invariant`/`ensures` and valid `old` in `ensures` pass typecheck (and pass `telos explain --json` rendering `"for all i in [0, n): ..."` and `"old(...)"`).
- Invalid `forall` in `body`, `old` in `body`, `old` in `requires`, `old` in `invariant`, `old(old(x))`, `old(result)`, and non-`i64` `range` bounds are ALL rejected by the typechecker!
Clean up `/tmp/telos_g1_t2`.

- [ ] **Step 3: Commit Task 2**

```bash
cd /home/darkfell/dev/project_telos
git add self/modules/telos_sh_typecheck_expr.telos self/modules/telos_sh_typecheck.telos
git commit -m "feat(typecheck): enforce ghost-only forall and old contract rules"
```

---

### Task 3: Core Per-Slice SSA SMT Array Engine (`telos_sh_vc_arr.telos` & `VcEnv` Extensions)

**Files:**
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc_arr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc_smt.telos` (minimal `< 1 KB` delta: `ArrMeta` struct, `VcEnv` fields `arr_meta`, `qvars`, `entry_vars`, `entry_arr_meta`, `arr_enabled`, `has_arrays`, `has_quants`, `in_old_eval`, `ExprRes` fields `arr_sp`, `arr_bits`, `arr_off_sp`, and lazy logic header in `check_vc` & `check_pc_sat`)
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json` (register `telos_sh_vc_arr` directly after `telos_sh_vc_smt`, before `telos_sh_vc_expr`)

**Interfaces:**
- Consumes: `telos_sh_vc_smt` (`VcEnv`, `SsaVar`, `ArrMeta`, `ExprRes`, `push_ebuf`, `w2`, `bv_lit`, `decl_const`, `pc_add`)
- Produces (`telos_sh_vc_arr` public API consumed by Task 4):
  - `fn:arr_elem_bits(ws, tid) -> i32` (`8 | 16 | 32 | 64` for array-tracked slice/mut_slice/stack_buf, else `0`)
  - `fn:fn_needs_arr_model(ws, mod_idx, fn_idx) -> i32` (fast scan: returns `1` iff function's `requires`/`ensures`/loop `invariants` or called callees' contracts use `ex_forall`, `ex_old`, `ex_slice_index`, or `ex_slice_load`; returns `0` for all pure-bounds/scalar functions so existing 9,618 VCs stay `QF_BV`!)
  - `fn:arr_decl_const(env, bits) -> i32` (emits `(declare-const a<id> (Array (_ BitVec 64) (_ BitVec W)))`, sets `env.has_arrays = 1`)
  - `fn:arr_sym_sp(env, arr_ver) -> StrSpan` (`a<arr_ver>`)
  - `fn:arr_eff_idx(env, off_sp, idx_sp) -> StrSpan` (`idx_sp` or `(bvadd off_sp idx_sp)`)
  - `fn:arr_select_elem(env, arr_sp, bits, off_sp, idx_sp, elem_kind) -> StrSpan`
  - `fn:arr_store_elem(env, slot, idx_sp, val_sp, elem_kind) -> void` (updates `arr_meta[slot].arr_ver` to fresh `a<new>` constrained to `(store ...)`)
  - `fn:arr_load_le(env, arr_sp, off_sp, idx_sp, width_bytes) -> StrSpan` (little-endian `u16`/`u32`/`u64`/`i32`/`i64` `concat` of byte selects)
  - `fn:arr_store_le(env, slot, idx_sp, val_sp, width_bytes) -> void` (chained little-endian byte `store`s via `(_ extract hi lo)`)
  - `fn:arr_make_zero(env, bits) -> StrSpan` (`((as const (Array (_ BitVec 64) (_ BitVec W))) #x00...)`)
  - `fn:arr_make_str_lit(ws, env, str_span) -> StrSpan` (exact byte array for short `str_z` literals `<= 64` B)
  - `fn:arr_copy(env, dst_slot, doff_sp, src_arr_sp, src_off_sp, soff_sp, len_res) -> void` (unrolled for const `len <= 8`; quantified copy+frame axiom setting `has_quants = 1` otherwise)
  - `fn:arr_havoc_slot(env, slot) -> void` (assigns fresh `arr_ver` to slot and its root `alias_slot` if any)
  - `fn:arr_merge_if(env, cond_sp, base_arrs, then_arrs, else_arrs) -> void` (emits `(= a<join> (ite cond a<then> a<else>))` for every slot whose `arr_ver` diverged across branches)
  - `fn:arr_snapshot_entry(env) -> void` (copies `env.vars` -> `env.entry_vars` and `env.arr_meta` -> `env.entry_arr_meta`)
  - `fn:arr_lookup_qvar(ws, env, name_sp) -> i32` (reverse scan of `env.qvars` for `forall`-bound variables)
  - `fn:arr_emit_forall(env, q_id, lo_sp, hi_sp, body_sp) -> StrSpan` (`(forall ((q<id> (_ BitVec 64))) (=> (and (bvsge q<id> lo) (bvslt q<id> hi)) body))`, sets `has_quants = 1`)

- [ ] **Step 1: Extend `telos_sh_vc_smt.telos` minimally & update lazy logic header**

- Add `ArrMeta`, extend `VcEnv` and `ExprRes` (update every `struct_init "VcEnv"` / `struct_init "ExprRes"` across `telos_sh_vc_smt.telos` and `telos_sh_vc_expr.telos` — keep `arr_meta` always pushed in lockstep inside `var_push` / `var_trunc`!).
- Update `check_vc` (line 884) and `check_pc_sat` (line 940) to call a small helper `push_logic_hdr(env, smt)`:
  - `has_quants != 0` → `(set-logic AUFBV)\n`
  - `has_arrays != 0` → `(set-logic QF_ABV)\n`
  - else → `(set-logic QF_BV)\n`
- Verify `wc -c self/modules/telos_sh_vc_smt.telos` stays strictly `< 85,000` B!

- [ ] **Step 2: Create `self/modules/telos_sh_vc_arr.telos` & register in `self/telos.workspace.json`**

Implement all 16 public array/quantifier SMT builders listed above, with complete Z3 loop invariants and `decreases` measures and strict bounds guards.

- [ ] **Step 3: Verify `self/` builds & passes Z3 with `0` diagnostics**

Run:
```bash
cd /home/darkfell/dev/project_telos
for f in self/modules/*.telos; do sz=$(wc -c < "$f"); test "$sz" -lt 85000 || { echo "TOO BIG: $f ($sz)"; exit 1; }; done
./build/telos ws verify --dir self
```
Expected: `0` diagnostics, all modules `< 85,000` B, existing `QF_BV` VCs unaffected.

- [ ] **Step 4: Commit Task 3**

```bash
cd /home/darkfell/dev/project_telos
git add self/telos.workspace.json self/modules/telos_sh_vc_smt.telos self/modules/telos_sh_vc_arr.telos self/modules/telos_sh_vc_expr.telos
git commit -m "feat(vc): add per-slice SSA SMT array module (telos_sh_vc_arr) and lazy QF_ABV/AUFBV logic"
```

---

### Task 4: Wire SMT Arrays, `forall`, `old`, Loops & Interprocedural Calls into `telos_sh_vc_expr.telos` and `telos_sh_vc.telos`

**Files:**
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc.telos`

**Interfaces:**
- Consumes: Task 3 (`telos_sh_vc_arr`, `VcEnv.arr_meta`, `qvars`, `entry_vars`, `entry_arr_meta`, `in_old_eval`)
- Produces: Complete end-to-end Z3 verification of slice/buffer content invariants across `slice_index`, `slice_set`, `slice_load`, `slice_store`, `stack_buf_zero`, `subslice`, `strz_as_slice`, `slice_copy`, `forall`, `old`, `if`/`else`, `while`, and `call` with `mut_slice`.

- [ ] **Step 1: Wire expression evaluation in `telos_sh_vc_expr.telos`**

Import `(import "telos_sh_vc_arr" (as "arr"))` and update `eval_expr`:
1. **`ex_var`:**
   - First check `arr::fn:arr_lookup_qvar(ws, env, e.span)`: if found (`q_id >= 0`), return `ExprRes` with `val_sp = "q<q_id>"`, `tid = ty_i64`.
   - Next, if `env.in_old_eval != 0`, look up in `env.entry_vars` & `env.entry_arr_meta`; else look up in `env.vars` & `env.arr_meta` (propagating `arr_sp`, `arr_bits`, `arr_off_sp` onto `ExprRes`!).
2. **`ex_buf_as_slice` / `ex_buf_as_mut_slice` / `ex_ref` / `ex_mut_ref` / `ex_deref`:** Preserve `arr_sp`, `arr_bits`, `arr_off_sp` from inner expression so `(buf_as_slice buf)` and `(buf_as_mut_slice buf)` share `buf`'s array!
3. **`ex_stack_buf_zero`:** When `env.arr_enabled != 0` and `arr_elem_bits > 0`, initialize `arr_sp = arr::fn:arr_make_zero(env, bits)`.
4. **`ex_strz_as_slice`:** When `env.arr_enabled != 0` and inner is `ex_str_z` with `len <= 64`, populate `arr_sp = arr::fn:arr_make_str_lit(ws, env, ae.span)`, `arr_bits = 8`.
5. **`ex_subslice`:** Propagate `sr.arr_sp`, `sr.arr_bits`, and `arr_off_sp = arr::fn:arr_eff_idx(env, sr.arr_off_sp, or_r.val_sp)`.
6. **`ex_slice_index`:** When `env.arr_enabled != 0` and `sr.arr_sp` non-empty and `sr.arr_bits > 0`, return `arr::fn:arr_select_elem(...)` instead of `fresh_res`.
7. **`ex_slice_load`:** When `env.arr_enabled != 0` and `sr.arr_sp` non-empty and `sr.arr_bits == 8`, return `arr::fn:arr_load_le(...)` (with width = `e.i64_val / 2`) instead of `fresh_res`.
8. **`ex_forall`:** Evaluate `lo` and `hi` (`chk = 0`), allocate fresh `q_id`, push `(e.span, ty_i64, q_id)` onto `env.qvars`, evaluate `body` (`e.c`, `chk = 0`), pop `env.qvars`, return `arr::fn:arr_emit_forall(...)`.
9. **`ex_old`:** Save `prev_old = env.in_old_eval`, set `env.in_old_eval = 1`, evaluate `e.a` (`chk = 0`), restore `env.in_old_eval = prev_old`, return result.
10. **`ex_call` (interprocedural `mut_slice` / `mut_ref` soundness):**
    - Before havocing, capture pre-call `arr_ver` for each argument matching a `mut_slice` or `mut_ref` parameter so callee's `(ensures ...)` can evaluate `(old ...)` against the pre-call array!
    - After checking callee `requires`, havoc every argument variable passed to a `mut_slice` or `mut_ref`-of-array parameter (`arr::fn:arr_havoc_slot`), then bind callee params to post-call arrays (and temporary call-entry snapshot for `(old ...)`) while assuming callee `ensures`!

- [ ] **Step 2: Wire statements, control flow & entry snapshots in `telos_sh_vc.telos`**

Import `(import "telos_sh_vc_arr" (as "arr"))` and update `verify_fn` & `verify_block`:
1. **Function entry (`verify_fn`):**
   - Set `env.arr_enabled = arr::fn:fn_needs_arr_model(ws, mod_idx, fn_idx)`.
   - When `env.arr_enabled != 0`, for each array-tracked parameter, assign `arr_meta[slot] = (arr_decl_const(env, bits), bits, empty)`.
   - Right after assuming `(requires ...)`, call `arr::fn:arr_snapshot_entry(env)`!
2. **`st_let`:** Propagate `vr.arr_sp` / `vr.arr_bits` / `vr.arr_off_sp` (and `alias_slot` when binding a slice/subslice/ref to an existing var!) into the new `SsaVar`'s `arr_meta`.
3. **`st_slice_set` & `st_slice_store`:** After bounds check, when `env.arr_enabled != 0`, call `arr::fn:arr_store_elem` / `arr::fn:arr_store_le` on the target slot (and mirror onto root `alias_slot` if aliased!).
4. **`st_slice_copy`:** After `check_slice_copy_oob`, when `env.arr_enabled != 0`, resolve `dst` slot and call `arr::fn:arr_copy(...)`.
5. **`st_if`:** Snapshot `arr_meta` before branches, after `then`, and after `else`; call `arr::fn:arr_merge_if(env, cond_sp, base_arrs, then_arrs, else_arrs)` so mutated arrays join via `(ite ...)`.
6. **`st_while`:** Collect every slice/stack_buf variable modified in the loop body (via `st_slice_set`, `st_slice_store`, `st_slice_copy`, or `mut_slice`/`mut_ref` call arg, walking `alias_slot` to root) and call `arr::fn:arr_havoc_slot` before verifying the loop body and after the loop exits!

- [ ] **Step 3: Build `/tmp/telos_g1_t4` and verify HIPAA `csv_find_token` + `redact_range` + Morphe header proofs live**

Run:
```bash
cd /home/darkfell/dev/project_telos
for f in self/modules/*.telos; do sz=$(wc -c < "$f"); test "$sz" -lt 85000 || { echo "TOO BIG: $f ($sz)"; exit 1; }; done
./build/telos ws verify --dir self
./build/telos ws build --dir self -O2 --emit-exe /tmp/telos_g1_t4 -L/usr/lib/llvm-18/lib -L/usr/lib/x86_64-linux-gnu -lLLVM-18 -lz3
# Smoke-test a redact_range + write_morphe_header + csv_find_token temp module with /tmp/telos_g1_t4 verify!
```
Verify positive proofs PASS and negative broken mutations FAIL with `vc` counterexamples! Clean up `/tmp/telos_g1_t4`.

- [ ] **Step 4: Commit Task 4**

```bash
cd /home/darkfell/dev/project_telos
git add self/modules/telos_sh_vc_expr.telos self/modules/telos_sh_vc.telos self/modules/telos_sh_vc_arr.telos
git commit -m "feat(vc): wire SMT array content tracking, forall/old, loop havoc, and interprocedural mut_slice proofs"
```

---

### Task 5: Comprehensive G1 Regression Suite & HIPAA/Morphe Proof Showcases (`tests/test_telos_self_host.sh`)

**Files:**
- Modify: `/home/darkfell/dev/project_telos/tests/test_telos_self_host.sh`

**Interfaces:**
- Consumes: Tasks 1–4
- Produces: Permanent automated G1.1–G1.3 regression & proof-showcase suite executed inside `telos_self_host_fixed_point` CTest against `telos_stage3`.

- [ ] **Step 1: Append G1.1, G1.2, and G1.3 test sections to `tests/test_telos_self_host.sh`**

1. **G1.1 — Ghost syntax, typechecking & format/explain round-trip:**
   - `forall` & `old` lossless round-trip via `fmt --to json` ↔ `fmt --to sexpr`.
   - `ws explain --json` renders `"for all i in [0, n): ..."` and `"old(...)"`.
   - Negative typechecker rejections: `forall` in body, `old` in body, `old` in `requires`, `old` in `invariant`, `old(old(x))`, `old(result)`.
2. **G1.2 — Quantifier-free `QF_ABV` array proofs (positive & negative):**
   - `slice_set` → `slice_index`, `slice_store_u32_le` → `slice_load_u32_le` (and `u16`/`u64`), `stack_buf_zero` all-zeros, `subslice` offset view, `strz_as_slice` literal bytes, `if`/`else` array `ite` merge.
   - Negative tests: wrong byte value fails VC; post-loop array claim without loop invariant fails VC (proving loop havoc is sound!).
3. **G1.3 — Quantified `AUFBV` + `old(...)` showcase kernels (positive & negative):**
   - **HIPAA `csv_find_token`:** Proves exact byte match `(forall (j i64) (range (i64 0) (slice_len (var tok))) (eq (slice_index (var hay) (add (var result) (var j))) (slice_index (var tok) (var j))))` + left/right comma-or-boundary check; negative version removing the left-boundary check fails Z3!
   - **HIPAA `redact_range`:** Proves `[off, off + n)` is all zeros AND `[0, off)` and `[off + n, len)` match `(old (slice_index (var buf) (var i)))`; negative version off-by-one fails Z3!
   - **Morphe `write_morphe_header`:** Proves `"MRPH"` magic + little-endian `u32` version + `u16` flags read back identically via `slice_load_u32_le` / `slice_load_u16_le` / `slice_index`.
   - **Interprocedural `mut_slice` call:** Caller calls `redact_range` and proves combined postcondition on caller buffer using callee's `ensures (forall ...)` + `old(...)`.
   - **`slice_copy`:** Proves copied bytes match `src` and untouched bytes match `old(dst)`.

- [ ] **Step 2: Commit Task 5**

```bash
cd /home/darkfell/dev/project_telos
git add tests/test_telos_self_host.sh
git commit -m "test(g1): add QF_ABV/AUFBV SMT array, forall/old, HIPAA csv/redact, and Morphe header proof tests"
```

---

### Task 6: Stage-2 == Stage-3 Fixed Point, Bootstrap Refresh, Install & Full Ecosystem Verification

**Files:**
- Refresh: `/home/darkfell/dev/project_telos/bootstrap/telos_stage0.ll.xz` & `.sha256`
- Install: `/home/darkfell/dev/project_telos/build/telos` & `/home/darkfell/.local/bin/telos`

- [ ] **Step 1: Enforce `< 85,000` B/module cap & run full Stage-2 == Stage-3 fixed-point CTest**

```bash
cd /home/darkfell/dev/project_telos
for f in self/modules/*.telos; do sz=$(wc -c < "$f"); test "$sz" -lt 85000 || { echo "TOO BIG: $f ($sz)"; exit 1; }; done
ctest --test-dir build --output-on-failure
```
Expected: `2/2` PASS (`telos_self_host_fixed_point` proves Stage-2 == Stage-3 bit-for-bit AND passes all G1.1–G1.3 showcase proofs!).

- [ ] **Step 2: Refresh `bootstrap/telos_stage0.ll.xz` + `.sha256`, install `build/telos` + `~/.local/bin/telos`, and verify cold `self/` verify speed + ecosystem workspaces**

- Generate refreshed `bootstrap/telos_stage0.ll.xz` (`xz -9e`) + `.sha256`, verify `(cd bootstrap && sha256sum -c telos_stage0.ll.xz.sha256)`.
- Atomically install Stage-3 binary to `/home/darkfell/dev/project_telos/build/telos` and `/home/darkfell/.local/bin/telos`.
- Re-run `ctest --test-dir build --output-on-failure` from refreshed Stage-0 seed (`2/2` PASS).
- Benchmark cold `telos ws verify --dir self --no-cache` to confirm zero `QF_BV` performance regression (~20–25s).
- Verify sibling workspaces (`project_morphe/telos`, `project_morphekv/telos`, `project_morphekvg/telos`, `project_dendron/telos`, `project_lithos/telos`) via `telos ws verify` and run `cd /home/darkfell/dev/project_prisma && npm test` (**32/32 PASS**).

- [ ] **Step 3: Commit & push `project_telos`**

```bash
cd /home/darkfell/dev/project_telos
git add bootstrap/telos_stage0.ll.xz bootstrap/telos_stage0.ll.xz.sha256
git commit -m "build(bootstrap): refresh Stage-0 seed for Track G1 SMT arrays (QF_ABV/AUFBV)"
git push origin main
```
