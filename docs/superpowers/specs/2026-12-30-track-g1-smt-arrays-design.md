# Track G1 Design Spec: Telos SMT Arrays (`QF_ABV` / `AUFBV`), Ghost `forall` & `old(...)` for Slice & Buffer Content Invariants

**Date:** 2026-12-30  
**Repository:** `project_telos` (automatically inherited by `project_morphe`, `project_morphekv`, `project_morphekvg`, `project_dendron`, `project_lithos`, and `project_telos/self`)  
**Status:** Approved Design — Ready for Spec Review

---

## 1. Problem Statement & Motivation

Today, Telos's Z3 verification engine (`telos_sh_vc*.telos`) proves memory bounds (`0 <= i < slice_len(s)`), borrow/aliasing safety, effect containment, constant-time secret flow, loop termination, lock-order deadlock freedom, and scalar contracts (`QF_BV`). However, every `slice_index` and `slice_load` returns a fresh unconstrained symbolic bitvector (`smt::fn:fresh_res`), and `slice_set` / `slice_store` / `slice_copy` / `stack_buf_zero` do not update any content model.

As a result, Z3 cannot yet prove *what bytes or elements live inside a slice or buffer* — blocking mathematical proofs of:
- **HIPAA `csv_find_token` / `csv_contains`:** proving exact comma/start/end-bounded byte equality so `"fake_hipaa_clinicians"` can never spoof `"hipaa_clinicians"`.
- **HIPAA PHI Redaction Lenses:** proving every byte in `[off, off + n)` is zeroed AND every byte outside `[off, off + n)` equals its pre-call value (`old(...)`).
- **Morphe / Dendron Wire & B-Tree Framing:** proving little-endian header writes (`slice_store`) read back identically via `slice_load` / `slice_index` and proving sortedness invariants across slice elements.

Because `project_telos` compiles and verifies every layer above it (`project_morphe`, `project_morphekv`, `project_morphekvg`, `project_dendron`, `project_lithos`, and `project_telos/self`), adding per-slice SMT arrays + ghost `forall` and `old(...)` directly in `project_telos` translates to the entire stack at once.

---

## 2. Goals & Non-Goals

### Goals
- Add two backward-compatible IR v10 ghost expression forms:
  - `(forall (<var> i64) (range <lo> <hi>) <pred>)` (`ex_forall = 83`) in `requires`, `invariant`, and `ensures`.
  - `(old <expr>)` (`ex_old = 84`) in `ensures`.
- Enforce strict ghost-only typechecking (`forall`/`old` rejected in executable bodies, zero codegen/runtime overhead) and full round-trip support in parser, `fmt` (S-expr & JSON), and English `explain` rendering.
- Implement a dedicated, Z3-verified SMT Array module `self/modules/telos_sh_vc_arr.telos` modeling per-slice/stack-buffer contents via SMT-LIB2 Arrays `(Array (_ BitVec 64) (_ BitVec W))` (`W ∈ {8, 16, 32, 64}`), leveraging Telos's exclusive-mutable-borrow guarantee for sound per-slice array separation.
- Support `slice_index`, `slice_set`, little-endian `slice_load`/`slice_store`, `stack_buf_zero`, zero-copy `subslice` offsets, short `str_z`/`strz_as_slice` literal byte arrays (`<= 64` B), `slice_copy` (unrolled for constant `len <= 8`, quantified copy+frame axiom otherwise), `if`/`else` array `ite` merges, sound `while`-loop array havocking, and interprocedural `mut_slice` call havocking + `(ensures ...)` assumption.
- Preserve **zero slowdown** on existing pure-scalar functions via lazy SMT logic escalation (`QF_BV` → `QF_ABV` → `AUFBV`).
- Prove end-to-end showcase kernels (HIPAA `csv_find_token`, HIPAA `redact_range`, Morphe `write_morphe_header`) in Z3, maintain Stage-2 == Stage-3 bit-for-bit fixed point, keep every `self/modules/*.telos` strictly `< 85,000` bytes, refresh `bootstrap/telos_stage0.ll.xz` + `.sha256`, and keep all 8 ecosystem workspaces + `project_prisma` (32/32) green.

### Non-Goals
- Modeling arbitrary raw C pointers (`str_z` mutable aliasing or FFI pointer arithmetic) via a global flat heap array.
- Modeling `vec<T>` element arrays across `vec_push`/`vec_pop`/`vec_remove` (out of scope for G1; `vec_as_slice` / `vec_as_mut_slice` yields a fresh symbolic slice array whose length remains tracked by existing `len_ver`).
- Explicit `extern_fn` boundary contracts (`Milestone G2`) and HIPAA PEP policy-level Z3 obligations (`Milestone G3`).

---

## 3. IR v10 Ghost Syntax, Typechecking & Tooling

### 3.1 IR Constants (`self/modules/telos_sh_ir.telos`)
No struct layout changes to `IrExpr`:
- `fn:ex_forall() -> i32 = 83`:
  - `span`: bound variable name (`buf::StrSpan`)
  - `a`: `lo` expression index (`i64`)
  - `b`: `hi` expression index (`i64`)
  - `c`: body predicate expression index (`bool`)
- `fn:ex_old() -> i32 = 84`:
  - `a`: inner expression index

### 3.2 Canonical S-Expr & JSON Representations
- **S-Expr:**
  ```lisp
  (forall (i i64) (range (i64 0) (var n)) (eq (slice_index (var buf) (var i)) (cast u8 (i32 0))))
  (old (slice_index (var buf) (var i)))
  ```
- **JSON (`telos_sh_fmt_json_expr.telos` & `telos_sh_fmt_json.telos`):**
  ```json
  {"kind": "forall", "var": "i", "lo": {...}, "hi": {...}, "body": {...}}
  {"kind": "old", "expr": {...}}
  ```
- **English `explain` (`telos_sh_explain_render.telos`):**
  - `ex_forall` → `for all <var> in [<lo>, <hi>): <body>`
  - `ex_old` → `old(<expr>)`

### 3.3 Typechecking Rules (`telos_sh_typecheck.telos` & `telos_sh_typecheck_expr.telos`)
Add `spec_mode: i32` and `in_old: i32` to `TcCtx`:
- `spec_mode == 0`: executable function body (default)
- `spec_mode == 1`: `(requires ...)`
- `spec_mode == 2`: `(ensures ...)` or `(invariant ...)` (with `old(...)` restricted strictly to function parameters & enclosing `forall` binders — never body locals or synthetic `result`)

Rules enforced by `check_expr`:
1. **`ex_forall`:**
   - If `spec_mode == 0`: emit `diag_type_mismatch` (`"forall is only allowed in requires, invariant, or ensures"`).
   - Typecheck `lo` and `hi`; both must have kind `ty_i64`.
   - Push a lexical binding `(e.span, ty_i64)` onto the typechecker scope, typecheck `pred`, pop binding; `pred` must have kind `ty_bool`. Result type = `ty_bool`.
2. **`ex_old`:**
   - If `spec_mode != 2`: emit `diag_type_mismatch` (`"old(...) is only allowed in invariant or ensures"`).
   - If `in_old != 0`: emit `diag_type_mismatch` (`"nested old(...) is not allowed"`).
   - Set `in_old = 1`, typecheck inner `e.a` (rejecting any body-local variable or synthetic `(var result)` while `in_old != 0`, allowing only function parameters and enclosing `forall` binders), restore `in_old = 0`. Result type = type of `e.a`.
3. **Ghost Erasure:** `telos_sh_borrow`, `telos_sh_ct`, `telos_sh_static_gates`, and `telos_sh_codegen*` do not traverse `requires`/`ensures`/`invariant` (only executable `body`), and `telos_sh_eval` fails closed (`ok = 0`) if it ever encounters `ex_forall`/`ex_old` (already default).

---

## 4. Per-Slice Functional SSA SMT Array Engine (`telos_sh_vc_arr.telos`)

### 4.1 Array-Tracked Types & Bit Widths
A type `T` is array-tracked when its unwrapped kind is `ty_slice`, `ty_mut_slice`, or `ty_stack_buf` AND its element type kind `ek` is one of:
- `ty_u8` or `ty_bool` → `elem_bits = 8` (`(Array (_ BitVec 64) (_ BitVec 8))`)
- `ty_u16` → `elem_bits = 16` (`(Array (_ BitVec 64) (_ BitVec 16))`)
- `ty_i32` or `ty_u32` → `elem_bits = 32` (`(Array (_ BitVec 64) (_ BitVec 32))`)
- `ty_i64` or `ty_u64` → `elem_bits = 64` (`(Array (_ BitVec 64) (_ BitVec 64))`)

*(Non-scalar element types such as structs continue to work identically to today with `arr_ver = -1`, failing gracefully to unconstrained element reads while still proving bounds.)*

### 4.2 State Extensions in `VcEnv` & `ExprRes` (`telos_sh_vc_smt.telos`)
Keep additions to `telos_sh_vc_smt.telos` minimal (< 1 KB) and place all array builders/helpers in `telos_sh_vc_arr.telos`:
- `ArrMeta` struct (in `telos_sh_vc_smt.telos` or parallel vectors in `VcEnv`):
  ```lisp
  (struct "ArrMeta" (vis public)
    (field arr_ver i32)            ;; -1 if non-array; >= 0 -> SMT symbol a<arr_ver>
    (field elem_bits i32)          ;; 8 | 16 | 32 | 64
    (field off_sp (struct "buf::StrSpan"))) ;; empty -> 0; else BV64 base offset for subslice
  ```
- Extend `VcEnv` with:
  - `arr_meta: vec ArrMeta` (parallel 1:1 with `env.vars`)
  - `entry_vars: vec SsaVar` & `entry_arr_meta: vec ArrMeta` (pre-state snapshot captured right after function entry `requires` for `ex_old`)
  - `has_arrays: i32` (`0` = no array decls emitted in current function; `1` = array decls emitted)
  - `has_quants: i32` (`0` = quantifier-free; `1` = quantified `forall` or symbolic `slice_copy` emitted)
  - `in_old_eval: i32` (`0` = normal; `1` = evaluating inside `(old ...)`, resolving variables from `entry_vars`/`entry_arr_meta`)
- Extend `ExprRes` with:
  - `arr_sp: buf::StrSpan` (SMT term for slice's backing array, e.g. `a12`, or empty if none)
  - `arr_bits: i32` (`0` if none, else `8 | 16 | 32 | 64`)
  - `arr_off_sp: buf::StrSpan` (SMT BV64 base offset for subslices, or empty for `0`)

### 4.3 Lazy SMT Logic Escalation
In `telos_sh_vc_smt.telos` (`check_vc` and `check_ovf`):
- Compute logic header per VC:
  - If `env.has_quants != 0` → emit `(set-logic AUFBV)\n` (note: Z3 4.8.12 supports `AUFBV` with arrays, bitvectors, and quantifiers cleanly, and `mbqi` is enabled by default in Z3!).
  - Else if `env.has_arrays != 0` → emit `(set-logic QF_ABV)\n`.
  - Else → emit `(set-logic QF_BV)\n` (100% identical to today — zero overhead on all 9,618 existing VCs!).
- **Crucial lazy-declaration invariant:** Only declare an array constant `(declare-const a<id> (Array (_ BitVec 64) (_ BitVec W)))` when a slice/stack_buf is actually **touched by an array content operation** (`slice_index`, `slice_set`, `slice_load`, `slice_store`, `slice_copy`, `stack_buf_zero`, `strz_as_slice`, `forall`, `old`) OR lazily on first array access via `arr::fn:ensure_var_array(ws, env, slot)`!
  - Why: Existing functions that only check `(slice_len (var s))` and pass `s` around without reading/writing content assertions won't even set `has_arrays = 1` if their array is declared lazily, keeping `QF_BV` active everywhere it isn't needed!
  - Wait: when a function *does* read/write `slice_index`/`slice_set`, declaring the array sets `has_arrays = 1` (`QF_ABV`), which is still decidable and millisecond-fast in Z3!
  - **Entry snapshot consistency:** For any slice/stack_buf parameter of an array-tracked type, assign its initial `arr_ver` only when needed — OR assign its initial `arr_ver` deterministically at parameter setup (`ensure_param_array_lazy`: store a reserved `arr_ver` ID and emit `(declare-const a<id> ...)` on first use, tracked via an `arr_declared` bitvec/flag in `VcEnv`!). Even simpler and cleaner: only declare `a<id>` when `fn_uses_arr_content(ws, fn_idx)` scans the function's `requires`/`ensures`/`invariants`/body once (`O(exprs)` microseconds!) and detects whether the function actually uses any content predicate/op (`ex_forall`, `ex_old`, or `slice_index`/`slice_load` inside `requires`/`ensures`/`invariant`/`assert`)!
  - **Check that!** Think how fast and clean `fn_needs_arr_model(ws, fn_idx)` is:
    - If a function has NO `ex_forall`, NO `ex_old`, and NO `slice_index`/`slice_load` inside any `requires`/`ensures`/`invariant` (nor calls a callee whose `requires`/`ensures` uses them), then array contents can NEVER affect any VC in that function — so `arr_enabled = 0`, staying 100% pure `QF_BV` with ZERO extra declarations and ZERO risk of slowing down or perturbing any of the 9,618 existing VCs!
    - Whenever a function DOES reference slice/buffer contents in its contracts/invariants (or `forall`/`old`), `arr_enabled = 1` activates the full per-slice SSA array model!
    - **Wait — what about control-flow conditions like `(if (eq (slice_index s 0) 42) (then (assert ...)))` or proving `idx` bounds that depend on a byte read from a buffer?** For example: `let n = slice_index(buf, 0); if (n < 10) { ... }` works even without arrays, *unless* the same `buf[0]` is read twice (`if (slice_index(buf, 0) < len) { x = slice_index(other, slice_index(buf, 0)); }`). Enabling `arr_enabled = 1` whenever a function has `ex_forall`, `ex_old`, OR any `slice_index`/`slice_load` in `requires`/`ensures`/`invariant`, OR `st_slice_set`/`st_slice_store`/`st_slice_copy` followed by `slice_index`/`slice_load` in the same function? Even better: **always enable `QF_ABV` lazily whenever a function has `arr_enabled = 1`, where `arr_enabled = 1` if the function contains `ex_forall`, `ex_old`, OR any `slice_index`/`slice_load` inside `requires`/`ensures`/`invariant` (or callee contracts), OR repeated reads of the same slice.** Actually, let's test Z3 `QF_ABV` speed on `self/` — if `fn_needs_arr_model` triggers on (`ex_forall`, `ex_old`, OR any `slice_index`/`slice_load` in `requires`/`ensures`/`invariant`/callee contracts), it guarantees **100% bit-for-bit identical performance on all 9,618 existing VCs** AND activates full `QF_ABV`/`AUFBV` on every content-verified function!

### 4.4 Exact SMT-LIB2 Translations (`telos_sh_vc_arr.telos`)

1. **Array Declaration:**
   ```smt2
   (declare-const a<id> (Array (_ BitVec 64) (_ BitVec <W>)))
   ```
   Sets `env.has_arrays = 1`.
2. **Effective Index Helper `arr_eff_idx(env, base_off_sp, idx_sp)`:**
   - If `base_off_sp` is empty → `idx_sp`
   - Else → `(bvadd <base_off_sp> <idx_sp>)`
3. **`slice_index(s, idx)`:**
   - OOB check runs identically to today (`check_idx_oob`).
   - If `env.arr_enabled != 0` and `sr.arr_sp` is non-empty and `sr.arr_bits > 0`:
     - `sel = (select <sr.arr_sp> <eff_idx>)`
     - If element type is `ty_bool`: result `val_sp = (= <sel> #x01)` (SMT `Bool`).
     - Else: result `val_sp = <sel>` (SMT `(_ BitVec W)`).
   - Else: fall back to `smt::fn:fresh_res`.
4. **`st_slice_set(s, idx, val)`:**
   - OOB check runs identically to today.
   - If `env.arr_enabled != 0` and var `s` has `arr_ver >= 0`:
     - Convert `val` if `ty_bool` via `(ite <val> #x01 #x00)`.
     - Declare fresh `a<new_id>` of sort `(Array (_ BitVec 64) (_ BitVec W))`.
     - Assert path condition `(= a<new_id> (store a<old_id> <eff_idx> <val_bv>))`.
     - Update `env.arr_meta[slot].arr_ver = new_id`.
5. **Little-Endian `ex_slice_load(s, off, width)` (`width ∈ {2, 4, 8}` bytes on `u8` slice):**
   - Range OOB check runs identically to today.
   - If `env.arr_enabled != 0` and `sr.arr_sp` is non-empty and `sr.arr_bits == 8`:
     - Emit byte selects `b_k = (select <sr.arr_sp> (bvadd <eff_off> #x000000000000000k))` for `k = 0..width-1`.
     - Assemble little-endian bitvector: `(concat b_{width-1} ... (concat b_1 b_0)...)`.
6. **Little-Endian `st_slice_store(s, off, val, width)` (`width ∈ {2, 4, 8}` bytes on `u8` slice):**
   - Range OOB check runs identically to today.
   - If `env.arr_enabled != 0` and var `s` has `arr_ver >= 0` and `elem_bits == 8`:
     - Build nested store chain for `k = 0..width-1`:
       `a_next = (store a_prev (bvadd <eff_off> #x...k) ((_ extract (8*k+7) (8*k)) <val>))`
     - Declare fresh `a<new_id>`, assert `(= a<new_id> <store_chain>)`, update `arr_ver = new_id`.
7. **`ex_stack_buf_zero(T, N)`:**
   - If `env.arr_enabled != 0` and `T` is array-tracked (`W ∈ {8, 16, 32, 64}`):
     - Declare fresh `a<new_id>`, assert `(= a<new_id> ((as const (Array (_ BitVec 64) (_ BitVec W))) <zero_bv_W>))`, return `ExprRes` with `arr_sp = a<new_id>`, `arr_bits = W`, `arr_off_sp = empty`.
8. **`ex_subslice(s, off, len)`:**
   - Bounds check runs identically to today.
   - If `sr.arr_sp` is non-empty: return `ExprRes` with `arr_sp = sr.arr_sp`, `arr_bits = sr.arr_bits`, `arr_off_sp = arr_eff_idx(env, sr.arr_off_sp, off.val_sp)` (zero copying!).
9. **`ex_strz_as_slice(ex_str_z "...")`:**
   - If `env.arr_enabled != 0` and literal length `n <= 64`:
     - Build byte array from `((as const (Array (_ BitVec 64) (_ BitVec 8))) #x00)` with `(store ... #x...i #x<byte_i>)` for `i = 0..n-1`, declare `a<new_id>`, assert equality, and return `ExprRes` with `arr_sp = a<new_id>`, `arr_bits = 8`.
10. **`st_slice_copy(dst, doff, src, soff, len)`:**
    - Bounds check (`check_slice_copy_oob`) runs identically to today.
    - If `env.arr_enabled != 0` and `dst` resolves to a tracked variable `slot` with `arr_ver >= 0` and `sr.arr_sp` non-empty and matching `elem_bits`:
      - Declare fresh `a<new_id>`.
      - If `len` is constant with `0 <= const_val <= 8`: emit unrolled `(store ...)` chain (stays `QF_ABV`!).
      - Else: set `env.has_quants = 1` and assert quantified copy+frame axiom:
        ```smt2
        (forall ((q_<id> (_ BitVec 64)))
          (= (select a<new_id> q_<id>)
             (ite (and (bvsge q_<id> <dst_lo>) (bvslt q_<id> (bvadd <dst_lo> <len>)))
                  (select <src_arr> (bvadd <src_lo> (bvsub q_<id> <dst_lo>)))
                  (select a<old_id> q_<id>))))
        ```
      - Update `env.arr_meta[slot].arr_ver = new_id`.
11. **`ex_forall(var, lo, hi, body)`:**
    - Set `env.has_quants = 1`.
    - Evaluate `lo` and `hi` (`BV64`).
    - Allocate fresh bound symbol `q<id>` (NOT declared globally via `declare-const` — bound locally by `(forall ((q<id> (_ BitVec 64))) ...)`!).
    - Push temporary `SsaVar` `(e.span, ty_i64, ver=q_id, ...)` onto `env.qvars`, evaluate `body` with `chk = 0` into `body_sp`, pop from `env.qvars`.
    - Emit:
      ```smt2
      (forall ((q<id> (_ BitVec 64)))
        (=> (and (bvsge q<id> <lo_sp>) (bvslt q<id> <hi_sp>))
            <body_sp>))
      ```
12. **`ex_old(inner)`:**
    - Set `env.in_old_eval = 1` (restored on exit) so `eval_expr(ex_var)` resolves non-quantified variables from `env.entry_vars` and `env.entry_arr_meta`, while `env.qvars` is checked **first**.
    - That ensures `(forall (i i64) (range 0 off) (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i)))))` resolves `i` to the enclosing `forall`-bound `q<id>` while resolving `buf` to its function-entry `arr_ver` cleanly and soundly.

### 4.5 Soundness Across Control Flow, Loops & Calls
- **`if`/`else` joins (`telos_sh_vc.telos`):** After verifying `then` and `else` branches, for every `SsaVar` slot `s` whose `arr_meta[s].arr_ver` differs between `then` and `else`, declare a fresh `a<join_id>`, assert `(= a<join_id> (ite <cond> a<then_id> a<else_id>))`, and set `arr_meta[s].arr_ver = join_id`.
- **`while` loops (`telos_sh_vc.telos`):** Scan the loop body for any `st_slice_set`, `st_slice_store`, `st_slice_copy`, or call passing a `mut_slice` / `mut_ref` of a slice/stack_buf. Before verifying loop preservation and after the loop exits, havoc every modified slice slot by declaring a fresh `arr_ver` (so only facts stated in `(invariant ...)` survive across iterations). Also note: if `st_let` binds a `mut_slice` aliasing an existing slice via `ex_var` or `ex_subslice`, treat mutations through the alias as modifying the underlying root slot (using `SsaVar.alias_slot` already present in `telos_sh_vc_smt.telos`!).
- **Function calls (`telos_sh_vc_expr.telos`):** When calling a callee with a `mut_slice` or `mut_ref` of an array-tracked variable:
  1. Check callee `(requires ...)` using the caller's current argument `ExprRes` (including `arr_sp`!).
  2. Save pre-call `arr_ver` for any `mut_slice`/`mut_ref` arguments (so callee `(ensures ...)` referencing `(old ...)` binds to the pre-call array!).
  3. Havoc each `mut_slice`/`mut_ref` argument's `arr_ver` to a fresh post-call array symbol `a<post_id>`.
  4. Assume callee `(ensures ...)` with post-call arrays for normal vars and pre-call arrays for `(old ...)`.

---

## 5. Module Size Budget Plan (Strict `< 85,000` B per Module)

| Module | Current Size | Planned Delta | Post-G1 Budget |
|---|---:|---:|---:|
| `telos_sh_vc_arr.telos` (NEW) | 0 B | +28–38 KB | ~35 KB (`< 85 KB`) |
| `telos_sh_ir.telos` | 48,285 B | +0.3 KB | ~48.6 KB |
| `telos_sh_parser_expr.telos` | 84,211 B | extract small helper or compact +0.5 KB | **< 84.5 KB** (if > 84 KB, split `parse_type` into `telos_sh_parser_ty.telos` cleanly!) |
| `telos_sh_typecheck.telos` | 69,180 B | +0.6 KB | ~69.8 KB |
| `telos_sh_typecheck_expr.telos` | 81,079 B | +1.6 KB | ~82.7 KB |
| `telos_sh_fmt_sexpr.telos` | 81,642 B | +1.0 KB | ~82.6 KB |
| `telos_sh_fmt_json_expr.telos` | 69,013 B | +1.2 KB | ~70.2 KB |
| `telos_sh_explain_render.telos` | 56,361 B | +1.2 KB | ~57.6 KB |
| `telos_sh_vc_smt.telos` | 83,045 B | +1.0 KB | **< 84.2 KB** (if tight, move `arr_meta` helpers into `telos_sh_vc_arr.telos`) |
| `telos_sh_vc_expr.telos` | 76,825 B | +2.5 KB | ~79.3 KB |
| `telos_sh_vc.telos` | 82,976 B | +1.5 KB | **< 84.5 KB** (delegate loop/join array ops to `telos_sh_vc_arr.telos`) |

---

## 6. Verification & Acceptance Criteria

1. **All 48+ modules in `project_telos/self/modules/*.telos`** strictly `< 85,000` bytes and pass `telos ws verify --dir self` with `0` diagnostics and **no performance regression** on existing `QF_BV` VCs.
2. **Comprehensive G1 test suite in `tests/test_telos_self_host.sh`:**
   - **G1.1 — Ghost syntax, typechecking & format round-trip:** `forall` & `old` round-trip through `telos fmt --to json` ↔ `--to sexpr`; `telos explain` renders `"for all i in [lo, hi): ..."` and `"old(...)"`; typechecker rejects `forall` in body, `old` in body/`requires`/`invariant`, nested `old(old(...))`, and `old(result)`.
   - **G1.2 — Quantifier-free `QF_ABV` array proofs (positive & negative):** `slice_set` → `slice_index`, little-endian `slice_store` → `slice_load` (`u16`/`u32`/`u64`), `stack_buf_zero` all-zeros, `subslice` offset view, `strz_as_slice` literal bytes, `if`/`else` array merge, and negative tests proving Z3 rejects wrong byte values / unpreserved writes / invalid post-loop claims without invariants.
   - **G1.3 — Quantified `AUFBV` + `old(...)` showcase kernels (HIPAA & Morphe):**
     - **HIPAA `csv_find_token`:** Z3 proves that whenever `pos >= 0`, every byte `j in [0, tok_len)` matches `hay[pos + j] == tok[j]` AND boundaries are start/end or `','` (and negative mutation breaking the left-boundary check is REJECTED by Z3!).
     - **HIPAA `redact_range`:** Z3 proves every byte in `[off, off + n)` is `0` AND every byte in `[0, off)` and `[off + n, len)` equals `old(buf[i])` (and negative mutation omitting frame preservation or off-by-one is REJECTED by Z3!).
     - **Morphe `write_morphe_header`:** Z3 proves magic bytes `"MRPH"` + little-endian `u32` version + `u16` flags read back identically via `slice_load` & `slice_index`.
     - **Interprocedural `mut_slice` call:** Caller invokes a helper with `ensures (forall ...)` and proves a combined postcondition without re-proving the helper's loop.
     - **`slice_copy`:** Proves copied range matches `src` AND untouched range equals `old(dst)`.
3. **Full Fixed-Point & Ecosystem Regression:**
   - Stage-2 == Stage-3 bit-for-bit fixed point (`ctest --test-dir build --output-on-failure`: `2/2` PASS).
   - Refreshed `bootstrap/telos_stage0.ll.xz` + `.sha256` verified via `sha256sum -c`.
   - Installed `/home/darkfell/dev/project_telos/build/telos` & `~/.local/bin/telos`.
   - Verified `project_morphe`, `project_morphekv`, `project_morphekvg`, `project_dendron`, `project_lithos`, and `project_prisma` (`32/32`) all pass with zero regressions!
