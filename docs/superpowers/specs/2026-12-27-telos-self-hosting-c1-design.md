# Track C — Milestone C1: Self-Hosting Phase 2A (Native Ecosystem Compilation: LithOS, Dendron, MorpheKVG, Morphe)

**Date:** 2026-12-27  
**Status:** Approved Design  
**Scope:** Pure Z3-verified Telos compiler modules in `project_telos/self/` (~30 LOC C11 host shim delta; **zero new C++20 compiler code**).  
**Exit Gate:** `telos_stage2` achieves a bit-for-bit Stage-2 == Stage-3 fixed point AND natively verifies, tests (`ws test`), and compiles **4/6 production ecosystem repositories** (`project_lithos`, `project_dendron`, `project_morphekvg`, `project_morphe` — 51 modules, 13,191 LOC, 112 `(test ...)` blocks) with **100% CTest parity** when linked into their C/C++20 hosts.

---

## 1. Ground-Truth Feature Audit Summary

Auditing all 6 ecosystem workspaces revealed that **none** of them use generics (`type_params`), user `enum`, `box`, `rwlock`, `taint`, `typestate`, or workspace `dependencies`. The exact incremental feature delta required to unlock Tiers 1–4 (`project_lithos`, `project_dendron`, `project_morphekvg`, `project_morphe`) is compact and self-contained:

| Tier | Workspace | Mods / LOC | Exact Delta Over Phase 1 `self/` |
| :--- | :--- | :--- | :--- |
| **Shared** | All 4 repos (`TelosMacros.cmake`) | — | CLI `--lto`, `--depfile`, `--cpu`, `--emit-archive`, `--emit-shared`, `--allow-unkeyed`, `--no-strict-dead-*`; native `ws test`; Stage-0-compatible C11/C++20 `--emit-header` + SysV x86_64 C-ABI wrapper thunks |
| **Tier 1** | `project_lithos` | 12 / 2,215 | `(rem a b)`, `(test ...)`, `(constant_time true)` + pure-Telos constant-time verifier, typed `telos_slice_<T>`/`telos_mut_slice_<T>` C headers |
| **Tier 2** | `project_dendron` | 14 / 2,991 | `f64` type & float literals, `(bitcast ...)`, `slice_load_{u32_be,u64_le}`, `slice_store_{u32_be,u64_be,u64_le}` |
| **Tier 3** | `project_morphekvg` | 14 / 1,978 | `f32`, `slice_copy`, `slice_{load,store}_{u16,u32}_le`, by-value `struct` SysV x86_64 C-ABI thunks & `typedef struct` headers |
| **Tier 4** | `project_morphe` | 11 / 6,007 | `(origin ...)` fn metadata, `(match <result> (arm "Ok" ...) (arm "Err" ...))`, `telos_result_*` SysV x86_64 C-ABI thunks & tagged-union headers |

*(Tiers 5–6 — `project_morphekv` & `libconveyor` concurrency/globals/atomics/arc/threads/arena — follow in Milestone C2.)*

---

## 2. Modular Pure-Telos Architecture (`project_telos/self/`, 17 Acyclic Modules)

To stay well below Stage-0's 1 MiB per-module Lite3 wire cap (every `.telos` file `< 75 KB`) and keep Z3 verification fast:

```mermaid
flowchart TD
    SHIM["telos_host_shim.c (+30 LOC C11)<br/>LLVM-C cpu opt · run_exe · unlink"]
    M1["telos_sh_shim"] --> M2["telos_sh_buf"] --> M3["telos_sh_ir"] --> M4["telos_sh_lexer"]
    M4 --> M5A["telos_sh_parser_expr (NEW)"] --> M5B["telos_sh_parser"]
    M5B --> M6["telos_sh_typecheck"]
    M5B --> M7["telos_sh_borrow"]
    M6 --> M8CT["telos_sh_ct (NEW)<br/>Constant-Time Gate"]
    M6 --> M8A["telos_sh_vc_smt"] --> M8B["telos_sh_vc"]
    M7 --> M8B
    M8CT --> M10["telos_sh_main"]
    M8B -- "VerifiedToken" --> M9C["telos_sh_codegen"]
    M6 --> M9ABI["telos_sh_abi (NEW)<br/>SysV x86_64 C-ABI Layout"]
    M9ABI --> M9H["telos_sh_header (NEW)<br/>C11/C++20 .h Emitter"]
    M9ABI --> M9TY["telos_sh_codegen_ty"] --> M9EX["telos_sh_codegen_expr"] --> M9C
    M9H --> M9C
    M9C --> M10
```

### 2.1 Minimal C11 Host Shim Delta (`self/shim/telos_host_shim.c`)
1. `telos_sh_llvm_emit_object_ex(ll_ptr, ll_len, opt_level, cpu_ptr, cpu_len, out_path_ptr, out_path_len, err_ptr, err_cap) -> i32`:
   - Supports `cpu == "generic"` (default), `cpu == "native"` (`LLVMGetHostCPUName()` + `LLVMGetHostCPUFeatures()`), or any explicit LLVM CPU string. Keeps `telos_sh_llvm_emit_object` forwarding to `"generic"` for backward compatibility.
2. `telos_sh_run_exe(path_ptr, path_len) -> i32`: executes compiled binary via `fork()` + `execv()` + `waitpid()`, returning child exit code (`0` on success, non-zero on failure; zero shell interpolation).
3. `telos_sh_unlink(path_ptr, path_len) -> i32`: deletes temporary object/test executables cleanly.
4. `--emit-shared` reuses existing `telos_sh_link_exe` by passing `"-shared"`, `obj_path`, `"-o"`, `out_so`.

---

## 3. Language, Typecheck, Borrow & Verification Semantics

### 3.1 Lexer & IR (`telos_sh_lexer`, `telos_sh_ir`, `telos_sh_parser_expr`, `telos_sh_parser`)
- **Tokens:** Add `TOK_FLOAT` (decimal digits with `.` and/or exponent `e`/`E[+-]?digits`, optional leading `-`).
- **Types:** `TY_F32`, `TY_F64` (plus `TY_U16` for `slice_load_u16_le` / `slice_store_u16_le` and `(cast u16 ...)`!).
- **Declarations & Clauses:**
  - `(ir_version 1..13)` accepted.
  - `(test "<id>" (target "<fn_id>") (args ...) (expect <expr>)?)` parsed into `IrTest` arena (`ws.tests`).
  - `(origin ...)` on `(fn ...)` parsed & ignored as metadata.
  - `(constant_time true|false)` on `(fn ...)` and optional `(secret true|false)` inside `(params (p T (secret true)))`.
- **Expressions:**
  - `(rem a b)` -> `OP_MOD` (alias for `%`).
  - `(f32 <lit>)`, `(f64 <lit>)` -> `EX_FLOAT_LIT`.
  - `(bitcast <T> <expr>)` -> `EX_BITCAST`.
  - `(slice_load_u16_le s off)`, `(slice_load_u32_le s off)`, `(slice_load_u32_be s off)`, `(slice_load_u64_le s off)`, `(slice_load_u64_be s off)` -> `EX_SLICE_LOAD` (`width` in `{2,4,8}`, `is_be` in `{0,1}`).
  - `(slice_store_u16_le s off v)`, `(slice_store_u32_le s off v)`, `(slice_store_u32_be s off v)`, `(slice_store_u64_le s off v)`, `(slice_store_u64_be s off v)` -> `EX_SLICE_STORE` (statement or void expression).
  - `(slice_copy dst dst_off src src_off len)` -> `EX_SLICE_COPY` (statement or void expression).
- **Statements:**
  - `(match <result_expr> (arm "Ok" <bind_var> <body...>) (arm "Err" <bind_var> <body...>))` -> `ST_MATCH_RESULT` (supports either arm order, optional `_` discard binding, and optional `(body ...)` wrapper or direct statement list matching Stage-0's `codec_sexpr.cpp`!).

### 3.2 Typecheck & Borrow (`telos_sh_typecheck`, `telos_sh_borrow`)
- `u16`, `f32`, `f64` arithmetic, comparisons (`-> bool`), casts (`i32`/`i64`/`u8`/`u16`/`u32`/`u64` ↔ `f32`/`f64`), and exact-width `bitcast` (`f32 ↔ u32/i32`, `f64 ↔ u64/i64`).
- `slice_load_*` requires `read_mem`, `(slice u8)`/`(mut_slice u8)` + `i64` offset, returns `u16`/`u32`/`u64`.
- `slice_store_*` requires `write_mem`, `(mut_slice u8)` + `i64` offset + matching `u16`/`u32`/`u64` value, returns `void`.
- `slice_copy` requires `read_mem | write_mem`, `(mut_slice u8)` dst + `i64` dst_off + `(slice u8)`/`(mut_slice u8)` src + `i64` src_off + `i64` len, returns `void`.
- `ST_MATCH_RESULT` verifies scrutinee is `(result T E)`, binds `Ok` var to `T` and `Err` var to `E`, checks definite return across both arms, and handles affine move/drop semantics on owned `result` scrutinees and bound arm variables.
- Typechecks every `IrTest` (target exists, arity & arg types match, `expect` type matches return type).

### 3.3 Pure-Telos Z3 Verification & Constant-Time Gate (`telos_sh_vc`, `telos_sh_ct`)
- **`telos_sh_vc`:**
  - `OP_MOD` (`%` / `rem`): divisor `!= 0` and signed `INT_MIN % -1` check.
  - `EX_SLICE_LOAD` / `EX_SLICE_STORE`: proves `0 <= off && off + width <= slice_len(s)` in `QF_BV` (overflow-free `bvsge off 0 && bvule (bvadd off width) len`).
  - `EX_SLICE_COPY`: proves `0 <= len && 0 <= dst_off && dst_off + len <= slice_len(dst) && 0 <= src_off && src_off + len <= slice_len(src)` in `QF_BV`.
  - `ST_MATCH_RESULT`: branches path state cleanly for `Ok` arm vs `Err` arm, binding arm variables and verifying all invariants/postconditions across both paths.
  - `f32`/`f64`/`bitcast`: represented as fresh unconstrained SMT terms so float computations never break integer/bounds proofs.
- **`telos_sh_ct.telos` (Constant-Time Verification Barrier):**
  - Seeds secret variables from `fn.constant_time` params (specific `secret` params if any, else all params) and explicit `param.secret` params.
  - Public Metadata Exception: `slice_len` / `vec_len` yield public values even on secret slices/vecs; `slice_index` / `slice_load_*` / `deref` yield secret values.
  - Fixed-point propagation across assignments, calls (including private helpers called with secrets), and `match` bindings.
  - Rejects (blocking `VerifiedToken`) secret-dependent `if`/`while`/`match`/short-circuit `and`/`or`, secret-dependent slice/vec indices or offsets, secret `div`/`rem` in constant-time context, and opaque `extern` calls with secret args in constant-time context. Allows branchless bitwise & `(cast i32 (eq ...))` returns.

---

## 4. SysV x86_64 C-ABI Thunks & Header Emitter (`telos_sh_abi`, `telos_sh_header`)

### 4.1 Exact Layout & SysV x86_64 Classification (`telos_sh_abi.telos`)
Computes C-standard `(size, align, field_offsets)` for every primitive, slice (`{ ptr, i64 }` = 16B, align 8), struct (natural field alignment + tail padding), and `(result T E)` (`{ i32 tag, union { T ok; E err; } payload }`, matching Stage-0's `llvm_abi.cpp` layout!).

Classifies every C-exported parameter & return aggregate under SysV x86_64:
- **Primitives / pointers / `ref` / `mut_ref` / `handle`:** passed/returned directly (`i8`, `i16`, `i32`, `i64`, `float`, `double`, `ptr`).
- **Aggregates `size > 16`:**
  - Return: hidden first parameter `ptr noalias sret(%T) align <A>`, function returns `void`.
  - Value parameter: `ptr byval(%T) align <A>`.
- **Aggregates `size <= 16`:** classify eightbyte 0 (`[0..8)`) and eightbyte 1 (`[8..16)`):
  - Each eightbyte is `SSE` iff all bytes covering it are `f32`/`f64`; `INTEGER` if any integer/ptr/bool field overlaps it.
  - Coerce to `i64` / `double` (1 eightbyte) or `{ i64, i64 }` / `{ double, double }` / `{ i64, double }` / `{ double, i64 }` (2 eightbytes, or `{ ptr, i64 }` for slices!).

### 4.2 Thin C-ABI Wrapper Thunks (`telos_sh_codegen.telos`)
- Every function emits its internal implementation as `@__telos_m_<mod>__<fn>` using uniform internal Telos LLVM types (keeping all internal/cross-module calls 100% untouched!).
- For every `(export_c true)` function (other than `main`): emit an external C-ABI thunk `@<c_name>(...)` with the exact SysV x86_64 signature, unpacking coerced/byval args into stack `alloca`s, calling `@__telos_m_<mod>__<fn>`, and packing the return value (or storing into `sret` pointer). At `-O2`/`-O3`, LLVM inlines the thunk cleanly with zero runtime overhead!

### 4.3 Stage-0-Compatible C11/C++20 Header (`telos_sh_header.telos`)
Matches Stage-0's `c_header_emitter.cpp` conventions so all C++20 callers compile drop-in without a single header edit:
- Include guards + `<stdbool.h>`, `<stdint.h>`, `<stddef.h>`, `TELOS_RESTRICT`, `TELOS_ALIGNAS`, `extern "C"`.
- `typedef struct <Name> { ... } <Name>;` emitted in topological field-dependency order for all structs referenced by `export_c` prototypes.
- Guarded `#ifndef TELOS_TYPE_telos_slice_<T>_DEFINED` typedefs with exact `data` and `len` field names (`const uint8_t* data; int64_t len;`, etc.).
- Guarded `#ifndef TELOS_TYPE_telos_result_<Ok>_<Err>_DEFINED` tagged union typedefs (`int32_t tag; union { ... ok; ... err; } payload;`).
- `export_c` prototypes using `const Struct*` for `(ref Struct)` and `Struct* TELOS_RESTRICT` for `(mut_ref Struct)`.

---

## 5. CLI Parity & Native `ws test` (`telos_sh_main.telos`)

- **New CLI flags:**
  - `--lto` (accepted; whole-workspace merged `.ll` already applies cross-module LTO passes at `-O3`).
  - `--depfile <path>` (emits Makefile depfile `<output>: <manifest> <mod1.telos> ...`).
  - `--cpu <name>` (passes `"generic"`, `"native"`, or explicit CPU name to `telos_sh_llvm_emit_object_ex`).
  - `--emit-archive <path>` (alias for `--emit-lib`).
  - `--emit-shared <path>` (links PIC `.o` via `telos_sh_link_exe` with `"-shared"`).
  - `--allow-unkeyed`, `--no-strict-dead-branches`, `--no-strict-dead-code`, `--entry-module`, `--entry-fn` (accepted cleanly for `TelosMacros.cmake` and `dendron_native` compatibility).
- **Native `ws test --dir <ws>`:**
  1. Loads, typechecks, borrow-checks, constant-time checks, and Z3-verifies the entire workspace (fail-closed barrier).
  2. Emits the workspace `.ll` PLUS a generated `@main()` test runner that invokes every `IrTest` in deterministic order, checks `actual == expected` when `has_expect` is true (using scalar/struct/float comparison), prints pass/fail counts, and returns `0` iff all tests pass (`1` otherwise).
  3. Compiles `.ll` → temp `.o`, links temp exe (passing any `-l`/`-L`/`--link-obj`), executes via `telos_sh_run_exe`, unlinks temp `.o` and temp exe, and returns the exit code.

---

## 6. Verification & Exit Gates

1. **Bit-for-Bit 3-Stage Fixed Point:** `tests/test_telos_self_host.sh` passes with `sha256(stage2.ll) == sha256(stage3.ll)` and `sha256(stage2.o) == sha256(stage3.o)`, plus new C1 fail-closed negative tests (`ConstantTimeViolation`, `SliceLoadOutOfBounds`, `SliceCopyOutOfBounds`) and C-ABI struct/result/float/match differential tests.
2. **4/6 Ecosystem Repos Verified, Tested & Built with `telos_stage2`:**
   - **Tier 1 (`project_lithos`):** `telos_stage2 ws test` (11/11 PASS, certifying `lithos_sigv4_ct_eq` & `lithos_digest_ct_eq` constant-time) + rebuild `project_lithos` with `-DTELOS_EXECUTABLE=.../telos_stage2` → **57/57 CTests PASS**.
   - **Tier 2 (`project_dendron`):** `telos_stage2 ws test` (36/36 PASS) + rebuild `project_dendron` with `telos_stage2` → **100% CTests PASS**.
   - **Tier 3 (`project_morphekvg`):** `telos_stage2 ws test` (32/32 PASS) + rebuild `project_morphekvg` with `telos_stage2` → **100% CTests PASS**.
   - **Tier 4 (`project_morphe`):** `telos_stage2 ws test` (33/33 PASS) + rebuild `project_morphe` with `telos_stage2` → **100% CTests PASS**.
