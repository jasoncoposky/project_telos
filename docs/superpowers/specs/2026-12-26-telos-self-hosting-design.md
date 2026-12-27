# Project Telos Self-Hosting Compiler — Phase 1 Design Specification

**Date:** 2026-12-26
**Status:** Proposed (Ready for User Review)
**Target Workspace:** `project_telos/self/`
**Parent Repo:** `project_telos` (v1.0.0 GA, C++20 Stage-0 bootstrap compiler)

---

## 1. Executive Summary & Goal

This specification defines **Phase 1** of porting Project Telos to itself ("Telos-in-Telos") to achieve a **true, standalone, Z3-verified self-hosting compiler** (`telos_self`) that reaches a **bit-for-bit Stage-2 == Stage-3 bootstrap fixed point** with zero Clang dependency and zero C++ runtime dependency.

Because the existing C++20 `project_telos` codebase is ~87.6k LOC across five subsystems (IR/codecs, verification engine, LLVM 18 codegen, MorpheKVG workspace/refactor, and CLI/MCP server), self-hosting is decomposed into three phases:

- **Phase 1 (This Spec — Self-Hosting Core Compiler Fixed Point):** Full core compiler pipeline in `project_telos/self/` (S-expr lexer/parser, arena-indexed IR, multi-module workspace DAG, type & effect checker, affine borrow checker, deterministic SMT-LIB2 Z3 VC prover, deterministic LLVM 18 `.ll` + C header emitter, in-process LLVM-C/Z3-C host shim, and CLI driver) reaching a verified **Stage-0 → Stage-1 → Stage-2 → Stage-3 bit-for-bit fixed point** on itself.
- **Phase 2 (Full Language & Ecosystem Parity):** Generics monomorphizer, `enum`/`match`, IEEE-754 `f32`/`f64`, concurrency primitives (`mutex`/`atomic`/`spawn`), Lite3/JSON codecs, IFDS taint/typestate/deadlock analyses, and test/mutation auditing — compiling the entire Morphe/Conveyor/Dendron/LithOS ecosystem natively.
- **Phase 3 (Workspace, MorpheKVG Proof Cache, Refactoring & MCP):** Persistent MorpheKVG store, incremental Z3/`.o` caches, graph-native refactoring, 17-tool MCP server, and promotion of the self-hosted compiler to `main` (archiving C++20 on branch `cpp`).

---

## 2. Architectural Principles & Non-Negotiable Invariants

1. **Strict Self-Closure:** Every Telos construct used to write `project_telos/self/` MUST be valid Telos 1.0 S-expr (`ir_version 10`, accepted by Stage-0 C++ `telos`) AND completely supported (parsed, type-checked, borrow-checked, Z3-verified, and LLVM-lowered) by `project_telos/self/` itself.
2. **Pre-Commit Verification Barrier from Day 1:** Unverified IR NEVER reaches LLVM codegen. Every module in a workspace must pass parsing, type/effect checking, affine borrow checking, and Z3 formal verification (`0` failed VCs, `0` timeouts) to obtain a `VerifiedToken` before `.ll` emission is permitted.
3. **Deterministic Textual Intermediates + Thin In-Process C Drivers:**
   - **LLVM 18 backend:** Pure-Telos deterministic `.ll` IR emitter + in-process `libLLVM-18.so` (`LLVMParseIRInContext`, `LLVMVerifyModule`, `LLVMRunPasses`, `LLVMTargetMachineEmitToFile`). Zero Clang dependency, zero `opt`/`llc` subprocesses, full `-O0`/`-O2`/`-O3` and proof-powered LLVM attributes, and line-diffable fixed-point diagnostics.
   - **Z3 backend:** Pure-Telos deterministic SMT-LIB2 (`QF_BV`) VC emitter + in-process `libz3.so` (`Z3_solver_from_string`, `Z3_solver_check`, `Z3_solver_get_model`). Zero Z3 AST refcount juggling, reproducible standalone `.smt2` counterexample queries, and strict solver timeout enforcement.
4. **Ultra-Thin Auditable C11 Host Shim (~150 LOC):** `project_telos/self/shim/telos_host_shim.c` bridges only OS/C-library boundaries with platform macros or `char**` out-params (`argv`, POSIX file I/O, stderr, LLVM-C object emit + `cc`/`ar` linking, Z3-C check). **100% of compiler logic** lives in Z3-verified Telos modules.
5. **Determinism for Fixed-Point Reproducibility:** No randomized hash seeds, no pointer-address ordering, no embedded wall-clock timestamps in emitted `.ll` or `.o` artifacts. All arenas, symbol tables, and output buffers iterate in deterministic insertion/topological order.

---

## 3. Self-Hosting Language Profile (`Telos-SH`)

`Telos-SH` is the exact subset of Telos 1.0 (`ir_version 10`) used to author `project_telos/self/` and compiled by Phase 1:

### 3.1 Supported Types
- **Scalars:** `i32`, `i64`, `u8`, `u32`, `u64`, `bool`, `void`, `raw_ptr`
- **Views & Fixed Buffers:** `(slice u8)`, `(mut_slice u8)`, `(stack_buf u8 N)`
- **Owned Heap Vectors:** `(vec T)` where `T` is any scalar or value `struct` (layout: `{ ptr data, i64 len, i64 cap }`, 24 bytes, align 8, matching Stage-0 `llvm_abi.cpp`)
- **Aggregates & Borrows:** flat `(struct "Name" ...)` value structs, `(ref T)`, `(mut_ref T)`, `(result T E)` (tagged union `{ i32 tag, payload }`, `tag=0` Ok, `tag=1` Err)

### 3.2 Supported Declarations
- Module header: `(module "name" (ir_version 10) ...)`
- Imports: `(import "mod_name" (as "alias"))` with `(vis public)` / `(vis private)` and qualified `alias::symbol` calls/types
- Structs: `(struct "Name" (vis public|private) (fields (f1 T1) ...))`
- Extern C FFI: `(extern "ex:name" (name "c_sym") (params ...) (ret T) (effects ...))`
- Functions: `(fn "fn:name" (name "name") (export_c true|false) (vis public|private) (params ...) (ret T) (effects ...) (requires ...) (ensures ...) (body ...))`

### 3.3 Supported Statements & Expressions
- **Bindings & Control Flow:** `(let name T init)`, `(set lhs expr)` (where `lhs` is local var or `(field ...)`), `(if cond (then ...) (else ...))`, `(while cond (invariant ...) (decreases ...) (body ...))`, `(ret expr)` / `(ret)`
- **Literals & Casts:** `(i32 N)`, `(i64 N)`, `(u8 N)`, `(u32 N)`, `(u64 N)`, `(bool true|false)`, `(str "...")` (yielding `(slice u8)`), `(cast T expr)`
- **Operators:** `add`, `sub`, `mul`, `div`, `%`, `eq`, `neq`, `lt`, `lte`, `gt`, `gte`, `and`, `or`, `not`, `&`, `|`, `^`, `<<`, `>>`, unary `neg`
- **Aggregates & References:** `(var x)`, `(ref x)`, `(mut_ref x)`, `(deref e)`, `(struct_init "Name" e1 ...)`, `(field e fname)`, `(var_addr_mut x)`, `(ok T E e)`, `(err T E e)`, `(is_ok e)`, `(unwrap_ok e)`, `(unwrap_err e)`
- **Slices & Buffers:** `(slice_len s)`, `(slice_index s idx)`, `(slice_set s idx val)`, `(subslice s off len)`, `(slice_eq a b)`, `(stack_buf_zero u8 N)`, `(buf_as_slice b)`, `(buf_as_mut_slice b)`
- **Vectors:** `(vec_new T)`, `(vec_len v)`, `(vec_push v elem)`, `(vec_borrow v idx)`, `(vec_borrow_mut v idx)`, `(vec_set v idx elem)`, `(vec_as_slice v)`, `(vec_extend_slice v slice)`
- **Calls:** `(call "fn_name" arg1 ...)` and qualified `(call "alias::fn_name" arg1 ...)`

### 3.4 Explicitly Deferred to Phase 2
Generics (`type_params`/`type_app`), user `enum`/`match` (tagged AST nodes in Phase 1 use explicit `tag: i32` struct fields + flat arena indices), `f32`/`f64`, `GlobalDecl`, `box`/`arena`/`buf`, `mutex`/`rwlock`/`condvar`/`arc`/`atomic`/`thread_handle`/`spawn`/`join`, Lite3/JSON AST codecs, IFDS taint/typestate/concurrency analyses, and `test`/`mutate` declarations.

---

## 4. Arena-Indexed IR Architecture

To avoid recursive heap pointers, complex cyclic lifetimes, and pointer-order nondeterminism, `telos_self` represents all parsed modules in **contiguous, flat `vec<T>` arenas** indexed by `i32` handles (`-1` = none/invalid):

| Arena | Element Type | Purpose |
| :--- | :--- | :--- |
| `StringPool` | `vec<u8>` + `StrSpan { off: i32, len: i32 }` | Zero-copy identifier, string literal, and diagnostic storage |
| `TypeArena` | `vec<IrType>` (`kind`, `elem_tid`, `err_tid`, `struct_mod`, `struct_idx`, `fixed_len`) | Flat internable type descriptors |
| `ExprArena` | `vec<IrExpr>` (`kind`, `i64_val`, `span`, `type_id`, `a`, `b`, `c`, `list_off`, `list_len`, `line`, `col`) | Flat expression nodes; variadic args stored in `IndexList` |
| `StmtArena` | `vec<IrStmt>` (`kind`, `span`, `type_id`, `a`, `b`, `c`, `list_off`, `list_len`, `line`, `col`) | Flat statement nodes (`let`, `set`, `if`, `while`, `ret`, `expr`) |
| `IndexList` | `vec<i32>` | Contiguous child index slices for blocks, call args, struct init fields, invariants |
| `DeclArena` | `vec<IrStruct>`, `vec<IrField>`, `vec<IrExtern>`, `vec<IrFn>`, `vec<IrParam>`, `vec<IrImport>` | Module declarations & symbol tables |
| `WorkspaceIr` | `vec<IrModule>` + `topo_order: vec<i32>` | Whole-workspace container holding all arenas and import order |
| `DiagList` | `vec<Diag>` | Fail-closed structured error/counterexample diagnostics |

Every arena lookup is a single bounds-checked `vec_borrow(arena, idx)` whose `0 <= idx < vec_len(arena)` invariant is directly provable by Z3.

---

## 5. 10-Module Acyclic Architecture (`project_telos/self/`)

```mermaid
flowchart TD
    SHIM_C["shim/telos_host_shim.c (~150 LOC C11)<br/>LLVM-C emit · Z3-C check · POSIX I/O · argv · cc/ar"]
    M1["1. telos_sh_shim.telos<br/>extern C FFI bindings"]
    M2["2. telos_sh_buf.telos<br/>ByteBuf, StringPool, int/hex format, FNV-1a"]
    M3["3. telos_sh_ir.telos<br/>Arena IR structs, WorkspaceIr, Diag constructors"]
    M4["4. telos_sh_lexer.telos<br/>Zero-copy S-expr tokenizer + line/col spans"]
    M5["5. telos_sh_parser.telos<br/>S-expr AST parser + telos.workspace.json loader + topo sort"]
    M6["6. telos_sh_typecheck.telos<br/>Cross-module resolution, types, visibility, effects, returns"]
    M7["7. telos_sh_borrow.telos<br/>Lexical affine ownership, borrows, LIFO vec drop schedule"]
    M8["8. telos_sh_vc.telos<br/>Deterministic SMT-LIB2 VC generator + Z3-C barrier"]
    M9["9. telos_sh_codegen.telos<br/>Deterministic LLVM 18 .ll IR + C ABI .h emitter"]
    M10["10. telos_sh_main.telos<br/>CLI driver: verify, build, ws build, --version"]

    SHIM_C --> M1
    M1 --> M2
    M2 --> M3
    M3 --> M4
    M4 --> M5
    M5 --> M6
    M5 --> M7
    M6 --> M8
    M7 --> M8
    M8 -- "VerifiedToken (0 failed VCs)" --> M9
    M9 --> M10
```

### 5.1 Host Runtime Shim Contract (`self/shim/telos_host_shim.c`)
Exposes 11 `extern` C11 helper functions with flat pointer+length arguments (no C structs crossing FFI; `main(argc, argv)` itself lives in `telos_sh_main.telos` as `(export_c true)`):
1. `telos_sh_set_argv(argc: i32, argv: raw_ptr) -> void`, `telos_sh_argc() -> i32`, and `telos_sh_argv_copy(idx: i32, out_ptr: raw_ptr, out_cap: i64) -> i64`
2. `telos_sh_read_file(path_ptr: raw_ptr, path_len: i64, out_ptr: raw_ptr, out_cap: i64) -> i64` (returns file size needed if `out_cap == 0`, `<0` on error)
3. `telos_sh_write_file(path_ptr: raw_ptr, path_len: i64, data_ptr: raw_ptr, data_len: i64) -> i32`
4. `telos_sh_stderr_write(ptr: raw_ptr, len: i64) -> void` and `telos_sh_stdout_write(ptr: raw_ptr, len: i64) -> void`
5. `telos_sh_z3_check_smt2(smt_ptr: raw_ptr, smt_len: i64, timeout_ms: i32, model_ptr: raw_ptr, model_cap: i64, model_len_out: raw_ptr) -> i32` (`0=UNSAT`, `1=SAT`, `2=UNKNOWN`, `<0=ERROR`)
6. `telos_sh_llvm_emit_object(ll_ptr: raw_ptr, ll_len: i64, opt_level: i32, out_path_ptr: raw_ptr, out_path_len: i64, err_ptr: raw_ptr, err_cap: i64) -> i32`
7. `telos_sh_link_archive(obj_path_ptr: raw_ptr, obj_path_len: i64, out_a_ptr: raw_ptr, out_a_len: i64) -> i32` (runs `ar rcs`)
8. `telos_sh_link_exe(args_buf_ptr: raw_ptr, args_buf_len: i64) -> i32` (runs `cc` via `fork`/`execvp` with NUL-delimited argv buffer; zero shell interpolation)

### 5.2 Module Responsibilities & Interfaces
- **`telos_sh_buf`:** Z3-verified byte append helpers (`buf_push_str`, `buf_push_i64`, `buf_push_u64`, `buf_push_u8`, `pool_intern`, `span_eq`, `span_hash_fnv64`).
- **`telos_sh_ir`:** Defines all arena node structs, tag constants (`TY_*`, `EX_*`, `ST_*`, `EFF_*`, `DIAG_*`), and `WorkspaceIr` initialization/query helpers.
- **`telos_sh_lexer`:** Single-pass scanner emitting `vec<Token>` (`TOK_LPAREN`, `TOK_RPAREN`, `TOK_IDENT`, `TOK_STRING`, `TOK_INT`, `TOK_EOF`), handling `;` line comments and string escapes (`\"`, `\\`, `\n`, `\t`, `\r`) with Z3 termination proof (`pos` strictly increases).
- **`telos_sh_parser`:** Parses `(module ...)` S-expressions into `IrModule` arenas using bounded recursion/explicit work stacks; parses `telos.workspace.json` (`modules[]` name/path pairs) and computes deterministic Kahn's topological sort over `(import ...)` edges (rejecting cycles with `ImportCycle`).
- **`telos_sh_typecheck`:** Resolves struct/extern/fn symbols across imports, enforces `public`/`private` visibility, types every `IrExpr`/`IrStmt` (recording resolved `type_id` in place), checks definite returns on all paths, and enforces transitive effect containment (`callee.effects ⊆ caller.effects`).
- **`telos_sh_borrow`:** Tracks local ownership state (`Live`, `Moved`, `ImmutBorrowed`, `MutBorrowed`), rejects `UseAfterMove`, `UseAfterMoveInLoop`, `BorrowConflict`, `MoveOutOfBorrow`, and `EscapingBorrow`, and records `DropEntry { stmt_idx, var_slot }` for deterministic LIFO cleanup of owned `vec<T>` locals on scope exit and early `ret`.
- **`telos_sh_vc`:** Translates each verified-typed function into deterministic `QF_BV` SMT-LIB2 queries:
  - Maps `i64`/`u64` → `(_ BitVec 64)`, `i32`/`u32` → `(_ BitVec 32)`, `u8` → `(_ BitVec 8)`, `bool` → `Bool`, `slice`/`vec` length → symbolic non-negative `(_ BitVec 64)` (`bvsge len #x0000000000000000`).
  - Performs path-sensitive SSA versioning across `let`, `set`, and `if`/`else` branches.
  - Emits VC assertions (negated goal checked for `UNSAT`) for:
    1. Signed arithmetic overflow (`bvadd`/`bvsub`/`bvmul` checked via 65-bit / 33-bit sign-extended equivalence) and `div`/`%` divisor `!= 0` (plus `INT_MIN / -1`),
    2. `slice_index`, `slice_set`, `subslice`, `vec_borrow`, `vec_borrow_mut`, `vec_set` bounds (`0 <= idx < len`),
    3. Callee `requires` preconditions at call sites and callee `ensures` assumptions after calls (modular verification),
    4. `while` loop `invariant` base case (before loop), inductive preservation (body assumes `invariant ∧ cond` and proves `invariant'`), and `decreases` (`measure >= 0` and `measure' < measure`),
    5. Function `ensures` postconditions at every `ret`.
  - Records `VerifiedToken { ok: bool, vc_passed: i64, loops_proved: i64, bounds_proved: i64, overflow_proved: bool }`. Fails closed on any `SAT` or `UNKNOWN`.
- **`telos_sh_codegen`:** Requires `VerifiedToken.ok == true`. Emits one merged, deterministic LLVM 18 `.ll` module for the entire workspace:
  - Target triple `x86_64-unknown-linux-gnu` + matching data layout.
  - Named struct definitions (`%struct.<mod>__<Name>`, `%telos.slice.u8 = type { ptr, i64 }`, `%telos.vec.<T> = type { ptr, i64, i64 }`, `%telos.result.<T>.<E>`).
  - External libc declarations (`malloc`, `realloc`, `free`, `memcpy`, `memcmp`, `memset`) + user `(extern ...)` declarations.
  - Proof-powered IR attributes: `nsw` on overflow-proved signed `add`/`sub`/`mul`, `noalias nonnull` on `mut_ref`, `readonly nonnull` on `ref`, `inbounds` on verified GEPs, `memory(none) willreturn nounwind` on `pure` functions.
  - Deterministic LIFO `free()` drops for owned `vec<T>` locals driven by `telos_sh_borrow`'s drop table.
  - C11/C++20 `.h` header emission for `(export_c true)` functions.
- **`telos_sh_main`:** Parses CLI flags (`--version`, `verify`, `build`, `ws build`, `--dir`, `--input`, `--emit-ir`, `--emit-obj`, `--emit-lib`, `--emit-header`, `--emit-exe`, `-O0|-O2|-O3`, `-l`, `-L`, `--link-obj`), drives the pipeline, prints structured diagnostics, and returns `0` on success / `1` on verification or build error.

---

## 6. Bootstrap Fixed-Point Pipeline & Verification Gate

CMake (`project_telos/CMakeLists.txt`) exposes `option(TELOS_BUILD_SELF_HOST "Build and verify 3-stage self-hosting Telos compiler" OFF)`:

1. **Shim object:** Compile `self/shim/telos_host_shim.c` with `cc -O2 -I/usr/lib/llvm-18/include` → `build/self_host/telos_host_shim.o`.
2. **Stage-0 → Stage-1:**
   ```bash
   telos ws build --dir project_telos/self -O2 \
     --emit-exe build/self_host/telos_stage1 \
     --link-obj build/self_host/telos_host_shim.o \
     -L/usr/lib/llvm-18/lib -lLLVM-18 -lz3
   ```
   *(Stage-0 C++ verifies every module of `self/` with Z3 before emitting `telos_stage1`.)*
3. **Stage-1 → Stage-2:**
   ```bash
   telos_stage1 ws build --dir project_telos/self -O2 \
     --emit-ir  build/self_host/stage2.ll \
     --emit-obj build/self_host/stage2.o \
     --emit-exe build/self_host/telos_stage2 \
     --link-obj build/self_host/telos_host_shim.o \
     -L/usr/lib/llvm-18/lib -lLLVM-18 -lz3
   ```
   *(Stage-1 self-verifies all 10 modules of `self/` using its own SMT-LIB2 Z3 VC prover!)*
4. **Stage-2 → Stage-3:**
   ```bash
   telos_stage2 ws build --dir project_telos/self -O2 \
     --emit-ir  build/self_host/stage3.ll \
     --emit-obj build/self_host/stage3.o \
     --emit-exe build/self_host/telos_stage3 \
     --link-obj build/self_host/telos_host_shim.o \
     -L/usr/lib/llvm-18/lib -lLLVM-18 -lz3
   ```
5. **Hard Fixed-Point CTest Assertions (`test_telos_self_host`):**
   - `sha256(stage2.ll) == sha256(stage3.ll)` (bit-for-bit identical LLVM 18 IR)
   - `sha256(stage2.o)  == sha256(stage3.o)`  (bit-for-bit identical native ELF object)
   - Differential correctness suite: valid `Telos-SH` programs compiled by `telos_stage2` produce identical exit codes/outputs to Stage-0 C++ `telos`; invalid programs (parse error, type mismatch, visibility error, effect violation, `UseAfterMove`, `BorrowConflict`, `SignedOverflow`, `DivByZero`, `SliceOutOfBounds`, `ContractViolation`, bad loop `decreases`) are rejected fail-closed with matching error codes by both Stage-0 and `telos_stage2`.

---

## 7. Phased Implementation Waves (Phase 1)

| Wave | Modules & Deliverables | Verification Gate |
| :--- | :--- | :--- |
| **Wave 1: Foundation & Frontend** | `telos_host_shim.c`, `telos_sh_shim`, `telos_sh_buf`, `telos_sh_ir`, `telos_sh_lexer`, `telos_sh_parser` | Stage-0 Z3 verifies all 5 modules (0 diagnostics); parses all `self/` modules + malformed syntax rejection tests |
| **Wave 2: Static Semantics** | `telos_sh_typecheck`, `telos_sh_borrow` | Stage-0 Z3 verifies both modules; differential tests vs Stage-0 covering imports, visibility, effects, moves, borrows, drop schedules |
| **Wave 3: Formal Z3 Barrier** | `telos_sh_vc` | Stage-0 Z3 verifies `telos_sh_vc`; differential VC suite proving valid contracts/loops/bounds (`UNSAT`) and rejecting overflow/OOB/bad-decreases (`SAT` + model) |
| **Wave 4: Codegen, CLI & Fixed Point** | `telos_sh_codegen`, `telos_sh_main`, CMake `TELOS_BUILD_SELF_HOST`, `test_telos_self_host` | **Stage-0 → Stage-1 → Stage-2 → Stage-3** succeeds end-to-end with `sha256(stage2.ll) == sha256(stage3.ll)` and `sha256(stage2.o) == sha256(stage3.o)` |

---

## 8. Risks & Mitigations

- **Stage-0 compiler edge cases surfaced by writing a real compiler in Telos:** Writing `self/` is the ultimate stress test of Stage-0 (`project_telos`). Any genuine Stage-0 bug uncovered (e.g., nested `vec<Struct>` borrow/drop handling or Z3 timeout on large loops) will be fixed cleanly in Stage-0 with a regression test in `project_telos/tests/` and mirrored in `self/`.
- **Z3 proof latency during self-compilation:** Keep functions in `self/` small and modular with explicit loop `invariant`/`decreases` clauses (proven effective across Morphe, MorpheKV, MorpheKVG, and LithOS — keeping Z3 queries under ~10–50ms each so full self-verification completes in seconds).
- **SysV x86_64 C-ABI alignment on `slice`/`vec`/`result`:** All `telos_host_shim.c` entry points accept only flat `(ptr, len)` scalar pairs — avoiding struct-by-value ABI edge cases across C/Telos boundaries — while internal whole-workspace `.ll` functions share one uniform LLVM 18 type layout.
