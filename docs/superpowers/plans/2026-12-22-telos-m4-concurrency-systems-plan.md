# Project Telos — Milestone 4 (`v0.4`) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Deliver Milestone 4 (`v0.4.0`) of `project_telos`: M3 review housekeeping, additive `TelosIR` v0.4 (`u32`/`u64`/`f32`/`f64`, bitwise/rem/cast, `mut_slice<T>`/`box<T>`/`buf<T>`, `GlobalDecl`, `mutex<T>`/`atomic<T>`/`thread_handle<R>`, `WithLock`/`Spawn`/`Join`/`SliceSet`), Must-Join & Pinned-Borrow data-race-free borrow checking, Z3 bitwise/shift/FP/buffer VCs, `insight::ConcurrencyAnalyzer` static deadlock & double-lock verification, zero-runtime LLVM 18.1.3 lowering (inline hardware atomics, inline `pthread_mutex` + deterministic LIFO RAII drop, zero-malloc stack-trampoline `pthread_create`/`pthread_join`, C11/C++20 `.h`), and CLI/MCP/E2E integration.

**Architecture:** Extend `telos_ir` additively (`ir_version: 1 | 2 | 3 | 4`) with fixed-width numerics, mutable/owned buffers, `GlobalDecl`, and concurrency AST nodes, while enforcing `Send`/`Sync` rules, Must-Join `ThreadHandle<R>`, and Pinned-Borrow exclusion in `TelosTypeChecker` + `TelosBorrowChecker`. Extend `telos_verify` (still zero LLVM) with exact `QF_BV` shift/unsigned/bitwise + Z3 IEEE-754 FP + `SliceSet`/`BufAlloc` VCs in `TelosVcProver`, canonical lock/unlock/spawn lowering in `GraphLowerer`, and Stage 3c `insight::ConcurrencyAnalyzer` deadlock/double-lock/race gating in `TelosVerifier::verify`. Extend `telos_llvm` with zero-runtime native lowering (inline LLVM atomics, Linux x86-64 `[5 x i64]` `pthread_mutex_t`, zero-malloc stack trampolines for `spawn`/`join`, live-flag LIFO RAII drop for `Box`/`Buf`/`Mutex`, and C11/C++20 `.h` emission), then wire `--no-strict-concurrency` and `-pthread` linking across `src/cli/`.

**Architecture Diagram:**

```mermaid
graph TD
    subgraph CLI["src/cli/ (9 Subcommands · 10 MCP Tools)"]
        CMDS["cli_commands: + --no-strict-concurrency · patch strictness · -pthread auto-link"]
        MCP["mcp_server: + strict_concurrency on verify & mutate_audit"]
    end

    subgraph IR["telos_ir (ir_version 1 | 2 | 3 | 4)"]
        AST["ir.{hpp,cpp}: GlobalDecl · u32/u64/f32/f64 · Bitwise/Cast · mut_slice/box/buf · mutex/atomic/thread_handle"]
        CODEC["codec_lite3.cpp · codec_sexpr.cpp (Bijective JSON/Lite3/S-Expr)"]
        TC["typecheck.cpp (+ Iterative Cycle DFS · GlobalDecl · Send/Sync Spawn · AtomicOrder)"]
        BC["borrow_check.cpp (+ Affine Box/Buf/Mutex · Must-Join ThreadHandle · Pinned Borrows)"]
        AST --> CODEC
        AST --> TC --> BC
    end

    subgraph VER["telos_verify (Zero LLVM Dependency)"]
        GL["graph_lower.cpp (+ Global/Local Locks · WithLock lock/unlock · Spawn edges)"]
        INS["insight_analysis: IFDS Uninit · IFDS Taint · IDE Typestate · ConcurrencyAnalyzer · GraphStats · SDGSlicer"]
        VC["vc_prover.cpp (+ u32/u64/Bitwise/ShiftOutOfRange · Z3 FP f32/f64 · SliceSet/BufAlloc · WithLock Havoc)"]
        VTM["VerifiedTelosModule (Private Constructor Barrier)"]
        GL --> INS --> VTM
        VC --> VTM
    end

    subgraph LLVM["telos_llvm (LLVM 18.1.3 — Zero-Runtime Native)"]
        CG["llvm_codegen.cpp + c_header_emitter.cpp: Inline Atomics · pthread_mutex · Zero-Malloc Spawn/Join · LIFO RAII Drop · mut_slice noalias/inbounds"]
        OUT["ORC LLJIT · Self-Contained ELF (-pthread) · C11/C++20 .h"]
        CG --> OUT
    end

    CLI --> IR --> VER --> LLVM
```

**Tech Stack:** C++20, CMake >= 3.25, `project_insight` (`INSIGHT_ANALYSIS_ONLY=ON`: `insight_graph` + `insight_analysis` including `ConcurrencyAnalyzer`), `project_dendron` (`dendron_synth`, `lite3-cpp`), Z3 C++ API (`/usr/include/z3++.h`, `QF_BV` + `fpa_sort`), `nlohmann_json`, LLVM 18.1.3 (`PassBuilder`, ORC `LLJIT`, hardware atomics), Linux x86-64 POSIX `pthread`.

## Global Constraints

- **Zero Clang inside `project_telos`**: Never call `find_package(Clang)`, never include Clang headers, never link `libclang*`. `ldd build/telos` MUST contain zero `clang` libraries. External `clang-18`/`cc` is spawned ONLY in parity tests via `fork`/`execvp`.
- **Zero LLVM inside `telos_ir` & `telos_verify`**: `nm -u build/libtelos_verify.a` MUST contain zero `llvm` symbols.
- **Zero modifications to `project_insight` or `project_dendron`**: Consumed strictly read-only. Keep `project_insight/features_capabilities.md` untouched/untracked.
- **Zero custom Telos runtime library**: Emitted `.o` files link only standard `libc` + `-pthread`.
- **100% Milestones 1–3 Backward Compatibility**: `ir_version: 1 | 2 | 3` outputs stay byte-for-byte compatible, and Milestone 1's 3-Layer Clang-18 `Hello, World!` bit-for-bit `.text` + `.rodata` SHA-256 parity gate MUST remain green after every task.
- **Zero Warnings**: Every target compiles cleanly with `-Wall -Wextra` and zero compiler warnings.
- **Type-Enforced Verification Barrier**: `VerifiedTelosModule` retains its private constructor (`friend class TelosVerifier;`); every `TelosLlvmBackend` entry point accepts ONLY `const VerifiedTelosModule&`.

---

### Task 0: Milestone 3 Review Housekeeping

**Files:**
- Modify: `include/telos/verifier.hpp:25-55` (add `bool paths_truncated = false;` on `TelosVerificationReport` and doc comment on `TelosVerifyOptions::require_zero_spec_ambiguity`)
- Modify: `src/verify/verifier.cpp` (populate `report.paths_truncated = test_audit.coverage.truncated;`)
- Modify: `src/cli/cli_common.cpp` (emit `"paths_truncated": r.paths_truncated` in `report_to_json`)
- Modify: `src/ir/typecheck.cpp:535-590` (replace recursive `validate_type_decls` DFS with an explicit iterative stack)
- Modify: `src/cli/cli_commands.cpp:415-465` (add `--no-strict-taint` and `--no-strict-typestate` to `cmd_patch`)
- Modify: `src/cli/mcp_server.cpp:128-135,380-390` (update `"Telos IR v1 JSON Schema"` wording to `"Telos IR v1/v2/v3 JSON Schema (telos.ir.v1)"`)
- Modify: `tests/test_telos_verify.cpp` & `tests/test_telos_ir.cpp`

**Interfaces:**
- Consumes: existing `PathCoverageReport::truncated`, `TelosVerificationReport`, `TelosTypeChecker`.
- Produces: `TelosVerificationReport::paths_truncated`, stack-safe iterative `validate_type_decls`, `--no-strict-taint`/`--no-strict-typestate` on `telos patch`.

- [ ] **Step 1: Add failing tests for `paths_truncated` in `tests/test_telos_verify.cpp` and deep non-cyclic struct chain in `tests/test_telos_ir.cpp`**

Add a test in `tests/test_telos_verify.cpp` verifying `outcome.report.paths_truncated == true` on a 7-boolean-branch function (> 64 paths) and `false` on a small function, plus a test in `tests/test_telos_ir.cpp` checking a 200-struct linear chain (`S0 -> S1 -> ... -> S199`) passes `TelosTypeChecker` cleanly without stack overflow and detects a cycle at the end (`S199 -> S0` -> `RecursiveType`).

- [ ] **Step 2: Run build to confirm `paths_truncated` fails to compile**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_verify -j$(nproc)`
Expected: FAIL — `struct telos::TelosVerificationReport` has no member named `paths_truncated`.

- [ ] **Step 3: Implement Task 0 housekeeping items**

1. Add `bool paths_truncated = false;` to `TelosVerificationReport` and document `require_zero_spec_ambiguity` in [include/telos/verifier.hpp](file:///home/darkfell/dev/project_telos/include/telos/verifier.hpp).
2. Populate `report.paths_truncated = test_audit.coverage.truncated;` in [src/verify/verifier.cpp](file:///home/darkfell/dev/project_telos/src/verify/verifier.cpp) and emit `"paths_truncated"` in `report_to_json` in [src/cli/cli_common.cpp](file:///home/darkfell/dev/project_telos/src/cli/cli_common.cpp).
3. Replace the recursive `dfs` lambda in `validate_type_decls` ([src/ir/typecheck.cpp](file:///home/darkfell/dev/project_telos/src/ir/typecheck.cpp#L539-L585)) with an explicit `std::vector<Frame>` iterative 3-color DFS (`0 = unvisited, 1 = on-stack, 2 = done`).
4. Add `--no-strict-taint` and `--no-strict-typestate` flag parsing to `cmd_patch` in [src/cli/cli_commands.cpp](file:///home/darkfell/dev/project_telos/src/cli/cli_commands.cpp#L417-L458).
5. Update stale `"Telos IR v1 JSON Schema"` wording in [src/cli/mcp_server.cpp](file:///home/darkfell/dev/project_telos/src/cli/mcp_server.cpp#L130) & [L384](file:///home/darkfell/dev/project_telos/src/cli/mcp_server.cpp#L384).

- [ ] **Step 4: Build & run all 9 CTest suites**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure
```
Expected: 9/9 CTest suites PASS, 0 warnings.

- [ ] **Step 5: Commit Task 0**

```bash
git -C /home/darkfell/dev/project_telos add include/telos/verifier.hpp src/verify/verifier.cpp src/ir/typecheck.cpp src/cli/cli_common.cpp src/cli/cli_commands.cpp src/cli/mcp_server.cpp tests/test_telos_verify.cpp tests/test_telos_ir.cpp
git -C /home/darkfell/dev/project_telos commit -m "refactor(telos): M3 housekeeping — paths_truncated, iterative type-cycle DFS, patch strictness flags"
```

---

### Task 1: Additive `TelosIR` v0.4, Tri-Format Bijective Codecs, `TelosTypeChecker` & `TelosBorrowChecker`

**Files:**
- Modify: `include/telos/ir.hpp` & `src/ir/ir.cpp` (`TypeKind::{U32, U64, F32, F64, MutSlice, Box, Buf, Mutex, Atomic, ThreadHandle}`, `EffectBits::Thread = 1u << 6`, `MemoryOrder`, `GlobalDecl`, `TelosModule::globals`, `TelosPatch::{upsert_globals, remove_global_ids}`, `UnaryOp::BitNot`, `BinaryOp::{Rem, BitAnd, BitOr, BitXor, Shl, Shr}`, 16 new `Expr` variants, 3 new `Stmt` variants, factories, `uses_v4_features`)
- Modify: `src/ir/codec_lite3.cpp` & `src/ir/codec_sexpr.cpp` (`ir_version: 1 | 2 | 3 | 4`, tri-format JSON/direct-Lite3/canonical-S-expr bijection including bit-exact float round-trip, `kMaxTypeDepth`/`kMaxIrDepth`/`kMaxWireBytes` bounds, `TelosPatch` globals, updated `sexpr_grammar_spec()`)
- Modify: `src/verify/synth_profile.cpp` (update Draft-2020-12 JSON Schema for `ir_version: 1 | 2 | 3 | 4` & all v4 constructs)
- Modify: `src/ir/typecheck.cpp` (`GlobalDecl` validation, `u32`/`u64`/`f32`/`f64`, bitwise/rem/cast, `MutSlice` second-class borrow rules, `BoxNew`/`BufAlloc`/`BufLen`/`BufAsSlice`/`BufAsMutSlice`/`SliceSet`, `MutexNew`/`AtomicNew`/`AtomicLoad`/`AtomicStore`/`AtomicFetchAdd`/`AtomicCas` ordering legality, `WithLock`, `Spawn` `Send`/`Sync` rejecting `MutRef`/`MutSlice` -> `DataRaceHazard`, `Join`, `EffectBits::Thread`)
- Modify: `src/ir/borrow_check.cpp` (affine `Box`/`Buf`/`Mutex`/`Atomic`/`ThreadHandle`/`MutSlice`, `BufAsMutSlice`/`BufAsSlice` call-site aliasing exclusivity, `CannotMoveGlobal`, **Must-Join `ThreadHandle` Law** -> `UnjoinedThread`, **Pinned-Borrow Law** -> `SpawnedBorrowConflict`, forbidding `ThreadHandle` in returns/aggregates/boxes)
- Modify: `src/verify/verifier.cpp` (`apply_and_verify_patch` handling `upsert_globals`/`remove_global_ids`)
- Modify: `src/verify/graph_lower.cpp`, `src/verify/vc_prover.cpp`, `src/verify/test_engine.cpp`, `src/verify/mutator.cpp`, `src/codegen/llvm_codegen.cpp`, `src/codegen/c_header_emitter.cpp`, `src/codegen/codegen_internal.hpp` (clean warning-free v4 switch/visit fallbacks prior to Tasks 2–4)
- Modify: `tests/test_telos_ir.cpp`, `tests/test_telos_borrow.cpp`, `tests/test_telos_verify.cpp`

**Interfaces:**
- Consumes: `TelosIR` v0.3, `TelosTypeChecker`, `TelosBorrowChecker`.
- Produces: Complete `TelosIR` v0.4 AST + tri-format codecs + typecheck + Must-Join / Pinned-Borrow / Data-Race-Free borrow checker ready for Tasks 2–4.

- [ ] **Step 1: Add failing v0.4 codec, typecheck, and borrow-check tests to `tests/test_telos_ir.cpp` and `tests/test_telos_borrow.cpp`**

Add tests covering:
1. Full v0.4 tri-format bijection (JSON ↔ direct Lite3 ↔ canonical S-expr) including `GlobalDecl`, `u32`/`u64`/`f32`/`f64` (including negative zero / fractional / extreme values), bitwise ops, `cast`, `mut_slice`, `box`, `buf`, `mutex`, `atomic` (all 5 `MemoryOrder`s), `thread_handle`, `with_lock`, `spawn`, `join`, `slice_set`, and `TelosPatch` global upsert/remove — plus verifying v1/v2/v3 wire compatibility!
2. `TelosTypeChecker` rules: bare non-mutex/non-atomic `GlobalDecl` rejected; `MutSlice` in `Let`/return/aggregate rejected (`EscapingBorrow`/`BorrowInAggregate`); `Spawn` passing `mut_ref` or `mut_slice` rejected (`DataRaceHazard`); `AtomicCas` with invalid `failure_order` (`Release` or stronger than `success_order`) rejected (`InvalidMemoryOrder`); recursive struct through `Box<Self>` allowed (pointer-indirected)!
3. `TelosBorrowChecker` rules:
   - `UnjoinedThread`: spawning `let t = spawn(...)` and returning or exiting scope without `join(t)`, OR joining only in `then` branch of an `If` (`MaybeJoined`), OR overwriting `t` before joining, OR spawning inside a `While` loop without joining!
   - `SpawnedBorrowConflict`: mutating (`Assign`/`FieldSet`/`SliceSet`/`BorrowMut`/`BufAsMutSlice`) or moving a local variable while a live `thread_handle` pins it via `borrow(x)` or `buf_as_slice(b)` — AND verifying that mutation succeeds cleanly AFTER `join(t)` AND that `WithLock(m)` / `AtomicFetchAdd(a)` on a shared `Mutex`/`Atomic` IS allowed while pinned!
   - `MutSlice` `BorrowConflict`: `call(f, buf_as_mut_slice(b), buf_as_slice(b))` and double `buf_as_mut_slice(b)` rejected!
   - `CannotMoveGlobal`: attempting to move a `GlobalDecl` `mutex`/`atomic` by value rejected!

- [ ] **Step 2: Build `test_telos_ir` to confirm v4 symbols fail to compile**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_ir -j$(nproc)`
Expected: FAIL — `TypeKind::U32`, `GlobalDecl`, `EffectBits::Thread`, etc. do not exist yet.

- [ ] **Step 3: Implement `TelosIR` v0.4 AST, tri-format codecs, and JSON Schema**

1. Add all new `TypeKind`s, `EffectBits::Thread`, `MemoryOrder`, `GlobalDecl`, `UnaryOp::BitNot`, `BinaryOp::{Rem, BitAnd, BitOr, BitXor, Shl, Shr}`, 16 `Expr` variants, 3 `Stmt` variants, factories, `uses_v4_features`, and exact bit-level `operator==` for `LitF32`/`LitF64` (`std::memcmp` or `std::bit_cast<uint32_t/uint64_t>`) in `include/telos/ir.hpp` & `src/ir/ir.cpp`.
2. Implement JSON, direct Lite3 (with pre-write `check_encode_size_l3` and `kMaxTypeDepth`/`kMaxIrDepth` bounds), and canonical S-expr codecs in `src/ir/codec_lite3.cpp` & `src/ir/codec_sexpr.cpp` (preserving `mod.ir_version` verbatim for strict bijection; using exact round-trip formatting for `LitF32`/`LitF64` via `std::to_chars`, and bit-preserving encoding for non-finite floats if needed).
3. Update `sexpr_grammar_spec()` and `build_telos_json_schema()` (`ir_version.enum = [1, 2, 3, 4]`) in `src/verify/synth_profile.cpp`.

- [ ] **Step 4: Implement `TelosTypeChecker` & `TelosBorrowChecker` v0.4 extensions + clean downstream fallbacks**

1. Implement all v4 typing, `GlobalDecl`, `EffectBits::Thread`/`Lock`/`Alloc`/`WriteMem`, `AtomicCas` ordering checks, `WithLock`, `Spawn` `Send`/`Sync` (`DataRaceHazard`), and `Join` checks in `src/ir/typecheck.cpp`.
2. Implement affine `Box`/`Buf`/`Mutex`/`Atomic`/`ThreadHandle`/`MutSlice`, `BufAsSlice`/`BufAsMutSlice` call-site aliasing exclusivity, `CannotMoveGlobal`, `UnjoinedThread` (across scope exit, `Return`, `If`/`Match` joins, `While` back-edges, `Assign` overwrite), and `SpawnedBorrowConflict` (tracking `pinned_by_handle` per variable, exempting `Mutex`/`Atomic` synchronized ops!) in `src/ir/borrow_check.cpp`.
3. Handle `upsert_globals`/`remove_global_ids` in `TelosVerifier::apply_and_verify_patch` (`src/verify/verifier.cpp`) and add warning-free v4 switch/visit fallbacks in downstream verify/codegen files.

- [ ] **Step 5: Build & run all 9 CTest suites**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure
```
Expected: 9/9 CTest suites PASS, 0 warnings, M1 3-Layer Clang-18 Hello World parity green.

- [ ] **Step 6: Commit Task 1**

```bash
git -C /home/darkfell/dev/project_telos add include/telos/ir.hpp src/ir/ src/verify/ src/codegen/ tests/test_telos_ir.cpp tests/test_telos_borrow.cpp tests/test_telos_verify.cpp
git -C /home/darkfell/dev/project_telos commit -m "feat(telos): additive TelosIR v0.4 numerics, mut_slice/box/buf, concurrency IR & Must-Join borrow checker"
```

---

### Task 2: Z3 Bitwise/Shift/FP/Buffer VCs + `insight::ConcurrencyAnalyzer` Static Deadlock & Double-Lock Verification

**Files:**
- Modify: `include/telos/verifier.hpp` (add `bool strict_concurrency = true;` on `TelosVerifyOptions`; `size_t concurrency_violations = 0;` on `TelosVerificationReport`)
- Modify: `src/cli/cli_common.cpp` (emit `"concurrency_violations"` in `report_to_json`)
- Modify: `src/verify/z3_common.hpp` (extend `z3_scalar_const`, `z3_scalar_literal`, `z3_model_to_scalar_expr`, `z3_val_to_witness_json`, `collect_modified_outer_vars_block` for `U32`/`U64`/`F32`/`F64`, `SliceSet`, `AtomicStore`, `WithLock`, `BufAsMutSlice`)
- Modify: `src/verify/vc_prover.cpp` (exact `QF_BV` `u32`/`u64`/bitwise/`Rem`/`ShiftOutOfRange`, IEEE-754 `f32`/`f64` `fpa_sort`, explicit `Cast`, `MutSlice`/`Buf` `SliceSet` bounds + `z3::store`, `BufAlloc` `NegativeAllocSize` + `buf_len(b) == len`, `BoxNew`/`Deref`, `WithLock` havoc, `Atomic*` sound over-approximation)
- Modify: `src/verify/graph_lower.cpp` (lower `GlobalDecl` mutex/atomic canonical `DataKind::Variable` nodes, `WithLock` lock/unlock BBs including early-return unlock before `ScopeExit`, `Spawn` interprocedural `CALLS`/`INVOKE_CALL` + `POINTS_TO` for borrowed mutexes, `SliceSet`/`BoxNew`/`BufAlloc`/`Atomic*`/`Join`)
- Modify: `src/verify/verifier.cpp` (wire Stage 3c `insight::ConcurrencyAnalyzer(lowered.graph, icfg, cfg).analyze()` → `ConcurrencyViolation`, honoring `strict_concurrency`)
- Modify: `CMakeLists.txt` (add `test_telos_concurrency` CTest executable linked against `telos_verify`)
- Create: `tests/test_telos_concurrency.cpp`

**Interfaces:**
- Consumes: `TelosIR` v0.4, `TelosBorrowChecker`, `src/verify/z3_common.hpp`, `insight::ConcurrencyAnalyzer` (`project_insight/include/insight/analysis/concurrency_analyzer.hpp`, read-only).
- Produces: `ShiftOutOfRange`, `NegativeAllocSize`, `SliceOutOfBounds` on `SliceSet`, `ConcurrencyViolation` (`DeadlockCycle`, `DoubleLock`, `UnbalancedLock`, `DataRaceHazard`) inside `TelosVerifier::verify`.

- [ ] **Step 1: Write failing tests in `tests/test_telos_concurrency.cpp` and register in `CMakeLists.txt`**

Create [tests/test_telos_concurrency.cpp](file:///home/darkfell/dev/project_telos/tests/test_telos_concurrency.cpp) testing:
1. **Bitwise & Shift VCs**:
   - `u32` bitwise mask/xor/shift with `requires s < 32u` → PASSES!
   - Unguarded `x << s` (or `x << 32u`) → FAILS with `code == "ShiftOutOfRange"` + concrete `witness_json`!
   - Unsigned `u64` remainder `a % b` without `b != 0u` → FAILS with `DivByZero`; with `requires b != 0u` → PASSES!
2. **IEEE-754 `f64` & `Cast` VCs**:
   - `f64` contract proof (`requires x == 2.0`, `ensures result == 4.0` for `x * 2.0`) and `cast<u64>(x)` widening proof → PASSES!
3. **`mut_slice<T>` & `buf<T>` VCs**:
   - `fill_slice(s: mut_slice<i32>, val: i32)` with `while (i < slice_len(s))` + invariant `0 <= i && i <= slice_len(s)` calling `slice_set(s, i, val)` → PASSES (`slice_bounds_proved >= 1`)!
   - Off-by-one `while (i <= slice_len(s))` with `slice_set(s, i, val)` → FAILS with `SliceOutOfBounds` + witness!
   - `buf_alloc<i32>(n)` without `requires n >= 0` → FAILS with `NegativeAllocSize`; with `requires n >= 0` + `Match` on `Ok(b)` indexing `b[0]` when `n > 0` → PASSES!
4. **`insight::ConcurrencyAnalyzer` Deadlock & Double-Lock Proofs**:
   - **AB/BA `DeadlockCycle` across 2 functions**: `GlobalDecl m_a: mutex<i64>`, `GlobalDecl m_b: mutex<i64>`; `fn worker_ab()` locks `m_a` then `m_b`; `fn worker_ba()` locks `m_b` then `m_a` → `TelosVerifier::verify` FAILS with `code == "ConcurrencyViolation"`, message mentioning `DeadlockCycle`, and `report.concurrency_violations >= 1`!
   - **Interprocedural AB/BA `DeadlockCycle`**: `f1` locks `m_a` and calls `helper_b` (locks `m_b`); `f2` locks `m_b` and calls `helper_a` (locks `m_a`) → FAILS with `ConcurrencyViolation`!
   - **Interprocedural `DoubleLock`**: `outer()` locks `m_a` and calls `inner()` which also locks `m_a` → FAILS with `ConcurrencyViolation` (`DoubleLock`)!
   - **Valid ordered lock hierarchy (`m_a -> m_b` in both functions) + early `return` inside `with_lock` + `spawn`/`join`** → PASSES (`report.concurrency_violations == 0`)!
   - **`strict_concurrency = false`** → succeeds while reporting `report.concurrency_violations >= 1`!

- [ ] **Step 2: Run build to confirm `test_telos_concurrency` fails to compile**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_concurrency -j$(nproc)`
Expected: FAIL — `strict_concurrency` and `concurrency_violations` do not exist yet.

- [ ] **Step 3: Implement Z3 v0.4 VCs (`src/verify/z3_common.hpp`, `src/verify/vc_prover.cpp`)**

Extend `z3_common.hpp` & `vc_prover.cpp` cleanly for:
- `U32`/`U64` (`bv32`/`bv64`, unsigned comparisons `ult`/`ule`/`ugt`/`uge`, `udiv`/`urem`, `lshr`, wrapping `+ - *`), signed `Rem` (`srem` + `DivByZero` + `SignedOverflow`), bitwise `& | ^ ~`, `Shl`/`Shr` with `ShiftOutOfRange` (`0 <= rhs < width`) + concrete witness.
- `F32`/`F64` via `ctx.fpa_sort<8, 24>()` / `ctx.fpa_sort<11, 53>()` (`RNE` rounding) for arithmetic & ordered comparisons.
- `Cast<T>` across integer widths, signed↔unsigned, bool↔int, and int↔float / float↔float.
- `MutSlice<T>` & `Buf<T>`: `{slice_len: bv64 >= 0, slice_data: Array<bv64, elem>}`; `SliceSet` proves `0 <= idx < len` (`SliceOutOfBounds`) and updates `slice_data = z3::store(slice_data, idx_64, val)`; `BufAlloc` proves `len >= 0` (`NegativeAllocSize`) and sets `Ok` payload `slice_len == len_64`; `BufAsSlice`/`BufAsMutSlice` propagate `{slice_len, slice_data}` and `BufAsMutSlice` havocs `slice_data` on calls (preserving `slice_len`!).
- `BoxNew(val)` wraps `val` in `Ok`; `WithLock(m, guard, body)` havocs guarded `T` on entry, binds `guard`, verifies all VCs inside `body`; `Atomic*` returns fresh symbolic value of `T`/`Bool`.
- Make sure functions containing `SliceSet`, `BufAlloc`, `Shl`, or `Shr` are always VC-checked (even without explicit `requires`/`ensures`, matching `SliceIndex`!).

- [ ] **Step 4: Implement `GraphLowerer` concurrency lowering & Stage 3c `insight::ConcurrencyAnalyzer` (`src/verify/graph_lower.cpp`, `src/verify/verifier.cpp`)**

1. In [src/verify/graph_lower.cpp](file:///home/darkfell/dev/project_telos/src/verify/graph_lower.cpp):
   - Create canonical `DataKind::Variable` nodes for every `GlobalDecl` (`type = "pthread_mutex_t"` for `Mutex<T>`, `"std::atomic"` for `Atomic<T>`), registered in module-level `global_var_nodes_` and visible in every function's root scope.
   - For local `Mutex<T>` variables: set `type = "pthread_mutex_t"` so `ConcurrencyAnalyzer::scan_primitives()` registers them automatically.
   - For `Stmt::WithLock(mutex_expr, guard, body)`:
     - Resolve canonical mutex `NodeId` (tracking `POINTS_TO` through `ref<mutex<T>>` params across `Call` and `Spawn`!).
     - Emit acquire BB (`callee_name = "pthread_mutex_lock"`, `EdgeKind::USES` + `EdgeKind::PARAM_BINDING` to mutex `NodeId`).
     - Push mutex `NodeId` onto `active_locks_` stack while lowering `body`.
     - On EVERY `Stmt::Return` inside `body`, emit unlock BBs (`callee_name = "pthread_mutex_unlock"`, referencing each active lock in LIFO order) BEFORE jumping to `ScopeExit` -> `FunctionExit`!
     - On normal fallthrough out of `body`, pop mutex `NodeId` and emit the matching unlock BB (`callee_name = "pthread_mutex_unlock"`).
   - For `Expr::Spawn(callee_id, args)`: emit ANF call BB with `EdgeKind::CALLS` + `EdgeKind::INVOKE_CALL` + `PARAM_BINDING` (plus `POINTS_TO` for borrowed `ref<mutex<T>>` args) to `callee_id`!
   - Lower `SliceSet`, `AtomicStore`, `AtomicLoad`, `AtomicFetchAdd`, `AtomicCas`, `BoxNew`, `BufAlloc`, `BufLen`, `BufAsSlice`, `BufAsMutSlice`, `MutexNew`, `AtomicNew`, `Cast`, `Join` cleanly for IFDS/IDE/GraphStats/SDGSlicer.
2. In [src/verify/verifier.cpp](file:///home/darkfell/dev/project_telos/src/verify/verifier.cpp):
   - Include `"insight/analysis/concurrency_analyzer.hpp"`.
   - Stage 3c: Run `insight::ConcurrencyAnalyzer(lowered.graph, icfg, cfg).analyze()` (`check_deadlocks = true`, `check_lock_leaks = true`, `check_data_races = true`, `verify_smt = false`).
   - Map every `ConcurrencyFinding` deterministically to `RepairDiagnostic(stage=Validate, code="ConcurrencyViolation", json_path, message)` (including `cycle_summary` for `DeadlockCycle`), increment `report.concurrency_violations`, and fail verification when `opts.strict_concurrency && report.concurrency_violations > 0`.

- [ ] **Step 5: Build & run all 10 CTest suites (verify zero LLVM in `telos_verify`)**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure && \
(! nm -u /home/darkfell/dev/project_telos/build/libtelos_verify.a | grep -i llvm)
```
Expected: 10/10 CTest suites PASS, 0 warnings, zero LLVM in `telos_verify`.

- [ ] **Step 6: Commit Task 2**

```bash
git -C /home/darkfell/dev/project_telos add CMakeLists.txt include/telos/verifier.hpp src/cli/cli_common.cpp src/verify/ tests/test_telos_concurrency.cpp
git -C /home/darkfell/dev/project_telos commit -m "feat(telos): Z3 bitwise/shift/FP/mut_slice VCs and insight_analysis ConcurrencyAnalyzer deadlock proofs"
```

---

### Task 3: LLVM 18.1.3 Lowering for Numerics (`u32`/`u64`/`f32`/`f64`, Bitwise, `cast`), `mut_slice<T>` (`SliceSet`), Deterministic LIFO RAII Drop (`box<T>`/`buf<T>`) & C11/C++20 `.h` Parity

**Files:**
- Modify: `src/codegen/codegen_internal.hpp` (injective mangling for `u32`, `u64`, `f32`, `f64`, `MutSlice`, `Box`, `Buf`, `Mutex`, `Atomic`, `ThreadHandle`)
- Modify: `src/codegen/c_header_emitter.cpp` (emit `uint32_t`, `uint64_t`, `float`, `double`, `telos_mut_slice_<T>`, `T*` for `Box<T>`, `telos_buf_<T>` if exported, C11/C++20 clean)
- Modify: `src/codegen/llvm_codegen.cpp` (lower `u32`/`u64`/`f32`/`f64`, bitwise/rem/cast, `MutSlice<T>` `noalias` + zero-bounds-check `SliceSet`, `BoxNew`/`BufAlloc`/`BufLen`/`BufAsSlice`/`BufAsMutSlice`, live-flag deterministic LIFO RAII drop for `Box<T>`/`Buf<T>` on scope exit, overwrite, and early `Stmt::Return`, plus x86-64 System V ABI SSE `float`/`double` handling!)
- Modify: `tests/test_telos_llvm.cpp` (C11/C++20 `.h` + native AOT parity vs `clang-18 -O2` for `u32`/`u64` bitwise hash, `f32`/`f64` math & casts, `mut_slice<i32>` in-place `scale_slice` verifying `noalias` + `inbounds` GEP, `box_new`/`buf_alloc` with early-return deterministic RAII drop, and M1 3-Layer Clang-18 Hello World bit-for-bit parity!)

**Interfaces:**
- Consumes: `const VerifiedTelosModule&` (v0.4 types, `overflow_proved_fn_ids`, `loops_proved_fn_ids`).
- Produces: Native LLVM 18 lowering + C11/C++20 headers for all non-thread v0.4 features, plus reusable LIFO RAII drop machinery (`DropEntry` live-flag stack) that Task 4 extends to local `Mutex<T>`.

- [ ] **Step 1: Add failing tests to `tests/test_telos_llvm.cpp`**

Add 3 comprehensive tests in [tests/test_telos_llvm.cpp](file:///home/darkfell/dev/project_telos/tests/test_telos_llvm.cpp):
1. `test_v4_numerics_bitwise_and_mut_slice_ir()`: verifies IR for `u32`/`u64` (`udiv`/`urem`/`lshr`/`icmp ult`, no `nsw` on unsigned), `f32`/`f64` (`fadd`/`fmul`/`fcmp olt`), explicit `cast`, `mut_slice<i32>` (`noalias`, `getelementptr inbounds`, zero bounds traps), and `box_new`/`buf_alloc` emitting `malloc` + conditional `free` on scope exit and early return!
2. `test_v4_c_abi_header_c11_and_cpp20()`: verifies `emit_c_header` emits `uint32_t`, `uint64_t`, `float`, `double`, `telos_mut_slice_i32` (`{ int32_t* data; int64_t len; }`), and compiles with zero warnings under BOTH `cc -std=c11 -Wall -Wextra -Werror` AND `c++ -std=c++20 -Wall -Wextra -Werror`.
3. `test_v4_native_aot_numerics_mut_slice_and_raii_parity()`: compiles a Telos v0.4 library (`fnv1a_u64` bitwise hash, `dot_f64` / `lerp_f32` + `cast`, `scale_mut_slice(mut_slice<i32>, i32)`, `box_roundtrip(i32)` with early return, `buf_fill_and_sum(i64)` allocating `buf<i32>`, mutating via `buf_as_mut_slice`, summing via `buf_as_slice`, and dropping deterministically on exit) via `emit_object(..., O2)` + `emit_c_header`, links with a C11 harness (`cc -std=c11 -Wall -Wextra -Werror`), compares native stdout bit-for-bit against a `clang-18 -O2` pure-C reference!

- [ ] **Step 2: Build `test_telos_llvm` to verify tests fail before implementation**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_llvm -j$(nproc)`
Expected: FAIL — v4 LLVM lowering returns unsupported-type/expr error.

- [ ] **Step 3: Implement v0.4 numeric, bitwise, `mut_slice`, `box`/`buf` RAII drop & C header lowering**

Key details in [src/codegen/llvm_codegen.cpp](file:///home/darkfell/dev/project_telos/src/codegen/llvm_codegen.cpp):
- **x86-64 System V ABI for `f32`/`f64`**: Scalar `f32` (`float`) and `f64` (`double`) pass/return in XMM registers directly (`AbiKind::Direct`); if a struct contains `f32`/`f64` fields on x86-64 System V, handle SSE eightbyte coercion accurately (1-field `struct { f64 }` -> `double`, 2-`f32` `struct { f32, f32 }` -> `<2 x float>`, 2-`f64` -> `{ double, double }`, mixed int/float -> exact eightbyte classification, or fail closed on any unclassified mixed-SSE aggregate layout!).
- **`MutSlice<T>`**: `{ ptr, i64 }` (exact System V 2-GPR layout matching `Slice<T>`), `noalias` on `MutSlice<T>` params (or direct pointer), `SliceSet(var, idx, val)` emits `CreateInBoundsGEP` + `CreateStore(to_mem_value(val), elem_ptr)`!
- **Deterministic LIFO RAII Drop Stack**:
  - Maintain `struct DropSlot { std::string var_name; TelosType type; llvm::AllocaInst* val_alloca; llvm::AllocaInst* live_flag; size_t scope_depth; };` per function.
  - On `Let` of `Box<T>` / `Buf<T>` (or `Struct`/`Enum`/`Result` containing them!): create entry-block `live_flag` (`i1`, initialized `true` if `init.has_value()`, else `false`).
  - On moving `var` (into `Return`, `Call`, `Let`, `Assign`, `StructInit`, `OkExpr`/`ErrExpr`, `Spawn`): set `live_flag = false`!
  - On `Stmt::Assign(var, new_val)`: evaluate `new_val`, emit conditional drop on old `var` if `live_flag`, store `new_val`, set `live_flag = true`!
  - Helper `emit_drop_for_value(val_ptr, type)`: recursively drops `Box<T>` (`if (p != null) { drop(*p); free(p); }`), `Buf<T>` (`if (p != null) { free(p); }`), `Struct` fields, and `Enum`/`Result` active variant payload!
  - Emit LIFO drops for current scope on block exit, and for ALL enclosing scopes before EVERY `Stmt::Return`!
- **`BoxNew` & `BufAlloc`**:
  - `BoxNew(T, val)`: calls `malloc(sizeof(T))`; if `null`, returns `Err(-1)`, else stores `to_mem_value(val)` and returns `Ok(ptr)`.
  - `BufAlloc(T, len)`: sign-extends `i32` to `i64`; checks `len < 0` or `llvm.smul.with.overflow.i64(len, sizeof(T))` -> `Err(-1)`; allocates `max(1, bytes)` via `malloc`; if `null` -> `Err(-1)`, else returns `Ok({ptr, len})`.

- [ ] **Step 4: Build & run all 10 CTest suites (including M1 3-Layer Clang-18 parity & new v4 C11/C++20 parity)**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure
```
Expected: 10/10 CTest suites PASS, 0 warnings, M1 3-Layer Clang-18 Hello World parity GREEN, v4 native C11/C++20 parity GREEN!

- [ ] **Step 5: Commit Task 3**

```bash
git -C /home/darkfell/dev/project_telos add src/codegen/ tests/test_telos_llvm.cpp
git -C /home/darkfell/dev/project_telos commit -m "feat(telos): LLVM 18 lowering for u32/u64/f32/f64, bitwise, mut_slice, box/buf LIFO RAII drop & C ABI headers"
```

---

### Task 4: Native LLVM 18 Concurrency Lowering (`atomic<T>`, `mutex<T>` + `with_lock`, Zero-Malloc `spawn`/`join`) & Multi-Threaded Native Stress Suite (`test_telos_threads`)

**Files:**
- Modify: `include/telos/llvm_codegen.hpp` (optional `bool link_pthread = false` on `link_executable` OR auto-detect `-pthread` cleanly!)
- Modify: `src/codegen/llvm_codegen.cpp` (lower `GlobalDecl` mutex/atomic LLVM `GlobalVariable`s, inline LLVM 18 hardware atomics `load atomic`/`store atomic`/`atomicrmw add`/`cmpxchg`, inline `pthread_mutex_lock`/`pthread_mutex_unlock`/`pthread_mutex_destroy` over Linux x86-64 `[5 x i64]` layout with active-lock cleanup stack on early `Stmt::Return`, zero-malloc stack-trampoline `Spawn`/`Join` via `pthread_create`/`pthread_join`, `-pthread` in `link_executable`)
- Modify: `CMakeLists.txt` (add `test_telos_threads` CTest executable linked against `telos_llvm Threads::Threads`)
- Create: `tests/test_telos_threads.cpp`

**Interfaces:**
- Consumes: `const VerifiedTelosModule&`, Task 3's LIFO drop stack (`DropSlot`), Linux x86-64 glibc `pthread_mutex_t` (`[5 x i64]`, zero-init `PTHREAD_MUTEX_INITIALIZER`) & `pthread_t` (`i64`).
- Produces: Zero-runtime self-contained concurrent native ELF & ORC JIT execution (`atomic<T>`, `mutex<T>` + `with_lock`, zero-malloc `spawn`/`join`).

- [ ] **Step 1: Write failing multi-threaded native tests in `tests/test_telos_threads.cpp` and register in `CMakeLists.txt`**

Create [tests/test_telos_threads.cpp](file:///home/darkfell/dev/project_telos/tests/test_telos_threads.cpp) executing real multi-threaded native code (both via **ORC `LLJIT`** AND **AOT linked ELF binaries**):
1. **4-Thread Shared `GlobalDecl` `mutex<i64>` Stress Test**: 4 spawned threads each execute a verified `while` loop incrementing `g_counter` 25,000 times inside `with_lock` → joins all 4 threads → asserts exact deterministic sum **`100000`**!
2. **4-Thread Lock-Free `atomic<i64>` (`atomic_fetch_add` + `atomic_cas` spin-update) Stress Test**: 4 spawned threads execute 25,000 `atomic_fetch_add(acq_rel)` increments AND a second test using `atomic_cas(seq_cst, acquire)` retry loop → asserts exact deterministic **`100000`** and checks `-O0` LLVM IR contains `atomicrmw add` and `cmpxchg` (inline hardware instructions, zero helper function calls)!
3. **Zero-Malloc Fork-Join Parallel `slice<i32>` Sum**: Main creates a local `buf<i32>` (1000 elements filled `1..1000`), borrows it as `slice<i32>`, spawns 2 scoped worker threads (thread 1 sums `[0..500)`, thread 2 sums `[500..1000)`), joins both threads, adds their returned `i64` results → asserts exact **`500500`** (and verifies `-O0` IR for the spawning function has ZERO `malloc` calls for the spawn packet)!
4. **Local `mutex<i64>` Shared via `ref<mutex<i64>>` Across 2 Scoped Threads + Deterministic `pthread_mutex_destroy` Drop**: Verifies local stack mutex initialized, locked by 2 spawned threads, joined, read, and cleanly destroyed on exit!
5. **Early `Stmt::Return` Inside `Stmt::WithLock`**: Function enters `with_lock(g_mtx, g)`, immediately executes `if (cond) { return 42; }` (unlocking cleanly!), then caller immediately re-acquires `g_mtx` on the same thread → asserts `42` returned and NO deadlock!
6. **Non-x86-64-Linux Fail-Closed Guard**: Verify emitting `Mutex`/`Spawn`/`Join` for a non-Linux target triple fails closed with a clear diagnostic (rather than silently emitting wrong `pthread_mutex_t` size!).

- [ ] **Step 2: Build `test_telos_threads` to confirm tests fail before implementation**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_threads -j$(nproc)`
Expected: FAIL — `Mutex`, `Atomic`, `WithLock`, `Spawn`, `Join` not lowered in `llvm_codegen.cpp`.

- [ ] **Step 3: Implement native LLVM 18 concurrency lowering in `src/codegen/llvm_codegen.cpp`**

Key implementation details:
1. **Target Guard**: For `Mutex<T>`, `Spawn`, `Join`, verify `is_x86_64_linux_` (`triple.isArch64Bit() && triple.isX86() && triple.isOSLinux()`) and fail closed otherwise (exact verified glibc `pthread_mutex_t = [5 x i64]`, `pthread_t = i64`).
2. **`GlobalDecl` Emission**: Emit `llvm::GlobalVariable` (internal linkage) for each `GlobalDecl`:
   - `Mutex<T>`: `{ [5 x i64] zeroinitializer, <const init of T> }`, alignment `max(8, alignof(T))`.
   - `Atomic<T>`: `<const init of T>`, alignment `sizeof(T)` (natural atomic alignment).
   - Register in module-level `global_ptrs_` map so `Var(g)` / `Borrow(g)` / `WithLock(g)` / `Atomic*(g)` resolve directly to the `GlobalVariable*`.
3. **Inline Hardware Atomics**:
   - Helper `to_llvm_ordering(MemoryOrder)` mapping `Relaxed -> Monotonic`, `Acquire -> Acquire`, `Release -> Release`, `AcqRel -> AcquireRelease`, `SeqCst -> SequentiallyConsistent`.
   - `AtomicLoad`: `LoadInst* ld = builder_.CreateLoad(mem_ty, ptr); ld->setAtomic(ord); ld->setAlignment(llvm::Align(sz));` (converting `i8 -> i1` if `Bool`).
   - `AtomicStore`: `StoreInst* st = builder_.CreateStore(mem_val, ptr); st->setAtomic(ord); st->setAlignment(llvm::Align(sz));`.
   - `AtomicFetchAdd`: `builder_.CreateAtomicRMW(AtomicRMWInst::Add, ptr, delta, llvm::Align(sz), ord)`.
   - `AtomicCas`: `auto* cmpx = builder_.CreateAtomicCmpXchg(ptr, exp_mem, des_mem, llvm::Align(sz), succ_ord, fail_ord); return builder_.CreateExtractValue(cmpx, 1);`.
4. **Inline `Mutex<T>` + `WithLock`**:
   - Declare `i32 @pthread_mutex_lock(ptr)`, `i32 @pthread_mutex_unlock(ptr)`, `i32 @pthread_mutex_destroy(ptr)`.
   - Local `MutexNew(T, init)`: zero-init `[5 x i64]` field 0 + store `init` into field 1; register `DropSlot` calling `pthread_mutex_destroy(&m.mtx)` (and recursively dropping inner `T` if `T` is droppable!).
   - `WithLock(mutex_expr, guard, body)`: evaluate `mutex_ptr` (`GlobalVariable*`, local `Mutex<T>` alloca, or loaded `Ref<Mutex<T>>` ptr), call `pthread_mutex_lock(mutex_ptr)`, push `mutex_ptr` onto `active_unlocks_` stack, bind `guard` (`MutRef<T>`) to `CreateStructGEP(mutex_ty, mutex_ptr, 1)`, lower `body` (every `Stmt::Return` emits LIFO `pthread_mutex_unlock` for all `active_unlocks_` BEFORE local drops and `ret`!), pop `active_unlocks_`, and emit `pthread_mutex_unlock(mutex_ptr)` on normal fallthrough!
5. **Zero-Malloc Scoped `Spawn` / `Join`**:
   - Declare `i32 @pthread_create(ptr, ptr, ptr, ptr)` and `i32 @pthread_join(i64, ptr)`.
   - Each `ThreadHandle<R>` local variable maps to an entry-block `{ i64 tid, ptr pkt_ptr }` (or directly owns its entry-block `alloca` `%telos.spawn.pkt.N = type { <arg_mem_types...>, <ret_mem_type_or_i8> }` + `i64` `tid` alloca — **ZERO `malloc`!**).
   - Generate private `internal ptr @__telos_spawn_trampoline_<N>(ptr %raw)` that loads each arg from `%raw` (applying ABI coercion if calling a coerced `FnAbi` function!), calls `callee(args...)`, stores non-void result into `%raw->result`, and returns `null`.
   - `Spawn` stores args into `&pkt`, calls `pthread_create(&tid, null, trampoline, &pkt)`.
   - `Join(handle_var)` loads `tid`, calls `pthread_join(tid, null)`, and loads & converts `R` from `&pkt->result`!
6. **Linker (`link_executable`)**: Pass `-pthread` to `cc` so AOT multi-threaded executables link cleanly on all Linux glibc versions.

- [ ] **Step 4: Build & run all 11 CTest suites (including multi-threaded AOT & JIT stress tests!)**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure
```
Expected: 11/11 CTest suites PASS (`test_telos_threads` passes all 6 multi-threaded JIT & AOT tests deterministically, 0 warnings, M1 3-Layer parity GREEN!).

- [ ] **Step 5: Commit Task 4**

```bash
git -C /home/darkfell/dev/project_telos add CMakeLists.txt include/telos/llvm_codegen.hpp src/codegen/llvm_codegen.cpp tests/test_telos_threads.cpp
git -C /home/darkfell/dev/project_telos commit -m "feat(telos): inline LLVM 18 atomics, pthread_mutex with_lock, zero-malloc spawn/join & thread stress tests"
```

---

### Task 5: CLI `--no-strict-concurrency`, MCP Updates, M4 E2E Tests & `v0.4.0` Docs

**Files:**
- Modify: `CMakeLists.txt:2` (`project(project_telos VERSION 0.4.0 LANGUAGES C CXX)`)
- Modify: `src/cli/cli_common.hpp` (`kTelosVersion = "0.4.0"`)
- Modify: `src/cli/cli_commands.cpp` (add `--no-strict-concurrency` across `verify`, `patch`, `run`, `build`, `test`, `synth-tests`, `mutate`; update `print_usage()`)
- Modify: `src/cli/mcp_server.cpp` (add optional `strict_concurrency` boolean to `telos_verify` and `telos_mutate_audit`, update schema description to `v1/v2/v3/v4`)
- Modify: `tests/test_telos_e2e.cpp` (update version assertion to `"0.4.0"` and add M4 E2E tests: CLI rejecting AB/BA `DeadlockCycle` with exit `2` + `ConcurrencyViolation` + `--no-strict-concurrency` override; CLI `build` + execute of real multi-threaded `spawn`/`join` + `mutex`/`atomic` native ELF binary outputting exact `100000`; MCP verifying & JIT-running concurrent module + rejecting deadlock via `telos_verify`)
- Modify: `README.md` (update for Milestone 4 `v0.4.0`: architecture diagram, 11 CTest suites, concurrency & buffer examples, Milestone 4 Delivered roadmap)

**Interfaces:**
- Consumes: `TelosVerifyOptions::strict_concurrency`, `TelosVerificationReport::{concurrency_violations, paths_truncated}`, native `-pthread` AOT & JIT execution.
- Produces: Complete `v0.4.0` CLI, 10-tool MCP server, M4 E2E test coverage, and up-to-date `README.md`.

- [ ] **Step 1: Add failing M4 E2E tests in `tests/test_telos_e2e.cpp`**

Update `"0.3.0"` -> `"0.4.0"` and add `test_cli_m4_concurrency_and_multithreaded_build()` and `test_mcp_m4_concurrency_verify_and_jit()` verifying:
1. CLI `telos verify` on an AB/BA `DeadlockCycle` `.telos` file exits `2` with `ConcurrencyViolation` and `report.concurrency_violations >= 1`; with `--no-strict-concurrency` exits `0`!
2. CLI `telos build --input parallel_counter.telos --emit-exe <exe> -O2` compiles and links a real 4-thread `mutex<i64>` + `atomic<i64>` native ELF executable, runs `<exe>`, and verifies exit code `0` and exact deterministic result!
3. Persistent MCP `--stdio`: `initialize` (`version == "0.4.0"`), `telos_verify` rejects AB/BA deadlock (`ConcurrencyViolation`), `telos_verify` + `telos_run_jit` executes a 2-thread parallel sum module cleanly with zero stdout framing corruption!

- [ ] **Step 2: Build & run `test_telos_e2e` to confirm new tests fail**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_e2e -j$(nproc) && /home/darkfell/dev/project_telos/build/test_telos_e2e`
Expected: FAIL — version is `0.3.0`, `--no-strict-concurrency` unknown.

- [ ] **Step 3: Implement Task 5 CLI, MCP, version bump & `README.md` updates**

1. Bump `CMakeLists.txt` `VERSION 0.4.0` and `kTelosVersion = "0.4.0"`.
2. Wire `--no-strict-concurrency` across all CLI commands in `src/cli/cli_commands.cpp` and `strict_concurrency` in `src/cli/mcp_server.cpp`.
3. Update `README.md` for `v0.4.0` (architecture diagram, 11 CTest suites, concurrency/buffer/numeric overview, Milestone 4 Delivered status).

- [ ] **Step 4: Run full cross-repo verification**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure && \
(! ldd /home/darkfell/dev/project_telos/build/telos | grep -i clang) && \
(! nm -u /home/darkfell/dev/project_telos/build/libtelos_verify.a | grep -i llvm) && \
/home/darkfell/dev/project_insight/build/insight_tests | tail -n 5
```
Expected:
- 11/11 `project_telos` CTest suites PASS, 0 compiler warnings.
- Zero Clang in `build/telos`, zero LLVM in `libtelos_verify.a`.
- `project_insight` `insight_tests`: 478/478 test cases PASS (untouched).

- [ ] **Step 5: Commit Task 5**

```bash
git -C /home/darkfell/dev/project_telos add CMakeLists.txt src/cli/ tests/test_telos_e2e.cpp README.md
git -C /home/darkfell/dev/project_telos commit -m "feat(telos): CLI/MCP strict_concurrency, M4 E2E multi-threaded tests & v0.4.0 docs"
```
