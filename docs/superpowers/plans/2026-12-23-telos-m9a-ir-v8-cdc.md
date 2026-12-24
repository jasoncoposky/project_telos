# Milestone 9a: Telos IR v8 Concurrency, C-ABI FnPtr, Clocks & Live CDC Telemetry Implementation Plan

> **For agentic workers:** Execute task-by-task using TDD, keeping all existing 14 CTests and 3 architectural guards green at every step.

**Goal:** Implement Telos IR v8 (`TypeKind::FnPtr`, `TypeKind::CondVar`, `TypeKind::RwLock`, `TypeKind::Arc`, `ClockMonotonicNs`, `ClockRealtimeNs`) across the full compiler stack (IR/codecs, typecheck/borrow/concurrency, graph/Z3 VC prover, LLVM 18 codegen, C header emitter) plus workspace session reset & Level-1 `CALLS` CDC telemetry in `telos_workspace`.

**Architecture:** Extend `telos_ir`, `telos_verify`, `telos_llvm`, and `telos_workspace` cleanly along existing layering boundaries (zero LLVM in `telos_ir`/`telos_verify`/`telos_workspace`, zero Clang anywhere, zero `l3kvg` outside `telos_workspace`). Lower `CondVar` (`[6 x i64]`) and `RwLock<T>` (`{ [7 x i64], T }`) directly to zero-initialized Linux x86-64 glibc POSIX structs, `Arc<T>` to an atomic-refcounted aligned heap control block with RAII drop, `FnPtr` to C-ABI `ptr` with effect bounds and Z3 non-null checks, and clocks to `clock_gettime`.

**Architecture Diagram:**

```mermaid
graph TD
    subgraph "telos_ir (ZERO LLVM)"
        IR[ir.hpp / ir.cpp] --> CODEC[codec_sexpr / codec_lite3]
        IR --> MONO[module_index / monomorphize]
        IR --> TC[typecheck.cpp]
        IR --> BC[borrow_check.cpp]
    end
    subgraph "telos_verify (ZERO LLVM)"
        TC --> GL[graph_lower.cpp]
        GL --> VC[vc_prover.cpp Z3]
        GL --> VER[verifier.cpp Concurrency]
    end
    subgraph "telos_llvm (LLVM 18 only)"
        VER --> ABI[llvm_abi.cpp]
        ABI --> LOW[llvm_lower.cpp]
        ABI --> HDR[c_header_emitter.cpp]
    end
    subgraph "telos_workspace (l3kvg CDC)"
        VER --> WS[workspace.cpp: session reset + CALLS edges]
    end
```

**Tech Stack:** C++20, LLVM 18.1, Z3, Morphe (`lite3-cpp`), MorpheKVG (`l3kvg`), CMake/CTest.

## Global Constraints
- `kTelosVersion = "0.9.0"`, `kMaxIrVersion = 8`; IR v1–v7 must remain 100% backward compatible.
- Linux x86-64 glibc verified ABI: `pthread_cond_t` = 48 B (`[6 x i64]`, all-zero init, `ETIMEDOUT = 110`); `pthread_rwlock_t` = 56 B (`[7 x i64]`, all-zero init); `struct timespec` = `{ i64, i64 }` (`CLOCK_REALTIME = 0`, `CLOCK_MONOTONIC = 1`).
- Architectural guards: `ZERO_CLANG_IN_TELOS`, `ZERO_LLVM_IN_NON_LLVM_LIBS`, `ZERO_L3KVG_OUTSIDE_WORKSPACE`.
- Compile cleanly with `-Wall -Wextra` (zero new warnings).

---

### Task 1: IR v8 AST, Types, Codecs, Indexing, Monomorphization & Refactor Visitors
**Files:**
- Modify: `include/telos/ir.hpp`, `src/ir/ir.cpp`, `src/ir/codec_sexpr.cpp`, `src/ir/codec_lite3.cpp`, `src/ir/module_index.cpp`, `src/ir/monomorphize.cpp`
- Modify: `src/refactor/refactor_symbols.cpp`, `src/refactor/refactor_functions.cpp`, `src/refactor/refactor_graph.cpp`
- Test: `tests/test_telos_ir.cpp`

- [ ] Bump `kTelosVersion = "0.9.0"` and `kMaxIrVersion = 8`.
- [ ] Add `TypeKind::{FnPtr, CondVar, RwLock, Arc}` and `TelosType` fields (`fn_params`, `fn_effects`) + factories (`make_fn_ptr`, `make_condvar`, `make_rwlock`, `make_arc`).
- [ ] Add `Expr::{FnAddr, FnPtrNull, FnPtrIsNull, CallIndirect, CondVarNew, CondVarWaitTimeout, RwLockNew, ArcNew, ArcClone, ArcDeref, ArcStrongCount, ClockMonotonicNs, ClockRealtimeNs}` and `Stmt::{CondVarWait, CondVarNotify, WithReadLock, WithWriteLock}` with constructors, `clone`, `operator==`, and factory helpers.
- [ ] Wire full S-expr & Morphe binary (`codec_lite3`) serialization/deserialization, module import qualification (`module_index.cpp`), generic substitution (`monomorphize.cpp`), and refactor AST walkers.
- [ ] Add IR v8 round-trip tests in `tests/test_telos_ir.cpp` (update unsupported version test from 8 → 9) and verify `test_telos_ir` passes.

### Task 2: Typechecking, Effect Checking & Borrow Checking
**Files:**
- Modify: `src/ir/typecheck.cpp`, `src/ir/borrow_check.cpp`
- Test: `tests/test_telos_borrow.cpp`, `tests/test_telos_concurrency.cpp`

- [ ] Typecheck `FnPtr` (effect subset coercion, `fn_addr`, `fn_ptr_null`, `fn_ptr_is_null`, `call_indirect`), `CondVar` (`condvar_new`, `condvar_wait`, `condvar_wait_timeout`, `condvar_notify_one/all` requiring `EffectBits::Lock`), `RwLock<T>` (`rwlock_new`, `with_read_lock` binding `(ref T)`, `with_write_lock` binding `(mut_ref T)` requiring `EffectBits::Lock`), `Arc<T>` (`arc_new`, `arc_clone`, `arc_deref`, `arc_strong_count`), and `ClockMonotonicNs`/`ClockRealtimeNs` (`EffectBits::Io`).
- [ ] Update `is_copy_type`, `type_contains_linear`, and thread-safety / `spawn` transfer checks so `FnPtr` is Copy+Send, `CondVar`/`RwLock` are non-copyable sync primitives, and `Arc<T>` is move-only and `Send` across `spawn` when `T` is thread-safe.
- [ ] Update `borrow_check.cpp` so `arc_deref` creates a shared borrow tied to its `Arc` binding, `with_read_lock`/`with_write_lock` guards cannot escape, and `condvar_wait`/`condvar_notify` borrow their targets cleanly.
- [ ] Add borrow/typecheck tests and verify `test_telos_borrow` passes.

### Task 3: Graph Lowering, Z3 VC Prover & Verifier Concurrency Checks
**Files:**
- Modify: `src/verify/graph_lower.cpp`, `src/verify/vc_prover.cpp`, `src/verify/verifier.cpp`, `src/verify/test_engine.cpp`, `src/verify/mutator.cpp`
- Test: `tests/test_telos_vc.cpp`, `tests/test_telos_concurrency.cpp`

- [ ] Lower all new IR v8 nodes in `graph_lower.cpp`, `test_engine.cpp`, and `mutator.cpp`.
- [ ] In `vc_prover.cpp`: track `fn_ptr_nonnull` facts (`fn_addr` = true, `fn_ptr_null` = false, `fn_ptr_is_null` = `!nonnull`), discharge `NullFnPtrCall` on every `call_indirect`, prove `timeout_ns >= 0` on `condvar_wait_timeout`, assume `arc_strong_count >= 1`, assume `clock_monotonic_ns >= 0` & `clock_realtime_ns >= 0`, and verify bodies of `WithReadLock`/`WithWriteLock`.
- [ ] In `verifier.cpp`: enforce lexical `CondVarWaitWithoutLock` (including `Arc`-backed targets via `arc_deref`) and extend lock-order / self-deadlock detection to `WithReadLock`/`WithWriteLock` (including read-to-write upgrade deadlocks).
- [ ] Add VC and concurrency tests and verify `test_telos_vc`, `test_telos_concurrency`, and `test_telos_verify` pass.

### Task 4: LLVM 18 Codegen, C Header Emitter & Runtime Execution Test Suite
**Files:**
- Modify: `src/codegen/llvm_codegen_internal.hpp`, `src/codegen/llvm_abi.cpp`, `src/codegen/llvm_lower.cpp`, `src/codegen/c_header_emitter.cpp`, `CMakeLists.txt`
- Create: `tests/test_telos_m9_runtime.cpp`

- [ ] Implement LLVM type lowering, runtime declarations (`pthread_cond_*`, `pthread_rwlock_*`, `clock_gettime`, `posix_memalign`), drop glue (`Arc<T>` atomic release-acquire refcount drop + payload drop + `free`; `RwLock<T>` payload drop), and statement/expression lowering for all IR v8 constructs.
- [ ] Implement `c_header_emitter.cpp` support for `FnPtr` typedefs, `CondVar` (`uint64_t[6]`), `RwLock`, and `Arc` (`void*`).
- [ ] Add `test_telos_m9_runtime` to `CMakeLists.txt` testing C-ABI vtable `call_indirect`, multi-threaded `Arc<Mutex<Q>>` + `Arc<CondVar>` + `condvar_wait_timeout`, concurrent `RwLock<T>` readers/writer, `align(64)` `Arc<Aligned>`, and `clock_monotonic_ns` / `clock_realtime_ns`.
- [ ] Build and verify `test_telos_m9_runtime` and `test_telos_llvm` pass.

### Task 5: Telos-to-Prisma Live CDC Telemetry (`telos:ws:session` + Level-1 `CALLS` Edges)
**Files:**
- Modify: `src/workspace/workspace.cpp`
- Test: `tests/test_telos_workspace.cpp`

- [ ] Emit `telos:ws:session` reset KV payload at the start of `publish_workspace_cdc_topology`.
- [ ] Collect and emit deduplicated Level-1 `CALLS` edges (`fn:<mod>:<caller>` → `fn:<target_mod>:<callee>`) for direct `Expr::Call` and `Expr::Spawn` targets across all modules.
- [ ] Add unit test in `tests/test_telos_workspace.cpp` confirming `telos:ws:session` and Level-1 `CALLS` edges are emitted and deduplicated.

### Task 6: Full Regression Suite, Downstream Check & Push
- [ ] Run full `project_telos` CTest suite (**15/15 PASS**, 0 warnings).
- [ ] Verify architectural guards (`ZERO_CLANG_IN_TELOS`, `ZERO_LLVM_IN_NON_LLVM_LIBS`, `ZERO_L3KVG_OUTSIDE_WORKSPACE`).
- [ ] Re-verify Morphe (`lib/lite3-cpp`) and `libconveyor` against `telos` v0.9.0.
- [ ] Commit and push `project_telos` `main`.
