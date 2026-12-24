# Milestone 9a Design Spec: Telos IR v8 Systems Concurrency, C-ABI Function Pointers, Clocks & Live CDC Telemetry

- **Date**: 2026-12-23
- **Status**: Proposed (Ready for Review)
- **Target Repo**: `project_telos` (`kTelosVersion = "0.9.0"`, `kMaxIrVersion = 8`, backward-compatible with IR v1–v7)
- **Sequencing**: **M9a (`project_telos`)** → **Prisma Live Studio UX (`project_prisma`)** → **M9b (Pure-Telos `libconveyor` pipeline hub)**

---

## 1. Motivation & Ecosystem Requirements

Porting `libconveyor` (Wave 1) and auditing `L3KV` (MorpheKV), `l3kvg` (MorpheKVG), and `project_lithos` (LithOS) identified the exact remaining compiler and telemetry gaps preventing multi-threaded C++ systems engines from moving 100% into verified Telos:

| Capability | Ecosystem Demand | Design Primitive in IR v8 |
| :--- | :--- | :--- |
| Indirect C callbacks / vtables | `libconveyor` `storage_operations_t`, `virtual` (107x), `std::function` (160x) | `TypeKind::FnPtr` + `fn_addr`, `fn_ptr_null`, `fn_ptr_is_null`, `call_indirect` |
| Blocking wait / notify & timeouts | `libconveyor` pipelines, `l3kvg` CDC/RPC (16x `wait_for`/`wait_until`), `LithOS` | `TypeKind::CondVar` + `condvar_new`, `condvar_wait`, `condvar_wait_timeout`, `condvar_notify_one`, `condvar_notify_all` |
| Reader-writer locks | `L3KV` (38x), `l3kvg` (40x), `LithOS` (55x) `std::shared_mutex` | `TypeKind::RwLock` + `rwlock_new`, `with_read_lock`, `with_write_lock` |
| Shared atomic ownership across threads | `libconveyor` `shared_ptr<Segment>` / `ThreadPool`, `l3kvg`, `LithOS` | `TypeKind::Arc` + `arc_new`, `arc_clone`, `arc_deref`, `arc_strong_count` |
| Monotonic & wall-clock time | `libconveyor` Kalman BDP, `L3KV`/`l3kvg` HLCs, `LithOS` auth/audit (45x) | `clock_monotonic_ns`, `clock_realtime_ns` |
| Live multi-level IDE/Studio visualization | Prisma Live Studio (`<prisma-canvas>`) | Workspace session reset KV + Level-1 intra/cross-module `CALLS` CDC edges |

All primitives follow Telos's zero-copy, zero-overhead C/POSIX ABI parity philosophy on Linux x86-64 glibc while adding compile-time type, effect, borrow, lock-discipline, and Z3 verification.

---

## 2. IR v8 Specification

### 2.1 Versioning & Compatibility
- Bump `kTelosVersion = "0.9.0"` and `kMaxIrVersion = 8` in `include/telos/ir.hpp`.
- IR v1–v7 modules remain 100% valid and unchanged.
- All three codecs (`codec_sexpr`, `codec_json` / `codec_lite3` binary) support full lossless round-trip serialization for all new types, expressions, and statements.

### 2.2 Indirect C Function Pointers (`TypeKind::FnPtr`)

#### Type Representation
- `TypeKind::FnPtr` added to `TypeKind`.
- `TelosType` stores:
  - `std::vector<TelosType> fn_params;` (parameter types)
  - `std::unique_ptr<TelosType> elem;` (return type, `Void` if omitted)
  - `uint32_t fn_effects = EffectBits::Pure;` (effect upper bound)
- S-expr syntax:
  `(fn_ptr (params T1 T2 ...) (ret R) (effects read_mem write_mem io))`
  (`(params)` and `(effects pure)` may be empty/omitted for zero-arg pure function pointers.)

#### Expressions
- `Expr::FnAddr { std::string callee_id; }` — S-expr: `(fn_addr "fn:target")` or `(fn_addr "alias::fn:target")`
  - Resolves to a non-generic Telos `FnDecl` or `ExternFnDecl`.
  - Produces a `FnPtr` with the callee's exact parameter types, return type, and effects.
  - Subtyping / coercion rule: a `FnPtr` value with effect mask `E_src` is assignable to an expected `FnPtr` type with identical parameter/return types and effect mask `E_dst` whenever `(E_src & ~E_dst) == 0` (`E_src ⊆ E_dst`).
- `Expr::FnPtrNull { TelosType fn_ptr_type; }` — S-expr: `(fn_ptr_null (fn_ptr ...))`
  - Produces a typed null function pointer matching C `NULL`.
- `Expr::FnPtrIsNull { std::unique_ptr<Expr> operand; }` — S-expr: `(fn_ptr_is_null expr)` -> `bool`
- `Expr::CallIndirect { std::unique_ptr<Expr> callee; std::vector<Expr> args; }` — S-expr: `(call_indirect fp_expr arg1 ...)`
  - Return type is the `FnPtr`'s return type.

#### Static & Z3 Verification
- **Typecheck & Effects**:
  - Validates argument count and types against `fn_params`.
  - Enforces `(fp_type.fn_effects & ~cur_fn.effects) == 0` (prevents pure or `no_alloc` functions from invoking impure indirect callbacks).
  - `FnPtr` is copyable (`is_copy_type == true`), trivially sendable across threads (`Send` + `Sync`), and has no drop glue.
- **Z3 Proof (`vc_prover`)**:
  - Tracks boolean non-null fact `fn_ptr_nonnull(expr)`:
    - `fn_addr` is statically non-null (`true`).
    - `fn_ptr_null` is statically null (`false`).
    - `fn_ptr_is_null(e)` binds `!fn_ptr_nonnull(e)` in branch conditions and `requires` clauses.
  - At every `call_indirect`, Z3 discharges `fn_ptr_nonnull(callee)`; failure reports `ErrorCode::NullFnPtrCall` (with counterexample witness).

#### LLVM & C Header Lowering
- `lower_mem_type` / `lower_ssa_type`: `llvm::PointerType::getUnqual(ctx_)` (8 bytes, align 8).
- `fn_addr`: returns `llvm::Function*` pointer directly (`get_or_declare_fn`).
- `fn_ptr_null`: `llvm::ConstantPointerNull::get(ptr_ty)`.
- `fn_ptr_is_null`: `builder_.CreateICmpEQ(fp, null)`.
- `call_indirect`: computes the exact C-ABI `FnAbi` for `(fn_params, ret)` using `lower_fn_abi` and emits `builder_.CreateCall(abi.fn_type, fp, lowered_args)` with matching `sret`/ABI attributes so calling C function pointers in structs like `storage_operations_t` works directly with zero thunks.
- C Header (`c_header_emitter.cpp`): emits canonical C typedef `typedef R (*telos_fn_<hash>)(T1, T2, ...);` (or inline declarator) for exact C/C++ struct layout parity.

---

### 2.3 Standalone Condition Variables (`TypeKind::CondVar`)

#### Type & Operations
- `TypeKind::CondVar` — S-expr: `condvar`. Non-copyable, addressable in locals, globals, structs, `Box`, and `Arc`.
- `Expr::CondVarNew {}` — S-expr: `(condvar_new)` -> `condvar` (zero-initialized).
- `Stmt::CondVarWait { Expr condvar; Expr mutex; }` — S-expr: `(condvar_wait cv_expr mtx_expr)` (requires `EffectBits::Lock`).
- `Expr::CondVarWaitTimeout { std::unique_ptr<Expr> condvar; std::unique_ptr<Expr> mutex; std::unique_ptr<Expr> timeout_ns; }` — S-expr: `(condvar_wait_timeout cv_expr mtx_expr timeout_ns_expr)` -> `bool` (`true` = woken, `false` = `ETIMEDOUT`; requires `EffectBits::Lock`).
- `Stmt::CondVarNotify { Expr condvar; bool all; }` — S-expr: `(condvar_notify_one cv_expr)` / `(condvar_notify_all cv_expr)` (requires `EffectBits::Lock`).

#### Static Concurrency & Borrow Verification
- `condvar` operand must resolve to an addressable `CondVar` (via local, global, struct field, `Ref`/`MutRef`, `Box`, or `Arc`).
- `mutex` operand in `condvar_wait` / `condvar_wait_timeout` must resolve to a `Mutex<T>`.
- **Lexical Lock Proof**: `concurrency` analyzer (and `typecheck`) track the stack of actively held `WithLock` mutex targets; `condvar_wait` / `condvar_wait_timeout` MUST reference a mutex that is **currently held** by an enclosing `WithLock` block (canonical target key match, including `Arc`-backed targets accessed via `(arc_deref (var m))` or struct fields inside an `Arc`). Calling `condvar_wait` outside `with_lock` or with a different mutex emits a compile-time concurrency error (`CondVarWaitWithoutLock`).
- `timeout_ns` in `condvar_wait_timeout` must be `i64` and Z3 proves `timeout_ns >= 0`.

#### LLVM & C ABI Lowering (Linux x86-64 glibc)
- Verified ABI on target host: `sizeof(pthread_cond_t) = 48`, `alignof = 8`, `PTHREAD_COND_INITIALIZER` is all-zeros → LLVM type `[6 x i64]` (`align 8`).
- `condvar_wait`: calls `i32 @pthread_cond_wait(ptr %cv, ptr %mtx)` (where `%mtx` is field 0 of `telos.mutex.*`).
- `condvar_wait_timeout`:
  1. Stack-allocates `struct timespec` (`{ i64, i64 }`), calls `@clock_gettime(i32 0 /*CLOCK_REALTIME*/, ptr %ts)`.
  2. Adds `timeout_ns` with nanosecond carry normalization (`1_000_000_000`).
  3. Calls `i32 @pthread_cond_timedwait(ptr %cv, ptr %mtx, ptr %ts)`.
  4. Returns `icmp ne i32 %rc, 110` (`ETIMEDOUT`).
- `condvar_notify_one` / `condvar_notify_all`: calls `@pthread_cond_signal(ptr %cv)` / `@pthread_cond_broadcast(ptr %cv)`.
- C Header: emits `uint64_t <name>[6]` (or `pthread_cond_t` if `<pthread.h>` included; `uint64_t[6]` with `TELOS_ALIGNAS(8)` requires zero extra system header pollution while preserving 100% 48-byte align-8 ABI parity).

---

### 2.4 Reader-Writer Locks (`TypeKind::RwLock`)

#### Type & Operations
- `TypeKind::RwLock` with `elem = T` — S-expr: `(rwlock T)`. Non-copyable, addressable in locals, globals, structs, `Box`, and `Arc`.
- `Expr::RwLockNew { TelosType elem_type; std::unique_ptr<Expr> init; }` — S-expr: `(rwlock_new T init_expr)`.
- `Stmt::WithReadLock { Expr rwlock_expr; std::string guard_name; std::vector<Stmt> body; }` — S-expr: `(with_read_lock rw_expr guard (body ...))`
  - Binds `guard` as `(ref T)` inside `body` (immutable shared read borrow). Requires `EffectBits::Lock`.
- `Stmt::WithWriteLock { Expr rwlock_expr; std::string guard_name; std::vector<Stmt> body; }` — S-expr: `(with_write_lock rw_expr guard (body ...))`
  - Binds `guard` as `(mut_ref T)` inside `body` (exclusive mutable borrow). Requires `EffectBits::Lock`.

#### Static Verification
- Mirrors `Mutex<T>` / `WithLock` rules in `typecheck`, `borrow_check`, `graph_lower`, `vc_prover`, and `concurrency`:
  - Guard borrow cannot escape the `with_read_lock` / `with_write_lock` scope (`EscapingLockGuard`).
  - Lock-order cycle / self-deadlock detection includes `RwLock` targets alongside `Mutex` targets (including upgrade deadlock: acquiring `with_write_lock` on an `RwLock` already held under `with_read_lock` in the same thread!).
  - Supports early `ret`, `break`, and `continue` with guaranteed `pthread_rwlock_unlock` on every exit path (matching `WithLock` cleanup stack).

#### LLVM & C ABI Lowering (Linux x86-64 glibc)
- Verified ABI on target host: `sizeof(pthread_rwlock_t) = 56`, `alignof = 8`, `PTHREAD_RWLOCK_INITIALIZER` is all-zeros → LLVM struct `{ [7 x i64], lower_mem_type(T) }`.
- `with_read_lock`: calls `@pthread_rwlock_rdlock(ptr %rw_field0)`, binds `guard` to GEP field 1, runs body, calls `@pthread_rwlock_unlock(ptr %rw_field0)` on all exit paths.
- `with_write_lock`: calls `@pthread_rwlock_wrlock(ptr %rw_field0)`, binds `guard` to GEP field 1, runs body, calls `@pthread_rwlock_unlock(ptr %rw_field0)` on all exit paths.
- Drop glue: recursively drops `T` payload (field 1) when an owned `RwLock<T>` goes out of scope.

---

### 2.5 Atomic Reference-Counted Shared Ownership (`TypeKind::Arc`)

#### Type & Operations
- `TypeKind::Arc` with `elem = T` — S-expr: `(arc T)`. Owned move-only handle (cloned explicitly via `arc_clone`, never implicitly copied).
- `Expr::ArcNew { TelosType elem_type; std::unique_ptr<Expr> value; }` — S-expr: `(arc_new T val_expr)` -> `(arc T)` (requires `EffectBits::Alloc`).
- `Expr::ArcClone { std::unique_ptr<Expr> arc; }` — S-expr: `(arc_clone arc_expr)` -> `(arc T)` (requires `EffectBits::ReadMem | EffectBits::Lock`, **zero `Alloc`**).
- `Expr::ArcDeref { std::unique_ptr<Expr> arc; }` — S-expr: `(arc_deref arc_expr)` -> `(ref T)` (requires `EffectBits::ReadMem`).
- `Expr::ArcStrongCount { std::unique_ptr<Expr> arc; }` — S-expr: `(arc_strong_count arc_expr)` -> `i64` (requires `EffectBits::ReadMem | EffectBits::Lock`).

#### Memory Layout & RAII Drop
- Control block struct `telos.arc_ctrl.<T>`: `{ i64 strong_count, [optional padding for align(T)], T payload }`.
  - When `alignof(T) > 16` (e.g., `align(64)` `SegmentLayout`), allocates via `posix_memalign(&ptr, align, sizeof(ctrl))` with explicit padding so `payload` is aligned to `alignof(T)`! Otherwise `malloc(sizeof(ctrl))`.
  - On allocation failure, aborts cleanly (consistent with `BoxNew` / `BufAlloc` fatal OOM or returns non-null guaranteed invariant).
- `arc_clone`: `atomicrmw add ptr %ctrl, i64 1 monotonic` (returns `%ctrl` as new owned handle).
- `arc_strong_count`: `load atomic i64, ptr %ctrl acquire` (Z3 knows `result >= 1` for any live `Arc<T>`).
- `arc_deref`: GEP to payload field of `%ctrl`, returning `(ref T)` (immutable shared reference).
- RAII Drop (`emit_drop_value` for `TypeKind::Arc`):
  1. Check `%ctrl != null` (skip if moved-from).
  2. `%prev = atomicrmw sub ptr %ctrl, i64 1 release`.
  3. If `%prev == 1`:
     - `fence acquire`
     - Recursively `emit_drop_value` on `&ctrl->payload` (`T`)
     - `call void @free(ptr %ctrl)`

#### Borrow & Concurrency Safety
- `borrow_check`: `arc_deref(a)` creates a shared borrow tied to `a` (cannot outlive `a` or move `a` while borrowed); `arc_clone(a)` borrows `a` only for the call expression and returns an independent owned `(arc T)`.
- `concurrency` (`spawn`): An owned `(arc T)` can be moved into `spawn` whenever `T` is thread-safe (scalars, immutable structs, `Atomic`, `Mutex`, `RwLock`, `CondVar`, `FnPtr`, or nested `Arc`), enabling safe shared pipelines (`Arc<Mutex<Queue>>`, `Arc<SegmentLayout>`).
- C Header: emits `typedef void* telos_arc_<T>;` (or `void*`).

---

### 2.6 Monotonic & Wall-Clock Time (`ClockMonotonicNs` & `ClockRealtimeNs`)
- `Expr::ClockMonotonicNs {}` — S-expr: `(clock_monotonic_ns)` -> `i64` (requires `EffectBits::Io`).
- `Expr::ClockRealtimeNs {}` — S-expr: `(clock_realtime_ns)` -> `i64` (requires `EffectBits::Io`).
- LLVM Lowering: stack-allocates `{ i64, i64 }` `timespec`, calls `clock_gettime(1 /*CLOCK_MONOTONIC*/, &ts)` or `clock_gettime(0 /*CLOCK_REALTIME*/, &ts)`, returns `tv_sec * 1_000_000_000 + tv_nsec`.
- Z3 Contract: `result >= 0` assumed/guaranteed for both clocks.

---

### 2.7 Telos-to-Prisma Live CDC Telemetry (`src/workspace/workspace.cpp`)
1. **Workspace Session Reset Envelope**:
   - At the start of `publish_workspace_cdc_topology`, publish a KV event `key = "telos:ws:session"` with JSON payload:
     ```json
     {"workspace":"<workspace_name>","modules":["mod1","mod2"],"status":"<status>","agent":"<agent>","reset":true}
     ```
   - Allows Prisma Live Studio (in the next step) to clear any pre-loaded static sample graph or previous workspace cleanly when a real workspace connects or switches.
2. **Level-1 `CALLS` Edges**:
   - Helper `collect_workspace_call_edges(const TelosModule& mod, const std::vector<TelosModule>& all_mods)` walks every function's `Stmt`/`Expr` tree collecting `Expr::Call` and `Expr::Spawn` callees.
   - Resolves local callees (`fn:<mod>:<callee_id>`) and qualified cross-module callees (`alias::fn:id` → `fn:<target_mod>:<local_id>`), ignoring `extern` C functions not present as workspace nodes.
   - Deduplicates `(src_fn_id, dst_fn_id)` pairs per function and emits `store_->publish_cdc_edge(edge)` with `id = "call:" + src_fn_id + "->" + dst_fn_id`, `label = "CALLS"`.

---

## 3. Verification & Test Plan

All existing 14 CTests and 3 architectural guards (`ZERO_CLANG_IN_TELOS`, `ZERO_LLVM_IN_NON_LLVM_LIBS`, `ZERO_L3KVG_OUTSIDE_WORKSPACE`) must remain 100% green, plus new dedicated test coverage:

1. **Codec & IR Round-Trip (`test_telos_ir`)**:
   - S-expr + Morphe binary round-trip for `FnPtr`, `CondVar`, `RwLock`, `Arc`, `ClockMonotonicNs`, `ClockRealtimeNs`.
   - Bump unsupported IR version test from `8` → `9`.
2. **Typecheck, Borrow & Concurrency Safety (`test_telos_borrow`, `test_telos_concurrency`, `test_telos_vc`)**:
   - Reject impure `call_indirect` inside pure caller; reject unguarded nullable `call_indirect` (`NullFnPtrCall`); accept Z3-guarded `if (!fn_ptr_is_null(fp))` and `fn_addr`.
   - Reject `condvar_wait` outside `with_lock` or with wrong mutex (`CondVarWaitWithoutLock`).
   - Reject `RwLock` read-to-write self-deadlock and escaping `with_read_lock`/`with_write_lock` guards.
   - Reject `arc_deref` escaping its `Arc<T>` owner; accept `arc_clone` moved into `spawn`.
3. **End-to-End LLVM Execution (`test_telos_m9_runtime` — new CTest suite)**:
   - **C-ABI Vtable Test**: C struct containing function pointers (`fn_addr` + `fn_ptr_null`) passed into Telos, null-checked, and invoked via `call_indirect` (including C function pointer called from Telos!).
   - **Multi-Threaded Producer/Consumer Queue**: `Arc<Mutex<Queue>>` + `Arc<CondVar>` with spawned producer & consumer threads verifying exact handoff, `condvar_wait_timeout` timeout (`false`) and wake (`true`), and zero leaks on `Arc` drop (including `align(64)` payload inside `Arc<SegmentLayout>`!).
   - **Concurrent `RwLock<T>` Readers/Writer Test**: 4 reader threads under `with_read_lock` + writer thread under `with_write_lock` verifying atomic consistency.
   - **Monotonic & Realtime Clock Test**: verify `clock_monotonic_ns()` is non-decreasing (`t2 >= t1 > 0`) and `clock_realtime_ns()` returns a valid Unix epoch timestamp (`> 1_700_000_000_000_000_000`).
4. **Workspace CDC Telemetry (`test_telos_workspace`)**:
   - Verify `telos:ws:session` KV envelope and Level-1 `CALLS` edges are emitted with exact `fn:<mod>:<id>` endpoints and deduplicated cleanly.
