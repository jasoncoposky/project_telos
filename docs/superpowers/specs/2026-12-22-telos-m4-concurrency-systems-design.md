# Project Telos — Milestone 4 (`v0.4`) Design Specification
## Verified Structured Concurrency (`mutex<T>` / `with_lock` / `atomic<T>` / Scoped `spawn`/`join`), Mutable & Owned Buffers (`mut_slice<T>` / `box<T>` / `buf<T>` + Deterministic RAII Drop), and Complete Fixed-Width Systems Numerics (`u32`/`u64`/`f32`/`f64`, Bitwise, `cast<T>`)

**Date**: 2026-12-22  
**Status**: Proposed (Ready for Review)  
**Repository**: `project_telos` (zero Clang dependency; zero LLVM in `telos_ir`/`telos_verify`; consumes `project_insight` `INSIGHT_ANALYSIS_ONLY=ON`, `project_dendron`, Z3, and LLVM 18.1.3)

---

## 1. Goal & Scope

Milestone 3 (`v0.3.0`) delivered algebraic systems types (`struct`, `enum`, `result<T,E>`), bounds-proved `slice<T>`, second-class lexical borrows, `insight_analysis` IFDS Taint + IDE Typestate, proof-powered LLVM 18 optimization, and semantic AST mutation (`SpecAmbiguity`).

**Milestone 4 (`v0.4.0`)** completes the **single-module systems compiler** with **zero-runtime, formally verified concurrency, writable/owned zero-copy buffers, deterministic RAII drop, and complete fixed-width systems numerics**:

0. **Opening Milestone 3 Review Housekeeping (Task 0)**:
   - Expose `paths_truncated` on `TelosVerificationReport` (and `report_to_json`), add layering doc comment on `TelosVerifyOptions::require_zero_spec_ambiguity`, convert `validate_type_decls` cycle DFS to an explicit iterative stack in `typecheck.cpp`, add `--no-strict-taint`/`--no-strict-typestate` to `telos patch`, and update MCP `telos://schema` wording to `v1/v2/v3/v4`.
1. **Additive `TelosIR` v0.4 (`ir_version: 1 | 2 | 3 | 4`)**:
   - **Systems Numerics & Operators**: `U32`, `U64`, `F32`, `F64`, literals `LitU32`/`LitU64`/`LitF32`/`LitF64`, `UnaryOp::BitNot` (`~`), `BinaryOp::{Rem, BitAnd, BitOr, BitXor, Shl, Shr}`, and explicit `Expr::Cast`.
   - **Mutable & Owned Buffers**: `MutSlice<T>` (`mut_slice<T>`), `Box<T>` (`box<T>`), `Buf<T>` (`buf<T>`), `Expr::{BoxNew, BufAlloc, BufLen, BufAsSlice, BufAsMutSlice}`, `Stmt::SliceSet`.
   - **Structured Concurrency**: `EffectBits::Thread = 1u << 6`, module-level `GlobalDecl` (strictly `mutex<T>` or `atomic<T>`), `TelosPatch::{upsert_globals, remove_global_ids}`, `Mutex<T>`, `Atomic<T>`, `ThreadHandle<R>`, `MemoryOrder { Relaxed, Acquire, Release, AcqRel, SeqCst }`, `Expr::{MutexNew, AtomicNew, AtomicLoad, AtomicFetchAdd, AtomicCas, Spawn, Join}`, `Stmt::{AtomicStore, WithLock}`.
   - 100% backward-compatible with Milestones 1–3 (`ir_version: 1 | 2 | 3`) across JSON, direct Lite3 binary, and canonical S-expression codecs.
2. **Ownership, Must-Join, Pinned-Borrow & Data-Race-Free Checking + Z3 Proofs**:
   - `TelosTypeChecker`: thread-safe `GlobalDecl` enforcement (zero bare mutable globals), explicit `Result<Box<T>, I32>` / `Result<Buf<T>, I32>` allocation, `Send`/`Sync` rules on `Spawn` (forbidding unsynchronized `mut_ref<T>` / `mut_slice<T>` across threads!), and strict `EffectBits::Alloc` / `EffectBits::Lock` / `EffectBits::Thread` / `EffectBits::WriteMem` tracking.
   - `TelosBorrowChecker`: affine move-only `Box<T>`, `Buf<T>`, `Mutex<T>`, `Atomic<T>`, `ThreadHandle<R>`, `MutSlice<T>`; call-site `MutSlice<T>` aliasing exclusivity; **Must-Join `ThreadHandle<R>` Law** (`UnjoinedThread` on every unjoined exit path) + **Pinned-Borrow Law** (`SpawnedBorrowConflict` preventing mutation/move of any local borrowed by a live spawned thread until `join`).
   - `TelosVcProver`: exact `QF_BV` proofs for `u32`/`u64`, `%` (`DivByZero`), bitwise `& | ^ ~ << >>` with **`ShiftOutOfRange` (`0 <= rhs < bit_width`)**, IEEE-754 Z3 `fpa_sort` for `f32`/`f64`, explicit `Cast`, `mut_slice<T>` `SliceSet` bounds (`0 <= i < len`) + `z3::store` array updates, `BufAlloc` `len >= 0` (`NegativeAllocSize`) + `buf_len(b) == len`, and sound `WithLock`/`Atomic` havoc.
3. **`insight::ConcurrencyAnalyzer` Static Deadlock/Race Verification (`Stage 3c`)**:
   - Lowers `GlobalDecl` mutexes, local `mutex<T>` variables, `ref<mutex<T>>` aliases, `Stmt::WithLock` lock/unlock pairs (including early-return unlock!), and `Expr::Spawn` interprocedural edges into `InsightGraph`.
   - Runs `insight::ConcurrencyAnalyzer` (`LockOrderGraph::find_deadlock_cycles`, `DoubleLock`, `UnbalancedLock`, `UnbalancedUnlock`, `DataRaceHazard`, `SharedMemoryRace`) in `TelosVerifier::verify` Stage 3c (`strict_concurrency = true` by default) with **zero modifications to `project_insight`**.
4. **Zero-Runtime Proof-Powered LLVM 18.1.3 Lowering (`src/codegen/`)**:
   - **Zero custom runtime library**: emitted `.o` files link only standard `libc` + `-pthread`!
   - Inline LLVM 18 hardware atomics (`load atomic`, `store atomic`, `atomicrmw add`, `cmpxchg`), inline `pthread_mutex_lock`/`unlock` over `[5 x i64]` (Linux x86-64 `sizeof=40, align=8`, zero-init `PTHREAD_MUTEX_INITIALIZER`), **zero-malloc stack-allocated `spawn`/`join` trampolines** (`pthread_create`/`pthread_join`, unlocked by the Must-Join + Pinned-Borrow proofs!), zero-bounds-check `mut_slice<T>` (`noalias`, `inbounds` GEP), and **compiler-inserted deterministic LIFO RAII drops** (`free` / `pthread_mutex_destroy`) on every scope exit and early return for live unmoved `Box<T>`, `Buf<T>`, and local `Mutex<T>`.
   - Complete C11/C++20 `.h` emission (`uint32_t`, `uint64_t`, `float`, `double`, `telos_mut_slice_<T>`, `T*` for `box<T>`).

### Explicit Non-Goals for Milestone 4 (Deferred to Milestone 5)
- **No persistent multi-module `l3kvg` workspace / cross-module imports yet** — Milestone 5.
- **No legacy C++ (`lite3-cpp`) → Telos Clang extraction bridge yet** — Milestone 5.
- **No dedicated benchmark / optimization tuning harness yet** — scheduled after Milestone 5 feature completeness.
- **No Clang inside `project_telos`**, **no LLVM inside `telos_ir`/`telos_verify`**, and **no modifications to `project_insight` or `project_dendron`**.

---

## 2. Architecture Overview

```mermaid
flowchart TB
    AGENT["AI Agent / Human"]

    subgraph CLI["src/cli/ (9 CLI Subcommands · 10 MCP Tools · 2 Resources)"]
        CMDS["cli_commands: + --no-strict-concurrency · patch strictness flags · -pthread auto-link"]
        MCP["mcp_server: + strict_concurrency on telos_verify & telos_mutate_audit"]
    end

    subgraph IR["telos_ir (ir_version 1 | 2 | 3 | 4)"]
        AST["GlobalDecl · u32/u64/f32/f64 · Bitwise/Cast · mut_slice/box/buf<br/>mutex/atomic/thread_handle · WithLock · Spawn · Join"]
        CODEC["Bijective JSON · Direct Lite3 · Canonical S-Expr Codecs"]
        TC["TelosTypeChecker (+ Send/Sync Spawn Rules · Iterative Cycle DFS)"]
        BC["TelosBorrowChecker (+ Affine Box/Buf/Mutex · Must-Join · Pinned Borrows)"]
        AST --> CODEC
        AST --> TC --> BC
    end

    subgraph VER["telos_verify (Zero LLVM Dependency)"]
        GL["GraphLowerer → InsightGraph (+ Global/Local Locks · WithLock Lock/Unlock · Spawn Edges)"]
        INS["insight_analysis: IFDS Uninit · IFDS Taint · IDE Typestate · ConcurrencyAnalyzer · GraphStats · SDGSlicer"]
        VC["vc_prover.cpp: QF_BV u32/u64/Bitwise/ShiftOutOfRange · Z3 FP f32/f64 · mut_slice/buf Bounds · WithLock Havoc"]
        TE["test_engine.cpp + mutator.cpp"]
        VTM["VerifiedTelosModule (Private Constructor Barrier)"]
        GL --> INS --> VTM
        VC --> VTM
        TE --> VTM
    end

    subgraph LLVM["telos_llvm (LLVM 18.1.3 — Zero-Runtime Native Lowering)"]
        CG["Inline Hardware Atomics · Inline pthread_mutex WithLock · Zero-Malloc Stack Trampoline Spawn/Join<br/>Deterministic LIFO RAII Drop (Box/Buf/Mutex) · mut_slice noalias/inbounds · u32/u64/f32/f64/Bitwise"]
        OUT["ORC LLJIT · Self-Contained ELF (-pthread) · C11/C++20 .h Header"]
        CG --> OUT
    end

    AGENT <--> CLI --> IR --> VER --> LLVM
```

---

## 3. Section 1: Additive `TelosIR` v0.4 Schema & Tri-Format Codecs

### 3.1 Types, Effects & Module-Level `GlobalDecl` ([include/telos/ir.hpp](file:///home/darkfell/dev/project_telos/include/telos/ir.hpp))
- Extend `TypeKind` with:
  - `U32`, `U64`, `F32`, `F64`
  - `MutSlice`, `Box`, `Buf`
  - `Mutex`, `Atomic`, `ThreadHandle`
- Extend `EffectBits`:
  - `inline constexpr uint32_t Thread = 1u << 6;`
  - Update `AllKnown = ReadMem | WriteMem | Alloc | Lock | Io | Ffi | Thread;`
  - Effect name string: `"thread"`.
- Add `enum class MemoryOrder : uint8_t { Relaxed, Acquire, Release, AcqRel, SeqCst };`.
- Add `GlobalDecl` on `TelosModule` (`std::vector<GlobalDecl> globals{};`) and `TelosPatch` (`upsert_globals`, `remove_global_ids`):
  ```cpp
  struct GlobalDecl {
      std::string id;
      std::string name;
      TelosType type{};  // MUST be Mutex<T> or Atomic<T>
      Expr init;         // constant pure initial value of inner T
      bool operator==(const GlobalDecl&) const = default;
  };
  ```
- Extend `UnaryOp` with `BitNot` (`~`) and `BinaryOp` with `Rem` (`%`), `BitAnd` (`&`), `BitOr` (`|`), `BitXor` (`^`), `Shl` (`<<`), `Shr` (`>>`).

### 3.2 New Expressions & Statements
- **Expressions (`Expr::Variant`)**:
  - `LitU32 { uint32_t value = 0; }`, `LitU64 { uint64_t value = 0; }`, `LitF32 { float value = 0.0f; }`, `LitF64 { double value = 0.0; }` (equality uses bit-level comparison for floats so `NaN` / `-0.0` round-trip bijectively!).
  - `Cast { TelosType target_type; std::unique_ptr<Expr> operand; }`
  - `BoxNew { TelosType elem_type; std::unique_ptr<Expr> value; }` (returns `Result<Box<T>, I32>`)
  - `BufAlloc { TelosType elem_type; std::unique_ptr<Expr> len; }` (returns `Result<Buf<T>, I32>`)
  - `BufLen { std::unique_ptr<Expr> buf; }` (returns `I64`, always `>= 0`)
  - `BufAsSlice { std::string var_name; }` (borrows `buf<T>` as `slice<T>`)
  - `BufAsMutSlice { std::string var_name; }` (mutably borrows `buf<T>` as `mut_slice<T>`)
  - `MutexNew { TelosType elem_type; std::unique_ptr<Expr> init; }` (returns `Mutex<T>`)
  - `AtomicNew { TelosType elem_type; std::unique_ptr<Expr> init; }` (returns `Atomic<T>`)
  - `AtomicLoad { std::unique_ptr<Expr> target; MemoryOrder order = MemoryOrder::SeqCst; }`
  - `AtomicFetchAdd { std::unique_ptr<Expr> target; std::unique_ptr<Expr> delta; MemoryOrder order = MemoryOrder::SeqCst; }` (returns previous `T`)
  - `AtomicCas { std::unique_ptr<Expr> target; std::unique_ptr<Expr> expected; std::unique_ptr<Expr> desired; MemoryOrder success_order = MemoryOrder::SeqCst; MemoryOrder failure_order = MemoryOrder::Acquire; }` (returns `Bool`)
  - `Spawn { std::string callee_id; std::vector<Expr> args; }` (returns `ThreadHandle<R>`)
  - `Join { std::string handle_var; }` (returns `R`)
- **Statements (`Stmt::Variant`)**:
  - `SliceSet { std::string var_name; Expr index; Expr value; }` (writes `value` into `mut_slice<T>` or owned `buf<T>`)
  - `AtomicStore { Expr target; Expr value; MemoryOrder order = MemoryOrder::SeqCst; }`
  - `WithLock { Expr mutex_expr; std::string guard_name; std::vector<Stmt> body; }` (`guard_name` binds `mut_ref<T>` inside `body`)

### 3.3 Canonical S-Expression & JSON/Lite3 Bijection (`ir_version: 1 | 2 | 3 | 4`)
- `uses_v4_features(mod)` detects any `globals`, `EffectBits::Thread`, or v4 `TypeKind`/`UnaryOp`/`BinaryOp`/`Expr`/`Stmt`.
- Outputs for `ir_version: 1`, `2`, and `3` stay 100% byte-for-byte unchanged!
- **Canonical S-Expr Forms**:
  - Types: `u32`, `u64`, `f32`, `f64`, `(mut_slice i32)`, `(box (struct "Node"))`, `(buf i32)`, `(mutex i64)`, `(atomic i64)`, `(thread_handle i64)`
  - Decl: `(global "g_cnt" "g_cnt" (mutex i64) (i64 0))`
  - Numerics/Casts: `(u32 42)`, `(u64 99)`, `(f32 1.5)`, `(f64 3.14)`, `(cast u64 (var x))`, `(~ (var x))`, `(% a b)`, `(& a b)`, `(| a b)`, `(^ a b)`, `(<< a b)`, `(>> a b)`
  - Buffers/Heap: `(box_new i32 (i32 7))`, `(buf_alloc i32 (i64 16))`, `(buf_len (var b))`, `(buf_as_slice b)`, `(buf_as_mut_slice b)`, `(slice_set s (var i) (i32 9))`
  - Concurrency: `(mutex_new i64 (i64 0))`, `(atomic_new i64 (i64 0))`, `(atomic_load seq_cst (var a))`, `(atomic_store seq_cst (var a) (i64 1))`, `(atomic_fetch_add acq_rel (var a) (i64 1))`, `(atomic_cas seq_cst acquire (var a) (i64 0) (i64 1))`, `(with_lock (var g_cnt) g (deref_set g (+ (deref (var g)) (i64 1))))`, `(spawn "fn_worker" (borrow m) (i64 1000))`, `(join t)`
- Float literals serialize via exact round-trip decimal (`std::to_chars`) or hex/bit-preserving representation (handling `NaN`/`±Inf`/`-0.0` cleanly in JSON/Lite3/S-expr!).

---

## 4. Section 2: Type Checking, Must-Join / Pinned-Borrow Checking & Z3 Proofs

### 4.1 `TelosTypeChecker` Extensions (`src/ir/typecheck.cpp`)
- **Iterative Type-Cycle DFS**: Replace recursive DFS in `validate_type_decls` with an explicit stack (Task 0). Note: `Box<T>` and `Buf<T>` are pointer-indirected (like `Slice<T>`), so `struct Node { val: i32; next: result<box<Node>, i32>; }` is allowed and non-cyclic in value size!
- **`GlobalDecl` Validation**: Must have type `Mutex<T>` or `Atomic<T>`, unique symbol ID/name, pure constant `init` matching inner `T`; globals are visible in every function's root scope as immutable-binding `Mutex<T>`/`Atomic<T>` values (never movable by value, accessed via `WithLock`/`Atomic*` or `Borrow(g)` -> `Ref<Mutex<T>>`/`Ref<Atomic<T>>`).
- **Second-Class `MutSlice<T>`**: Same scoped-borrow rules as `MutRef<T>` (allowed as function parameters and ephemeral `Call` arguments via `BufAsMutSlice`; forbidden in `Let`, aggregates, `Return`, and `Spawn`).
- **Memory & Allocation**:
  - `BoxNew` / `BufAlloc`: require `EffectBits::Alloc`, inner `T` must be non-`Void` and non-borrow; `BufAlloc` `len` must be `I64` or `I32`.
  - `Deref` / `DerefAssign` / `FieldGet` / `FieldSet`: extend cleanly to `Box<T>` (owned heap deref does NOT require `WriteMem` on local owned `box<T>`, matching local `Struct`/`Own<T>`).
  - `SliceIndex` / `SliceLen`: work on `Slice<T>`, `MutSlice<T>`, and `Buf<T>`.
  - `SliceSet`: works on `MutSlice<T>` (requires `EffectBits::WriteMem`) or owned local `Buf<T>`.
- **Concurrency & `Send`/`Sync` Rules**:
  - `Atomic<T>`: `T` must be `Bool`, `I32`, `I64`, `U32`, or `U64`. `AtomicFetchAdd` requires integer `T` (not `Bool`). All `Atomic*` operations accept `Atomic<T>` or `Ref<Atomic<T>>` (no `MutRef` needed — atomics provide interior synchronized mutability!). `AtomicCas` enforces C++11/LLVM ordering legality (`failure_order` cannot be `Release` or `AcqRel`, and `failure_order` cannot be stronger than `success_order`).
  - `WithLock(mutex_expr, guard_name, body)`: requires `EffectBits::Lock`; `mutex_expr` must be `Mutex<T>` or `Ref<Mutex<T>>`; binds `guard_name: MutRef<T>` in fresh inner scope (within `body`, `FieldSet`/`DerefAssign` on `guard_name` is authorized by `EffectBits::Lock` — or requires `Lock | WriteMem`, let's allow `EffectBits::Lock` to cover mutating the mutex-guarded payload directly so locked critical sections don't need redundant `WriteMem`!).
  - `Spawn(callee_id, args...)`: requires `EffectBits::Thread`; `callee_id` must be an internal `FuncDecl` (not `extern`); **forbids any `MutRef<T>` or `MutSlice<T>` argument** (`DataRaceHazard` — zero unsynchronized shared mutable state across threads!); allows Copy values, moved `Own`/`Box`/`Buf`/`Mutex`/`Atomic`, and shared `Ref<T>`/`Slice<T>` (including `Ref<Mutex<T>>` and `Ref<Atomic<T>>`).
  - `Join(handle_var)`: requires `EffectBits::Thread`; `handle_var` must have type `ThreadHandle<R>`; returns `R`.

### 4.2 `TelosBorrowChecker` Extensions (`src/ir/borrow_check.cpp`)
- **Affine Non-Copy Types**: `Box<T>`, `Buf<T>`, `Mutex<T>`, `Atomic<T>`, `ThreadHandle<R>`, `MutSlice<T>` (plus any `Struct`/`Enum`/`Result` containing them).
- **Exclusive `MutSlice<T>` Aliasing**: `BufAsMutSlice(b)` counts as a mutable borrow of `b` and `BufAsSlice(b)` counts as a shared borrow of `b` in the call-site aliasing exclusivity law (`BorrowConflict` on conflicting borrows or simultaneous move!).
- **Global Immutability**: Moving a `GlobalDecl` (`Mutex`/`Atomic`) by value is forbidden (`CannotMoveGlobal`); globals are accessed via `WithLock`, `Atomic*`, or `Borrow(g)`.
- **Must-Join `ThreadHandle<R>` Law**:
  - Track every local `ThreadHandle<R>` variable (`handle_state`: `Live` -> `Joined` on `Expr::Join`).
  - If a `ThreadHandle<R>` is still `Live` (or `MaybeJoined` after an `If`/`Match`) at `Stmt::Return`, scope exit, `Stmt::Assign` overwrite, or across a `While` back-edge without joining, emit `RepairDiagnostic(stage=Validate, code="UnjoinedThread", json_path)`!
  - Forbid returning `ThreadHandle<R>` or storing `ThreadHandle<R>` in a `Struct`/`Enum`/`Result`/`Box` (keeps scoped join + zero-malloc stack trampoline 100% sound!).
- **Pinned-Borrow Law for `Spawn`**:
  - When `let t = spawn(fn, borrow(x), buf_as_slice(b));` runs, record `t -> pinned_vars = {x, b}`!
  - While ANY live (unjoined) `ThreadHandle` pins variable `v`: any `Assign(v)`, `FieldSet(v)`, `DerefAssign(v)`, `SliceSet(v)`, `BorrowMut(v)`, `BufAsMutSlice(v)`, move of `v`, or `WithLock` on non-mutex mutation emits **`SpawnedBorrowConflict`**! (Note: `Borrow(m)` / `WithLock(m)` on a `Mutex<T>` or `Atomic*` on an `Atomic<T>` IS explicitly allowed while pinned — that's the entire point of sharing `ref<mutex<T>>` / `ref<atomic<T>>` across threads!)
  - When `join(t)` executes, release `t`'s pins!

### 4.3 Z3 Verification Extensions (`src/verify/vc_prover.cpp`)
- **Unsigned & Bitwise `QF_BV`**:
  - `U32` -> `bv32`, `U64` -> `bv64`; comparisons use unsigned `z3::ult`/`ule`/`ugt`/`uge`; `Div`/`Rem` use `z3::udiv`/`z3::urem` with `DivByZero` (`rhs != 0`) check; signed `Rem` uses `z3::srem` with `rhs != 0 && !(lhs == MIN && rhs == -1)` (`DivByZero` + `SignedOverflow`) check.
  - `BitAnd`/`BitOr`/`BitXor`/`BitNot` -> `a & b`, `a | b`, `a ^ b`, `~a`.
  - `Shl`/`Shr`: prove `path_cond => (0 <= rhs < bit_width)` (`ShiftOutOfRange` + concrete `witness_json`)! Signed `Shr` uses arithmetic shift (`z3::ashr`), unsigned `Shr` uses logical shift (`z3::lshr`).
- **IEEE-754 `F32`/`F64`**:
  - Z3 `ctx.fpa_sort<8, 24>()` / `ctx.fpa_sort<11, 53>()` with `ctx.fpa_rounding_mode()` (`RNE`) for `+ - * / -x` and `< <= > >= == !=`.
- **Explicit `Cast<T>`**:
  - Int-to-int widening (`sext`/`zext`), narrowing (`extract`), int↔float (`fpa_to_sbv`/`fpa_to_ubv`/`sbv_to_fpa`/`ubv_to_fpa`), float↔float (`fpa_to_fpa`), bool↔int (`ite(b, 1, 0)` / `x != 0`).
- **Mutable Slices & Owned Buffers**:
  - `MutSlice<T>` and `Buf<T>` use the exact same `{len: bv64 >= 0, data: Array<bv64, elem>}` `SymVal` representation as `Slice<T>`.
  - `Stmt::SliceSet(var, idx, val)` proves `0 <= idx_64 < len` (`SliceOutOfBounds` + witness) and updates `env[var].slice_data = z3::store(*env[var].slice_data, idx_64, val)`!
  - `Expr::BufAlloc(elem, len)` proves `len_64 >= 0` (`NegativeAllocSize` + witness) and models `Ok` payload with `slice_len == len_64`!
- **Concurrency Soundness**:
  - `Stmt::WithLock(m, guard, body)`: havocs the guarded inner `SymVal` upon lock acquisition (accounting for concurrent thread writes prior to acquiring the lock), binds `guard`, verifies all VCs/overflows/bounds inside `body`, and propagates modifications cleanly.
  - `AtomicLoad` / `AtomicFetchAdd` / `AtomicCas`: return fresh symbolic values of `T` / `Bool` (soundly over-approximating concurrent thread updates).

---

## 5. Section 3: `insight::ConcurrencyAnalyzer` & Proof-Powered LLVM 18 Lowering

### 5.1 `GraphLowerer` & Stage 3c `insight::ConcurrencyAnalyzer` (`src/verify/graph_lower.cpp`, `src/verify/verifier.cpp`)
- **Graph Conventions Matched Verbatim to `project_insight/src/analysis/concurrency_analyzer.cpp`**:
  - Create one canonical `DataKind::Variable` node per `GlobalDecl` (`type = "pthread_mutex_t"` for `Mutex<T>`, `"std::atomic"` for `Atomic<T>`) and per local `Mutex<T>` variable.
  - Propagate `EdgeKind::POINTS_TO` when passing `Borrow(m)` to a callee or `Spawn` parameter `ref<mutex<T>>` so `ConcurrencyAnalyzer::resolve_target_lock` resolves borrowed mutexes back to their canonical lock `NodeId`!
  - For `Stmt::WithLock(mutex_expr, guard, body)`:
    - Emit lock acquire BB (`callee_name = "telos::mutex::lock"`, `EdgeKind::CALLS` to synthetic lock symbol `"telos::mutex::lock"`, `EdgeKind::USES` / `PARAM_BINDING` to canonical mutex `NodeId`).
    - Lower `body` with an active lock stack; before EVERY `Stmt::Return` inside `body`, emit an unlock BB (`callee_name = "telos::mutex::unlock"`, referencing all enclosing active locks in LIFO order!) before jumping to `ScopeExit` -> `FunctionExit`!
    - On normal fallthrough out of `body`, emit the matching unlock BB (`telos::mutex::unlock`).
  - For `Expr::Spawn(callee_id, args)`: emit `EdgeKind::CALLS` + `EdgeKind::INVOKE_CALL` to `callee_id` with `PARAM_BINDING` so `ConcurrencyAnalyzer`, `IFDSSolver`, `GraphStatsAnalyzer`, and `SDGSlicer` traverse spawned functions cleanly.
- **Verifier Stage 3c (`src/verify/verifier.cpp`)**:
  - `TelosVerifyOptions::strict_concurrency = true;` and `TelosVerificationReport::concurrency_violations = 0;`.
  - Runs `insight::ConcurrencyAnalyzer(lowered.graph, icfg, cfg).analyze()` with `custom_lock_patterns = {"telos::mutex::lock"}` and `custom_unlock_patterns = {"telos::mutex::unlock"}`.
  - Maps every `ConcurrencyFinding` (`DeadlockCycle` with `cycle_summary`, `DoubleLock`, `UnbalancedLock`, `UnbalancedUnlock`, `DataRaceHazard`, `SharedMemoryRace`) to `RepairDiagnostic(stage=Validate, code="ConcurrencyViolation", json_path, message)`. Fails verification when `opts.strict_concurrency && report.concurrency_violations > 0`.

### 5.2 Zero-Runtime LLVM 18.1.3 Native Lowering (`src/codegen/llvm_codegen.cpp`, `src/codegen/c_header_emitter.cpp`)
- **Linux x86-64 Verified Layout Constants**:
  - `pthread_mutex_t`: `[5 x i64]` (`sizeof = 40`, `align = 8`, `PTHREAD_MUTEX_INITIALIZER` = all-zeros verified on host glibc!).
  - `pthread_t`: `i64` (`sizeof = 8`).
  - `Mutex<T>`: `{ [5 x i64] mtx, T data }`. Module `GlobalDecl` emits an LLVM `GlobalVariable` zero-initialized for `mtx` + constant `init` for `data`! Local `MutexNew(init)` zero-initializes `mtx` + stores `init` into `data`, and registers a LIFO drop (`pthread_mutex_destroy(&m.mtx)`).
  - `Atomic<T>`: LLVM storage type of `T` (`i8` for `Bool`, `i32` for `I32`/`U32`, `i64` for `I64`/`U64`, aligned to `sizeof(T)`). Lowers `AtomicLoad` -> `LoadInst::setAtomic(ord)`, `AtomicStore` -> `StoreInst::setAtomic(ord)`, `AtomicFetchAdd` -> `CreateAtomicRMW(Add, ptr, delta, align, ord)`, `AtomicCas` -> `CreateAtomicCmpXchg(ptr, expected, desired, align, succ_ord, fail_ord)` + `extractvalue 1` (`i1`)!
  - `WithLock(m, guard, body)`: calls `pthread_mutex_lock(&m.mtx)`, binds `guard` to GEP `&m.data`, lowers `body` with active unlock cleanup stack (emitting `pthread_mutex_unlock(&m.mtx)` on every `Stmt::Return` inside `body` AND on normal fallthrough!).
  - **Zero-Malloc Scoped `Spawn` / `Join`**:
    - Entry-block stack `alloca` `%telos.spawn.pkt.N = type { <arg_types...>, <ret_type_or_i8> }` + `pthread_t` slot!
    - Generates `internal ptr @__telos_spawn_trampoline_N(ptr %raw_pkt)` that unpacks args from `%raw_pkt`, calls `callee(args...)`, stores `ret` into `%raw_pkt->result`, and returns `null`.
    - `Spawn` packs args into the stack packet and calls `pthread_create(&tid, null, trampoline, &pkt)`.
    - `Join` calls `pthread_join(tid, null)` and loads `result` directly from `&pkt->result`!
    - **ZERO `malloc` / ZERO `free` for thread spawning!**
  - **Deterministic LIFO RAII Drop (`Box<T>` & `Buf<T>` & local `Mutex<T>`)**:
    - Each owned local `Box<T>` (`ptr`) / `Buf<T>` (`{ ptr, i64 }`) / local `Mutex<T>` gets an entry-block `i1` live-flag `alloca` (`true` on init/assign, `false` on move/return-move, conditional `free`/`pthread_mutex_destroy` on overwrite, scope exit, and early `Stmt::Return`!). Using a 1-byte live-flag that LLVM `mem2reg` + `SimplifyCFG` folds away to zero branches on straight-line moves guarantees **100% sound drop semantics even across conditional moves in `If`/`Match`**!
    - `BoxNew(val)` calls `malloc(sizeof(T))`; `BufAlloc(len)` checks `len < 0` or `mul_overflow(len, sizeof(T))` -> `Err(-1)`, calls `malloc(max(1, bytes))`, returning `Err(-1)` on `NULL` or `Ok({ptr, len})`.
  - **`MutSlice<T>` & Systems Numerics**:
    - `MutSlice<T>` lowers as `{ ptr, i64 }` with `noalias` on `MutSlice<T>` params, zero-bounds-check `CreateInBoundsGEP` + `CreateStore` for `SliceSet`!
    - `u32`/`u64`/`f32`/`f64`, `% & | ^ ~ << >>`, `Cast<T>` lower to exact LLVM integer/FP instructions (`udiv`/`urem`/`lshr`/`icmp u*`, `fadd`/`fsub`/`fmul`/`fdiv`/`fcmp o*`).
  - **Linker**: `TelosLlvmBackend::link_executable` accepts `bool link_pthread = false` (or auto-passes `-pthread` on Linux — passing `-pthread` is standard and zero-cost on glibc >= 2.34 where `libpthread` is merged into `libc`, while guaranteeing compatibility on older glibc too!).
  - **C ABI `.h` Header**: Emits `uint32_t`, `uint64_t`, `float`, `double`, `typedef struct { T* data; int64_t len; } telos_mut_slice_<T>;`, `T*` for `box<T>`, and clean C11/C++20 prototypes!

---

## 6. Section 4: CLI / MCP Extensions & Complete Verification Plan

### 6.1 CLI & MCP (`v0.4.0`)
- Bump `CMakeLists.txt` `VERSION 0.4.0` and `kTelosVersion = "0.4.0"`.
- Add `--no-strict-concurrency` to `telos verify`, `run`, `build`, `test`, `synth-tests`, `mutate`, `patch` (default `strict_concurrency = true`).
- Add optional `strict_concurrency` boolean to MCP `telos_verify` and `telos_mutate_audit`.
- Emit `"concurrency_violations"` and `"paths_truncated"` in `report_to_json`.

### 6.2 Verification Plan (6 Reviewer-Gated Tasks → 11 CTest Suites)
1. **Task 0 (M3 Minor Housekeeping)**: `paths_truncated`, `require_zero_spec_ambiguity` doc comment, iterative type-cycle DFS, `telos patch --no-strict-taint/--no-strict-typestate`, schema wording; 9/9 existing CTest suites green.
2. **Task 1 (`TelosIR` v0.4, Codecs, `TelosTypeChecker` & `TelosBorrowChecker` — `test_telos_ir` + `test_telos_borrow`)**:
   - Exact JSON ↔ Lite3 ↔ S-expr bijection for all v4 types, `GlobalDecl`, bitwise/float/cast, `mut_slice`/`box`/`buf`, `mutex`/`atomic`/`thread_handle`, `WithLock`/`Spawn`/`Join`/`SliceSet`, preserving v1/v2/v3 byte-for-byte.
   - `UnjoinedThread`, `SpawnedBorrowConflict`, `DataRaceHazard` (passing `mut_ref`/`mut_slice` to `spawn`), `CannotMoveGlobal`, `MutSlice` `BorrowConflict`, invalid `AtomicCas` ordering, and valid multi-thread sharing of `ref<mutex<T>>`/`ref<atomic<T>>`/`slice<T>`.
3. **Task 2 (Z3 Numerics/Bitwise/Shift/FP/MutSlice VCs + `insight::ConcurrencyAnalyzer` — `test_telos_concurrency`)**:
   - `ShiftOutOfRange` (`x << 32` rejected with witness; `requires 0 <= s && s < 32` proved), unsigned `DivByZero`, `f64` contract proof, `mut_slice<i32>` `SliceSet` bounds proof + off-by-one `SliceOutOfBounds`, `BufAlloc` `NegativeAllocSize`.
   - `insight::ConcurrencyAnalyzer`: AB/BA `DeadlockCycle` across 2 functions rejected (`ConcurrencyViolation`), interprocedural `DoubleLock` rejected, valid ordered lock hierarchy (`M1 -> M2` in both functions) + early-return `with_lock` passes cleanly!
4. **Task 3 (LLVM 18 Lowering for Numerics/Bitwise/Cast/`mut_slice`/`box`/`buf` RAII Drop & C ABI `.h` — `test_telos_llvm`)**:
   - Native C11/C++20 AOT parity vs `clang-18 -O2` for `u32`/`u64`/`f32`/`f64`, bitwise hash kernel, `cast<T>`, `mut_slice<i32>` in-place `scale_slice` (`noalias`, zero bounds checks), `box_new`/`buf_alloc` with early-return deterministic RAII drop (zero leaks!), and M1 3-Layer `Hello, World!` bit-for-bit parity 100% green!
5. **Task 4 (Native LLVM 18 `atomic<T>`, `mutex<T>` + `with_lock`, Zero-Malloc `spawn`/`join` — `test_telos_threads`)**:
   - Multi-threaded native AOT & ORC JIT stress tests:
     - 4 threads concurrently incrementing a shared `GlobalDecl` `mutex<i64>` (`4 × 25,000 = 100,000` exact!).
     - 4 threads concurrently running `atomic_fetch_add` & `atomic_cas` spin-update on a shared `atomic<i64>` (`4 × 25,000 = 100,000` exact!).
     - Fork-join parallel `slice<i32>` sum splitting a stack array across 2 scoped `spawn` threads borrowing `slice<i32>` with zero heap allocation and returning the exact combined sum!
     - Early `return` inside `with_lock` releases the mutex cleanly (verified by immediately re-acquiring the mutex on the caller thread without deadlocking!).
6. **Task 5 (CLI `--no-strict-concurrency`, `-pthread`, MCP, M4 E2E & `v0.4.0` Docs — `test_telos_e2e`)**:
   - CLI `telos verify` rejecting AB/BA `DeadlockCycle` (exit `2`, `ConcurrencyViolation`), CLI `telos build` + executing a real multi-threaded native ELF binary (exit `0`, exact output `100000`), MCP verifying & JIT-running concurrent modules, updated `README.md`, 11/11 CTest suites green, zero Clang in `ldd build/telos`, zero LLVM in `libtelos_verify.a`, untouched `project_insight` 478/478 tests green!
