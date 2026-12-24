# Telos Milestone 8b Design: Scoped Bump `Arena` & `libconveyor` Telos Port

## Goals
1. **Scoped Bump `Arena` in Telos IR v7 (`0.8.0`)**:
   - Deterministic O(1) bump-pointer allocation (`arena_alloc`) with zero `EffectBits::Alloc` on the hot path and single-call RAII slab release on scope exit.
   - Compile-time borrow safety: escaping arena slices (`EscapingStackBorrow`) and resetting an arena while borrowed (`ArenaResetWhileBorrowed`) are statically rejected by `TelosBorrowChecker`.
   - Z3 formal verification of `arena_cap`, `arena_used`, and allocated slice length (`slice_len(s) == len`) so subsequent slice accesses incur zero runtime bounds checks.
2. **`libconveyor` Proving Ground (`telos` branch)**:
   - Multi-module Telos IR v7 workspace (`conveyor_ring`, `conveyor_kalman`, `conveyor_segment`, `conveyor_pool`) exercising `align(64)`, `stack_buf`, `linear_handle`/`linear struct`, `arena`, Z3 bounds/overflow proofs, and `llvm.assume`.
   - Seamless CMake integration via `TelosMacros.cmake` (`LIBCONVEYOR_USE_TELOS=AUTO|ON|OFF`), full ABI parity checks, and 100% pass rate across all `libconveyor` unit, consistency, multi-thread, partial-IO, adaptive, and stress tests.

## Part 1: Scoped Bump `Arena` Specification (IR v7)

### Type & Expressions
- `TypeKind::Arena` — printed/parsed as `arena`.
  - Owned non-Copy type (`type_needs_drop == true`, `type_contains_pointer == true`).
  - Layout: `typedef struct telos_arena { uint8_t* base; int64_t cap; int64_t offset; } telos_arena;` (24 bytes, align 8).
- `Expr::ArenaCreate { cap: unique_ptr<Expr>, align_bytes: uint32_t }`
  - S-expr: `(arena_create <cap_i64> [(align N)])`
  - Returns `result<arena, i32>`. Requires `EffectBits::Alloc`.
  - Runtime: if `cap < 0` returns `Err(-1)`. Allocates `max(1, cap)` bytes via `malloc` (or `posix_memalign` when `align_bytes > 16`), returning `Ok(Arena{base, cap, 0})` or `Err(-1)` on OOM.
- `Expr::ArenaAlloc { var_name: string, elem_type: TelosType, len: unique_ptr<Expr>, align_bytes: uint32_t }`
  - S-expr: `(arena_alloc <arena_var> <T> <len_i64> [(align N)])`
  - `<arena_var>` must have type `arena`, `own<arena>`, or `mut_ref<arena>`.
  - `<T>` must be Copy/scalar (`!type_needs_drop`, `is_copy_type`) so O(1) bulk reset/drop is sound.
  - Returns `result<mut_slice<T>, i32>`. Requires `EffectBits::WriteMem` (NO `EffectBits::Alloc`!).
  - Runtime: computes `req_align = max(align_bytes, effective_type_align(T))`, aligns `offset` up to `req_align`, checks `len >= 0`, `smul_with_overflow(len, sizeof(T))`, and `aligned_off + bytes <= cap`; on success advances `offset = aligned_off + bytes` and returns `Ok({ base + aligned_off, len })`, else `Err(-1)`.
- `Expr::ArenaUsed { arena: unique_ptr<Expr> }` / `Expr::ArenaCap { arena: unique_ptr<Expr> }`
  - S-expr: `(arena_used <expr>)`, `(arena_cap <expr>)`
  - Accepts `arena`, `own<arena>`, `ref<arena>`, or `mut_ref<arena>`. Returns `i64`.
- `Stmt::ArenaReset { var_name: string }`
  - S-expr: `(arena_reset <arena_var>)`
  - `<arena_var>` must have type `arena`, `own<arena>`, or `mut_ref<arena>`. Requires `EffectBits::WriteMem`.
  - Runtime: sets `arena.offset = 0` in one store.

### Borrow-Checker Safety Rules
- `arena_alloc(a, ...)` registers the resulting slice (including when extracted from `match (var r) (arm "Ok" s ...)`) as borrowing from `a` (`stack_slice_origin`).
- Returning a slice derived from a local `arena` fails with `EscapingStackBorrow`.
- Calling `arena_reset(a)` while any in-scope variable (or match binding) holds a slice derived from `a` fails with `ArenaResetWhileBorrowed`.
- Re-assigning a variable with a non-arena slice or leaving the inner scope clears the borrow cleanly, allowing subsequent `arena_reset(a)`.

### Z3 Proof Rules
- `SymVal` tracks `arena_cap` and `arena_used` (64-bit signed bit-vectors with `0 <= arena_used <= arena_cap`).
- `arena_create(cap)` produces `Ok` with `arena_cap == cap`, `arena_used == 0` when `cap >= 0`.
- `arena_alloc(a, T, len)` produces `Ok` slice with `slice_len == len` (and `len >= 0`) and updates `arena_used` conservatively (`used <= used' <= cap`).
- `arena_reset(a)` sets `arena_used = 0`.
