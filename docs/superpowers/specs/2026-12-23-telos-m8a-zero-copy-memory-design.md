# Telos Milestone 8a Design: Zero-Copy Memory & Systems Primitives (`ir_version = 7`)

**Date:** 2026-12-23
**Status:** Design Specification (Approved Direction — Pending Final Spec Review)
**Target Repo:** `/home/darkfell/dev/project_telos`
**Follow-Up Milestone:** M8b (Scoped Bump `Arena` + `libconveyor` Telos Port)

---

## 1. Goal & Motivation

Telos Milestone 8a introduces four zero-copy, zero-overhead systems primitives that eliminate false sharing, eliminate unnecessary heap allocations, statically prevent resource leaks, and feed Z3 formal proofs directly into the LLVM 18 optimizer:

1. **`align(N)` on Structs, Fields & Heap Buffers** — deterministic cache-line isolation (`align(64)` for lock-free atomic cursors) and page-aligned buffer allocations (`align(4096)` for direct I/O / `BufferPool` slabs) with bit-exact C11 `_Alignas(N)` header parity.
2. **`stack_buf<T, N>`** — fixed-capacity stack-allocated buffers with compile-time static length `N` known to Z3, zero `EffectBits::Alloc`, and borrow-checked non-escaping slice views.
3. **Linear Must-Consume Resource Tokens (`linear_handle` & `linear struct`)** — generalizes Telos's proven `ThreadHandle` linearity checker to arbitrary resource handles and structs (e.g., `libconveyor`'s pinned `ReadView` and pooled `WriteSegment`), turning leaked pins/buffers on any branch into compile-time errors.
4. **Proof-to-`llvm.assume` Lowering** — bridges Telos's type-enforced Z3 verification barrier (`VerifiedTelosModule`) directly into LLVM 18 via `@llvm.assume(i1)` + `nonnull`/`noalias`/`align` parameter attributes so `-O3` eliminates provably redundant bounds and alignment checks.

---

## 2. Backwards Compatibility & IR Version Gate

- Bump `kMaxIrVersion` from `6` to `7` and `kTelosVersion` to `"0.8.0"`.
- All existing `ir_version` 1–6 modules (including Morphe's 9-module workspace and all 13 CTest suites) continue to parse, verify, and compile with zero source changes.
- Typechecker enforces `ir_version >= 7` whenever any M8a construct is used:
  - `StructDecl::align_bytes > 0` or `FieldDecl::align_bytes > 0`
  - `Expr::BufAlloc::align_bytes > 0`
  - `TypeKind::StackBuf` or `Expr::StackBufZero`
  - `TelosType::is_linear == true` or `StructDecl::is_linear == true`
- Proof-to-`llvm.assume` lowering applies automatically to **all** verified functions across every IR version (universal compiler optimization, zero IR changes required).

---

## 3. Pillar 1: `align(N)` on Structs, Fields & Heap Buffers

### 3.1 IR & Codec Representation
- `FieldDecl`: add `uint32_t align_bytes = 0;`
- `StructDecl`: add `uint32_t align_bytes = 0;`
- `Expr::BufAlloc`: add `uint32_t align_bytes = 0;`
- **Validation (`typecheck.cpp`)**:
  - `align_bytes` must be `0` (natural alignment) or a power of two in `[1, 4096]`. Invalid values produce `InvalidAlignment` diagnostic.
- **S-expr syntax (`codec_sexpr.cpp`)**:
  - Struct: `(struct "WriteCursor" (align 64) (field "head" (atomic u64) (align 64)) ...)`
  - Aligned heap buffer: `(buf_alloc u8 n (align 4096))`
- **JSON / Lite3 syntax (`codec_lite3.cpp`)**:
  - Optional `"align": <u32>` on struct objects, field objects, and `buf_alloc` expressions (omitted when `0` to keep existing hashes/round-trips identical).

### 3.2 LLVM 18 Layout & Codegen (`llvm_abi.cpp`, `llvm_lower.cpp`)
- Compute `effective_struct_align(sd)`: max of `sd.align_bytes` and every field's `max(natural_align(f.type), f.align_bytes)`.
- Maintain `struct_field_llvm_index_` mapping `(canonical_struct_key, logical_field_idx) -> llvm_struct_elem_idx`:
  - When no `align_bytes > 0` is present on the struct or any field, emit the existing unpacked `llvm::StructType` (`logical_idx == llvm_idx`).
  - When over-alignment is requested on the struct or any field:
    1. Track running byte offset `cur_ofs = 0` using `DataLayout::getTypeAllocSize` and `DataLayout::getABITypeAlign`.
    2. Before each field `i`, compute `fa = max(abi_align(fty), f.align_bytes)`. If `pad = (fa - (cur_ofs % fa)) % fa > 0`, append `[pad x i8]` padding element and advance `cur_ofs += pad`.
    3. Record `field_llvm_idx[i] = field_tys.size()`, append `fty`, advance `cur_ofs += alloc_size(fty)`.
    4. After the last field, pad `cur_ofs` up to a multiple of `effective_struct_align(sd)` by appending `[tail_pad x i8]` if needed.
    5. Create a packed `llvm::StructType::create(ctx_, field_tys, "struct." + key, /*isPacked=*/true)` whose exact byte layout matches C11/C++20 `alignas(N)`!
- Set `alloca->setAlignment(llvm::Align(effective_align))` on all stack allocations of over-aligned structs and `gv->setAlignment(llvm::Align(effective_align))` on globals.
- For `Expr::BufAlloc` with `align_bytes > 16`: lower to `posix_memalign(&ptr, align_bytes, byte_size)` (zero-initialized via `memset`) instead of `calloc`, freeing via standard `free(ptr)` (valid per POSIX `posix_memalign`).

### 3.3 C11 Header Parity (`c_header_emitter.cpp`)
- Emit a portable `TELOS_ALIGNAS(N)` macro (`_Alignas(N)` in C11, `alignas(N)` in C++11+, `__attribute__((aligned(N)))` fallback).
- Annotate over-aligned exported structs and fields with `TELOS_ALIGNAS(N)` so C11 (`gcc -std=c11`) and C++20 callers observe identical `sizeof` and `offsetof`.

---

## 4. Pillar 2: `stack_buf<T, N>` (Fixed-Capacity Stack Buffer)

### 4.1 IR & Codec Representation
- `TypeKind::StackBuf` with `elem` (`T`) and `uint64_t array_len = 0` on `TelosType` (default `0` for non-`StackBuf`).
- Static helper: `TelosType::make_stack_buf(TelosType elem_t, uint64_t len)`.
- `Expr::StackBufZero { TelosType elem_type{}; uint64_t len = 0; }`.
- **S-expr syntax**:
  - Type: `(stack_buf u8 256)`
  - Expr: `(stack_buf_zero u8 256)`
- **JSON / Lite3 syntax**:
  - Type: `{"kind":"stack_buf","elem":"u8","len":256}`
  - Expr: `{"op":"stack_buf_zero","elem_type":"u8","len":256}`
- **Validation (`typecheck.cpp`)**:
  - `len` must satisfy `1 <= len <= 1048576` (`InvalidStackBufLen`).
  - `elem` must be a scalar primitive (`u8`, `i32`, `u32`, `i64`, `u64`, `f32`, `f64`, `bool`) or Copy struct (`InvalidStackBufElem`).
  - `StackBufZero` requires **no** `EffectBits::Alloc` (pure stack allocation!).
  - `BufAsSlice`, `BufAsMutSlice`, `BufLen`, `SliceIndex`, `SliceLen`, `SliceSet`, `SliceCopy`, `SliceLoadLe`, `SliceStoreLe` accept `StackBuf<T, N>` seamlessly alongside `Buf<T>`.

### 4.2 Borrow Checking (`borrow_check.cpp`)
- `StackBuf<T, N>` is affine (non-Copy, stack-owned, automatically released on frame exit — no heap drop call).
- `BufAsSlice(var)` / `BufAsMutSlice(var)` on a `StackBuf` variable produces a `Slice<T>` / `MutSlice<T>` **pinned to `var`** (reusing Telos's existing `BorrowOrigin` / `pinned_vars` tracking):
  - Moving or reassigning `var` while an active slice borrow exists is rejected (`BorrowedValueMoved` / `MutatedWhileBorrowed`).
  - Returning a `Slice<T>` / `MutSlice<T>` (directly or wrapped in a `Struct`/`Enum`/`Result`) whose origin is a local `StackBuf` is rejected (`EscapingStackBorrow`).

### 4.3 Z3 VC Verification (`vc_prover.cpp`)
- On `let sb: stack_buf<T, N> = stack_buf_zero<T, N>()`, assert `len(sb) == N` as a compile-time constant in the Z3 environment.
- On `buf_as_slice(sb)` / `buf_as_mut_slice(sb)`, propagate `slice_len(s) == N` directly into Z3, enabling static 0-OOB proofs for `slice_index`, `slice_set`, `slice_load_u32_le`, `slice_load_u64_le`, `slice_store_u32_le`, `slice_store_u64_le`, and `slice_copy`.

### 4.4 LLVM 18 Lowering (`llvm_lower.cpp`, `llvm_abi.cpp`)
- Lower `StackBuf<T, N>` storage to `alloca [N x llvm_T]` in the function entry block, zero-initialized via `llvm.memset` (or `store zeroinitializer` when `N * sizeof(T) <= 64`).
- `BufAsSlice(var)` / `BufAsMutSlice(var)` constructs `{ ptr_to_elem0, i64 N }` directly in registers — zero heap allocation, zero runtime length lookup.
- `BufLen(sb)` lowers directly to `ConstantInt(i64, N)`.

---

## 5. Pillar 3: Linear Must-Consume Resource Tokens (`linear_handle` & `linear struct`)

### 5.1 IR & Codec Representation
- `TelosType`: add `bool is_linear = false;` (valid on `TypeKind::Handle`).
  - Static helper: `TelosType::make_linear_handle(std::string tag)`.
  - S-expr: `(linear_handle "ReadPin")`
  - JSON/Lite3: `{"kind":"linear_handle","tag":"ReadPin"}`
- `StructDecl`: add `bool is_linear = false;`.
  - S-expr: `(struct "ReadView" (linear true) (field "data" (slice u8)) (field "pin" (linear_handle "ReadPin")))`
  - JSON/Lite3: optional `"linear": true` on struct object.
- **Transitive Linearity (`is_linear_type`)**:
  - `ThreadHandle<T>` is linear (existing behavior preserved).
  - `Handle<Tag>` with `is_linear == true` is linear.
  - `StructDecl` is linear if `sd.is_linear == true` OR any field's type is transitively linear.
  - `EnumDecl` / `Result<Ok, Err>` is linear if any payload / `Ok` / `Err` type is transitively linear.
  - `Own<T>` / `Box<T>` is linear if `T` is transitively linear.
  - Any linear type is strictly non-Copy (`is_copy_type` returns `false`).

### 5.2 Borrow Checker Enforcement (`borrow_check.cpp`)
- Track `is_linear` on every `VarSlot` (generalizing `is_thread_handle`):
  1. **Scope Exit / Return Check**: When leaving a lexical block or returning from a function, every `VarSlot` in the exiting scope(s) with `is_linear && state == MoveState::Owned` emits `UnconsumedLinearValue` (naming the variable and type/tag).
  2. **Overwrite Check**: Assigning to a variable whose `is_linear && state == MoveState::Owned` emits `UnconsumedLinearValue` (cannot silently overwrite an unconsumed token).
  3. **Branch Join Check**: At `if`/`else` and `match` merge points, if a linear variable is `Owned` on one branch and `Moved` on another, emit `LinearBranchMismatch` (must be consumed consistently across all reachable paths).
  4. **Loop Invariance Check**: A linear variable declared outside a `while` loop cannot be consumed inside the loop body (otherwise iteration 2 would double-consume or 0 iterations would leak); a linear variable declared *inside* a `while` loop must be consumed before the end of each iteration (`continue` or loop-body fallthrough).
  5. **Consumption Operations**: A linear value transitions `Owned -> Moved` when:
     - Passed by value to a function/extern call (callee now owns the obligation to consume/return it).
     - Returned via `Stmt::Return`.
     - Moved into a `StructLit`, `EnumLit`, `ResultOk`, `ResultErr`, or `Let` binding (ownership transfers to the new binding/aggregate).
     - Destructured via `match` (if payload is linear, the bound payload variable inherits linearity).
- **ABI / LLVM**: Identical zero-overhead representation to `Handle<Tag>` (`ptr`) and regular structs — linearity is 100% compile-time enforced with zero runtime cost.

---

## 6. Pillar 4: Proof-to-`llvm.assume` Lowering (Z3 → LLVM 18 Bridge)

### 6.1 Soundness Guarantee
`TelosLlvmBackend` only compiles `VerifiedTelosModule` / `VerifiedWorkspace`, whose type-enforced constructors are friends exclusively of `TelosVerifier`. Every `requires` clause on a function has already been verified at all internal call sites and forms part of the function's C ABI precondition contract.

### 6.2 Entry-Block Assumption Emission (`llvm_lower.cpp`)
At the start of every verified function body (after binding parameter allocas and before lowering statements):
1. **Parameter Attributes**:
   - When two or more `MutSlice<T>` parameters exist in a Telos function, Telos's borrow checker guarantees disjoint mutable aliasing at call sites — mark their data pointers `noalias` in LLVM IR when lowered via slice pointer params (for internal/LTO calls where ABI allows) or emit pointer-non-null assumptions when `requires` proves `slice_len(s) > 0`.
2. **Pure `requires` → `llvm.assume(i1)`**:
   - Define a strict side-effect-free predicate whitelist `is_assumable_requires_expr(const Expr&)`:
     - Allowed: `IntLit`, `BoolLit`, `Var`, `SliceLen`, `BufLen`, `FieldAccess` (pure struct/param fields), `Binary` (`==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, `||`, `+`, `-`, `*`, `&`, `|`, `^`, `<<`, `>>`), `Unary` (`!`, `-`), `Cast` (widening/narrowing integer casts).
     - Disallowed: any `Call`, `ExternCall`, `SliceIndex`, `SliceLoadLe`, division/modulo (could trap on 0 if unguarded), or memory-mutating ops.
   - For each top-level `requires` expr (recursively splitting top-level `&&` conjunctions so partial assumability still works):
     - If `is_assumable_requires_expr(e)` is true, lower `e` to `i1 %cond` in the entry block (with zero side effects and zero trapping instructions) and emit `llvm::Intrinsic::assume` (`call void @llvm.assume(i1 %cond)`).
3. **Cache Key Bump**:
   - Bump `telos.ws_lto.v7` → `telos.ws_lto.v8` and object cache version prefix in `workspace.cpp` so cached object files reflect the new `@llvm.assume` IR.

---

## 7. Architecture & Module Boundaries

| Component | Files Modified / Added | Architectural Invariant |
| :--- | :--- | :--- |
| **IR & Codecs** (`telos_ir`) | `include/telos/ir.hpp`, `src/ir/ir.cpp`, `src/ir/codec_sexpr.cpp`, `src/ir/codec_lite3.cpp`, `src/ir/typecheck.cpp`, `src/ir/monomorphize.cpp`, `src/ir/module_index.cpp` | Zero LLVM, zero Z3, zero L3KVG |
| **Borrow Checker** (`telos_ir`) | `include/telos/borrow_check.hpp`, `src/ir/borrow_check.cpp` | Must-consume linearity + non-escaping `StackBuf` borrows |
| **Z3 Verifier** (`telos_verify`) | `src/verify/vc_prover.cpp`, `src/verify/graph_lower.cpp`, `src/verify/mutator.cpp`, `src/verify/test_engine.cpp` | Zero LLVM, zero L3KVG; static `StackBuf` len `N` in Z3 |
| **Refactor** (`telos_refactor`) | `src/refactor/refactor_*.cpp` | Handle `StackBufZero` / `align_bytes` / `is_linear` cleanly |
| **LLVM 18 Codegen** (`telos_llvm`) | `src/codegen/llvm_abi.cpp`, `src/codegen/llvm_lower.cpp`, `src/codegen/c_header_emitter.cpp` | Zero Clang; `_Alignas` parity + `@llvm.assume` lowering |
| **Workspace Cache** (`telos_workspace`) | `src/workspace/workspace.cpp` | Cache version bump (`v8`); `ZERO_L3KVG_OUTSIDE_WORKSPACE` |
| **Test Suite** | `tests/test_telos_memory.cpp`, `CMakeLists.txt` | Dedicated CTest target covering all 4 pillars (+ negative tests) |

---

## 8. Verification & Acceptance Criteria

1. **`test_telos_memory` (new CTest target #14)**:
   - `align(64)` struct layout: verified via LLVM `DataLayout` (`sizeof` multiple of 64, field offsets at 64-byte boundaries) + emitted C11 header compiles cleanly with `gcc -x c -std=c11 -fsyntax-only` and matches `_Alignas(64)` offsets.
   - `buf_alloc(..., align(4096))`: runtime JIT/native test verifies `(uintptr_t)ptr % 4096 == 0`.
   - `stack_buf<u8, 256>`: Z3 proves in-bounds indexing/LE loads/stores with 0 runtime bounds checks; out-of-bounds index fails Z3; returning slice borrowing local `stack_buf` fails borrow check (`EscapingStackBorrow`); emitted LLVM IR contains `alloca [256 x i8]` and zero `malloc`/`calloc`.
   - Linear handles & linear structs: consuming via call/return/destructure passes; leaking on fallthrough, leaking on early return, branch mismatch (`if`/`else`), overwriting live linear var, and double-consume all fail borrow check with exact diagnostic codes (`UnconsumedLinearValue`, `LinearBranchMismatch`, `UseAfterMove`).
   - Proof-to-`llvm.assume`: emitted LLVM IR contains `call void @llvm.assume(i1` for `requires` preconditions; `-O3` dead-code-eliminates a provably unreachable guard branch guarded by `requires`.
2. **Full Regression Suite**:
   - `ctest` **14/14 PASS** in `project_telos`.
   - Architectural checks: `ZERO_CLANG_IN_TELOS`, `ZERO_LLVM_IN_NON_LLVM_LIBS`, `ZERO_L3KVG_OUTSIDE_WORKSPACE`.
   - Downstream Morphe (`lib/lite3-cpp`) full build (`2,312` VCs + `2/2` CTest) passes with zero regressions (and benchmark check against baseline).
