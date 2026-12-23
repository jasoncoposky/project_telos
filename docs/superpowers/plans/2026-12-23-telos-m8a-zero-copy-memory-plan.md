# Telos Milestone 8a (Zero-Copy Memory & Systems Primitives) Implementation Plan

> **For agentic workers:** Execute task-by-task using TDD (failing test → minimal implementation → full verification → commit).

**Goal:** Implement Telos IR v7 (`kMaxIrVersion = 7`) adding `align(N)` struct/field/buffer alignment, `stack_buf<T, N>` fixed-capacity stack buffers, linear must-consume resource handles & structs, and Z3 proof-to-`llvm.assume` lowering with full C11 header parity.

**Architecture:** Additive IR v7 extensions flow strictly down the existing 4-layer Telos pipeline: `telos_ir` (IR AST, S-expr/Lite3 codecs, typecheck, borrow check) → `telos_verify` (Z3 VC prover & InsightGraph lowering, zero LLVM) → `telos_llvm` (LLVM 18 ABI/layout/lowering & C11 header emitter, zero Clang) → `telos_workspace` (cache key bump, zero L3KVG leakage).

**Architecture Diagram:**

```mermaid
graph TD
    subgraph "telos_ir (Zero LLVM/Z3/L3KVG)"
        IR["ir.hpp / ir.cpp (IR v7: align, StackBuf, linear)"]
        CODEC["codec_sexpr.cpp + codec_lite3.cpp"]
        TC["typecheck.cpp (v7 gate, align pow2, StackBuf bounds)"]
        BC["borrow_check.cpp (linear must-consume, EscapingStackBorrow)"]
        MONO["monomorphize.cpp + module_index.cpp"]
        IR --> CODEC
        IR --> TC
        IR --> BC
        IR --> MONO
    end

    subgraph "telos_verify (Zero LLVM/L3KVG)"
        GL["graph_lower.cpp"]
        Z3["vc_prover.cpp (static len(sb) == N)"]
        BC --> Z3
        TC --> GL
    end

    subgraph "telos_llvm (LLVM 18 Only, Zero Clang)"
        ABI["llvm_abi.cpp (packed align(N) struct layout + padding map)"]
        LOW["llvm_lower.cpp (alloca [N x T], posix_memalign, @llvm.assume)"]
        HDR["c_header_emitter.cpp (TELOS_ALIGNAS(N))"]
        Z3 -->|"VerifiedTelosModule"| LOW
        ABI --> LOW
        IR --> HDR
    end

    subgraph "telos_workspace"
        WS["workspace.cpp (telos.obj.v4 / telos.ws_lto.v8)"]
    end
```

**Tech Stack:** C++20, LLVM 18, Z3 (`dendron_smt_z3`), Lite3/Morphe (`lite3-cpp`), CMake/CTest, `gcc -std=c11` header syntax check.

## Global Constraints

- `kMaxIrVersion = 7`, `kTelosVersion = "0.8.0"`; 100% backwards-compatible with IR v1–v6 modules (Morphe builds untouched).
- `ZERO_CLANG_IN_TELOS`, `ZERO_LLVM_IN_NON_LLVM_LIBS`, `ZERO_L3KVG_OUTSIDE_WORKSPACE` strictly preserved.
- Zero runtime overhead for linearity (compile-time only) and zero `EffectBits::Alloc` for `stack_buf<T, N>`.
- All 14 CTest suites (13 existing + new `test_telos_memory`) and Morphe's 2,312 VCs + 2/2 CTest must pass.

---

### Task 1: IR v7 AST, S-Expr & Lite3/JSON Codecs, Index, Monomorphizer & Refactor Plumbing

**Files:**
- Modify: `include/telos/ir.hpp` (`kTelosVersion`, `kMaxIrVersion`, `TypeKind::StackBuf`, `TelosType::array_len`, `TelosType::is_linear`, `FieldDecl::align_bytes`, `StructDecl::align_bytes`, `StructDecl::is_linear`, `Expr::BufAlloc::align_bytes`, `Expr::StackBufZero`)
- Modify: `src/ir/ir.cpp` (copy/equality/factories: `make_stack_buf`, `make_linear_handle`)
- Modify: `src/ir/codec_sexpr.cpp` (encode/decode `(align N)`, `(linear true)`, `(linear_handle "Tag")`, `(stack_buf T N)`, `(stack_buf_zero T N)`, `(buf_alloc T n (align A))`)
- Modify: `src/ir/codec_lite3.cpp` (encode/decode JSON & Lite3 binary round-trip for all v7 fields/nodes)
- Modify: `src/ir/module_index.cpp`, `src/ir/monomorphize.cpp`
- Modify: `src/refactor/refactor_functions.cpp`, `src/refactor/refactor_graph.cpp`, `src/refactor/refactor_symbols.cpp`
- Create: `tests/test_telos_memory.cpp` (registered as `test_telos_memory` in `CMakeLists.txt`)

**Interfaces:**
- Produces: `TypeKind::StackBuf`, `TelosType::make_stack_buf(elem, len)`, `TelosType::make_linear_handle(tag)`, `Expr::StackBufZero`, `FieldDecl::align_bytes`, `StructDecl::align_bytes`, `StructDecl::is_linear`, `Expr::BufAlloc::align_bytes`.

- [ ] **Step 1:** Add `test_telos_memory` target in `CMakeLists.txt` and write initial IR v7 S-expr & JSON/Lite3 round-trip tests in `tests/test_telos_memory.cpp` (testing `align(64)` structs/fields, `buf_alloc(..., align 4096)`, `stack_buf<u8, 256>`, `stack_buf_zero`, `linear_handle`, and `linear struct`).
- [ ] **Step 2:** Implement IR v7 AST fields, constructors, codecs, `module_index.cpp`, `monomorphize.cpp`, and `refactor_*.cpp` traversal cases.
- [ ] **Step 3:** Build and run `test_telos_ir`, `test_telos_refactor`, and `test_telos_memory` — verify 100% PASS with `-Wall -Wextra`.
- [ ] **Step 4:** Commit Task 1 (`feat(ir): add IR v7 align, stack_buf, and linear resource AST and codecs`).

---

### Task 2: Typechecker & Borrow Checker — Alignment Validation, `StackBuf<T,N>` Non-Escaping Borrows & Linear Must-Consume Enforcement

**Files:**
- Modify: `include/telos/borrow_check.hpp` (declare `is_linear_type(...)`)
- Modify: `src/ir/typecheck.cpp` (IR v7 version gate, power-of-2 alignment `[1, 4096]`, `StackBuf` len `[1, 1048576]` & scalar/Copy elem, zero `Alloc` effect for `StackBufZero`, allow `StackBuf` in `BufLen`/`BufAsSlice`/`BufAsMutSlice`/`SliceIndex`/`SliceLen`/`SliceSet`/`SliceCopy`/`SliceLoadLe`/`SliceStoreLe`, reject linear types in Copy-only positions)
- Modify: `src/ir/borrow_check.cpp` (transitive `is_linear_type`, generalize `VarSlot::is_linear` must-consume across scope exit, return, overwrite, `if`/`else` join, `match` join, `while` loop invariance, emitting `UnconsumedLinearValue` / `LinearBranchMismatch`; track `StackBuf` slice borrows and reject escaping returns with `EscapingStackBorrow`)
- Test: `tests/test_telos_memory.cpp`

**Interfaces:**
- Consumes: Task 1 IR v7 AST & codecs.
- Produces: `is_linear_type(t, mod, imports)`, full compile-time diagnostics `InvalidAlignment`, `InvalidStackBufLen`, `InvalidStackBufElem`, `EscapingStackBorrow`, `UnconsumedLinearValue`, `LinearBranchMismatch`.

- [ ] **Step 1:** Add positive and negative typecheck/borrow tests to `tests/test_telos_memory.cpp` (bad alignment 3/8192, `stack_buf` len 0, escaping slice from local `stack_buf`, linear handle consume/return/destructure pass, leak on fallthrough, leak on early return, `if`/`else` branch mismatch, overwrite live linear var, double-consume).
- [ ] **Step 2:** Implement `typecheck.cpp` and `borrow_check.cpp` checks.
- [ ] **Step 3:** Build and run `test_telos_ir`, `test_telos_borrow`, `test_telos_memory` — verify 100% PASS.
- [ ] **Step 4:** Commit Task 2 (`feat(borrow): enforce align validation, non-escaping stack_buf borrows, and linear tokens`).

---

### Task 3: Z3 Verifier & Graph Lowering — Static `StackBuf<T, N>` Length & Bounds Proofs

**Files:**
- Modify: `src/verify/vc_prover.cpp` (propagate `len(sb) == N` on `StackBufZero`, `BufLen`, `BufAsSlice`, `BufAsMutSlice`, and direct `StackBuf` indexing/load/store/copy)
- Modify: `src/verify/graph_lower.cpp` (lower `Expr::StackBufZero` cleanly to InsightGraph)
- Modify: `src/verify/z3_common.hpp`, `src/verify/mutator.cpp` (handle `TypeKind::StackBuf` / `Expr::StackBufZero` where needed)
- Test: `tests/test_telos_memory.cpp`

**Interfaces:**
- Consumes: Task 1–2 validated `StackBuf` AST & borrow-checked modules.
- Produces: Z3-verified `VerifiedTelosModule` proving 0-OOB on static `stack_buf<T, N>` slices and rejecting out-of-bounds accesses with counterexamples.

- [ ] **Step 1:** Add Z3 verification tests in `tests/test_telos_memory.cpp` (in-bounds `stack_buf<u8, 64>` LE load/store/copy proves with 0 errors; `idx = 64` or `ofs = 61` u32 LE read fails Z3 with bounds counterexample).
- [ ] **Step 2:** Update `vc_prover.cpp`, `graph_lower.cpp`, `z3_common.hpp`, and `mutator.cpp`.
- [ ] **Step 3:** Build and run `test_telos_vc`, `test_telos_verify`, `test_telos_memory` — verify 100% PASS.
- [ ] **Step 4:** Commit Task 3 (`feat(verify): prove static stack_buf<T,N> bounds in Z3 VC prover`).

---

### Task 4: LLVM 18 Codegen (`align(N)`, `stack_buf`, `posix_memalign`, Proof-to-`llvm.assume`) + C11 Header Parity + Cache Bump

**Files:**
- Modify: `src/codegen/llvm_codegen_internal.hpp` (add `struct_field_llvm_index_` and `struct_effective_align_` maps on `ModuleLowerer`)
- Modify: `src/codegen/llvm_abi.cpp` (packed `align(N)` struct layout with explicit `[K x i8]` inter-field & tail padding, `lower_mem_type` for `TypeKind::StackBuf` → `[N x T]`, helper `field_llvm_index(struct_key, logical_idx)` and `effective_struct_align(struct_key)`)
- Modify: `src/codegen/llvm_lower.cpp` (use `field_llvm_index` for all struct GEP/extract/insert, `setAlignment` on allocas & globals, lower `StackBufZero` to entry-block `alloca [N x T]` + zero-init, `BufAsSlice`/`BufAsMutSlice` to `{ ptr, i64 N }`, `BufLen` to `ConstantInt(N)`, `BufAlloc` with `align_bytes > 16` to `posix_memalign` + `memset`, and emit entry-block `@llvm.assume(i1)` for pure side-effect-free `requires` clauses!)
- Modify: `src/codegen/c_header_emitter.cpp` (emit `TELOS_ALIGNAS(N)` macro and annotate over-aligned structs/fields; emit `T name[N]` / typedef for `StackBuf` if referenced)
- Modify: `src/workspace/workspace.cpp` (bump `telos.obj.v3` → `telos.obj.v4` and `telos.ws_lto.v7` → `telos.ws_lto.v8`)
- Test: `tests/test_telos_memory.cpp`

**Interfaces:**
- Consumes: Task 3 `VerifiedTelosModule`.
- Produces: Native LLVM 18 IR & object code with `align(N)` layout, zero-heap `alloca [N x T]`, `posix_memalign` 4096B buffers, `@llvm.assume` optimization hints, and C11-verified headers.

- [ ] **Step 1:** Add LLVM IR, JIT execution, and C11 header tests to `tests/test_telos_memory.cpp`:
  - `align(64)` struct `sizeof == 128` / field 2 offset `== 64` + `gcc -x c -std=c11 -fsyntax-only` header check.
  - `buf_alloc(u8, 4096, align 4096)` runtime pointer alignment `ptr % 4096 == 0`.
  - `stack_buf<u8, 256>` JIT execution (write + LE load/store round-trip) + LLVM IR check (`alloca [256 x i8]`, zero `calloc`/`malloc`).
  - Proof-to-`llvm.assume` LLVM IR check (`call void @llvm.assume`) + `-O3` dead-branch elimination test (`requires x >= 10` eliminates `if (x < 5) return 999;`).
- [ ] **Step 2:** Implement `llvm_abi.cpp`, `llvm_lower.cpp`, `c_header_emitter.cpp`, and `workspace.cpp` cache bump.
- [ ] **Step 3:** Build and run `test_telos_llvm`, `test_telos_memory`, `test_telos_workspace` — verify 100% PASS.
- [ ] **Step 4:** Commit Task 4 (`feat(codegen): lower align(N), stack_buf, posix_memalign, and Z3 requires to llvm.assume`).

---

### Task 5: Full Regression Suite, Architectural Boundary Checks & Morphe Verification

**Files:**
- Verify: `/home/darkfell/dev/project_telos` (all 14 CTest suites + architecture guards)
- Verify: `/home/darkfell/dev/lib/lite3-cpp` (clean rebuild with updated `telos`, 2,312 VCs + 2/2 CTest + benchmark check)

- [ ] **Step 1:** Run `ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure` (expect **14/14 PASS**).
- [ ] **Step 2:** Verify `ZERO_CLANG_IN_TELOS`, `ZERO_LLVM_IN_NON_LLVM_LIBS`, `ZERO_L3KVG_OUTSIDE_WORKSPACE`.
- [ ] **Step 3:** Rebuild & test Morphe (`lib/lite3-cpp` Release with `LITE3CPP_USE_TELOS=ON`) verifying all 9 modules, 2,312 VCs, 2/2 CTest, and no benchmark regressions.
- [ ] **Step 4:** Push `project_telos` to `main`.
