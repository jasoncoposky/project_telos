# Project Telos — Milestone 5c (`v0.5.2`) Implementation Plan

> **For agentic workers:** Execute via `subagent-driven-development` with fresh implementers per task and two-stage review (Stage 1 Spec Compliance → Stage 2 Code Quality) plus final cross-repo review.

**Goal:** Add `bitcast`, `subslice`, and `slice_copy` to `project_telos` (`v0.5.2`), complete `lite3-cpp` Waves 3–4 (writers, splits, erase, iterator, JSON/buffer read unification) with full differential oracle parity, add the circular-bootstrap CMake guard, and promote `lite3-cpp` `telos` → `main` while preserving legacy C++ on branch `cpp`.

**Spec:** `docs/superpowers/specs/2026-12-23-telos-m5c-byte-ops-lite3-waves34-design.md`

---

### Task 1 (`project_telos` `v0.5.2`): `Expr::BitCast`, `Expr::SubSlice`, `Stmt::SliceCopy` Across Full Compiler Pipeline

**Files (`project_telos`):**
- Modify: `CMakeLists.txt`, `include/telos/ir.hpp`, `src/cli/cli_common.hpp` (bump `0.5.1` → `0.5.2`, add AST nodes `Expr::BitCast`, `Expr::SubSlice`, `Stmt::SliceCopy` + builder helpers)
- Modify: `src/ir/json_codec.cpp`, `src/ir/sexpr_parser.cpp`, `src/ir/sexpr_printer.cpp` (bijective JSON & S-expr codecs)
- Modify: `src/ir/typecheck.cpp` (`InvalidBitCast`, `subslice` typing, `slice_copy` typing & `read_mem`+`write_mem` effects)
- Modify: `src/verify/borrow_check.cpp`, `src/verify/graph_lower.cpp`, `src/verify/z3_common.hpp`, `src/verify/vc_prover.cpp`, `src/verify/test_engine.cpp`, `src/verify/mutation.cpp`, `src/refactor/refactor_engine.cpp`, `src/workspace/module_index.cpp` (exhaustive visitor coverage + Z3 proofs for `BitCast`, `SubSliceOutOfBounds`, `SliceCopyOutOfBounds`!)
- Modify: `src/codegen/llvm_codegen.cpp` (`CreateBitCast`, null-safe `subslice` GEP, `CreateMemCpy` for `slice<u8>` src / `CreateMemMove` for `mut_slice<u8>` src)
- Modify: `tests/test_telos_ir.cpp`, `tests/test_telos_vc.cpp`, `tests/test_telos_llvm.cpp`, `tests/test_telos_e2e.cpp`, `README.md`

**Verification:**
- All 13/13 CTest suites PASS with 0 warnings under `-Wall -Wextra`, covering JSON/S-expr round-trips, `InvalidBitCast`, `SubSliceOutOfBounds`, `SliceCopyOutOfBounds`, valid Z3 proofs, JIT + AOT execution of bit-exact `-0.0`/custom NaN `bitcast`, `subslice` slicing, and overlapping `mut_slice` `slice_copy` (`memmove`) + non-overlapping `slice` `slice_copy` (`memcpy`).
- All 3 binary isolation checks PASS (`ZERO_CLANG_IN_TELOS`, `ZERO_LLVM_IN_NON_LLVM_LIBS`, `ZERO_L3KVG_OUTSIDE_WORKSPACE`).

---

### Task 2 (`lib/lite3-cpp-telos` branch `telos`): Wave 3 Verified Writers, B-tree Splits, Array Append & Erase

**Files (`lib/lite3-cpp-telos`):**
- Create: `telos/modules/lite3_node_write.telos`
- Create: `telos/modules/lite3_btree_write.telos`
- Modify: `telos/telos.workspace.json`
- Modify: `include/lite3_telos_shim.hpp`, `include/lite3_legacy_oracle.hpp`, `src/buffer.cpp`
- Modify: `test/test_telos_differential.cpp`

**Verification:**
- `telos ws verify --dir telos` (`ok: true`, 0 diagnostics) + `telos ws test --dir telos --require-path-complete` (`100.0%`).
- Ninja `LITE3CPP_USE_TELOS=ON` (`lite3-cpp_test` + `test_telos_differential` PASS + `ninja -n` no-op) and `LITE3CPP_USE_TELOS=OFF` (`lite3-cpp_test` PASS).
- `nm` verifies Wave 3 `lite3_telos_*` writer symbols are linked & called under `ON` and absent under `OFF`.

---

### Task 3 (`lib/lite3-cpp-telos` branch `telos`): Wave 4 Verified B-tree Iterator, `bitcast` `read_f64`, JSON/Buffer Read Unification & Full Differential Oracle

**Files (`lib/lite3-cpp-telos`):**
- Create: `telos/modules/lite3_iter.telos`
- Modify: `telos/modules/lite3_btree_read.telos` (add `lite3_telos_read_f64` using `bitcast`), `telos/telos.workspace.json`
- Modify: `include/lite3_telos_shim.hpp`, `include/lite3_legacy_oracle.hpp`, `src/iterator.cpp`, `src/json.cpp`, `src/buffer.cpp`
- Modify: `test/test_telos_differential.cpp`

**Verification:**
- Strict `telos ws verify` + `telos ws test --require-path-complete` (`100.0%`) across all 8 `.telos` modules.
- Ninja `LITE3CPP_USE_TELOS=ON` (`lite3-cpp_test` + `test_telos_differential` PASS + `ninja -n` no-op) and `LITE3CPP_USE_TELOS=OFF` (`lite3-cpp_test` PASS).

---

### Task 4 (Cross-Repo Bootstrap Guard, Final M5c Review, `lite3-cpp` `telos` → `main` Promotion + `cpp` Archive & Push)

**Steps:**
1. Add `set(LITE3CPP_USE_TELOS OFF CACHE BOOL "" FORCE)` bootstrap guard in `project_telos/CMakeLists.txt` (and `project_dendron` / `project_insight` only if they pull `lite3-cpp` directly without `telos`).
2. Run Final Whole-Branch Cross-Repo Review across `project_telos` and `lib/lite3-cpp-telos`.
3. Create historic branch `cpp` at `18f8cf4` on `lite3-cpp`, remove temporary worktree `/home/darkfell/dev/lib/lite3-cpp-telos`, fast-forward `/home/darkfell/dev/lib/lite3-cpp` `main` to `telos`.
4. Verify fresh builds & tests across `lib/lite3-cpp` (`main` `ON` & `OFF`), `project_telos` (`13/13` CTest + 3 isolation checks), and `project_insight` (`493/493`).
5. Push `project_telos` (`main`) and `lite3-cpp` (`cpp`, `main`, `telos`).
