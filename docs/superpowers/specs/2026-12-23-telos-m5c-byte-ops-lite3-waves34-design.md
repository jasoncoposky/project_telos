# Project Telos — Milestone 5c (`v0.5.2`) Design Specification
**Zero-Copy Byte Primitives (`bitcast`, `subslice`, `slice_copy`) & `lite3-cpp` Waves 3–4 Full Pure-Telos Migration**

- **Date:** 2026-12-23
- **Status:** Approved (autonomous post-M5b Track 1)
- **Target Repositories:**
  - `/home/darkfell/dev/project_telos` (`main`, bump `0.5.1` → `0.5.2`)
  - `/home/darkfell/dev/lib/lite3-cpp-telos` (`telos`, then promoted to `main` with historic `cpp` branch preserved at `18f8cf4`)

---

## 1. Objectives

1. **Extend `TelosIR` v5 with 3 zero-copy, Z3-verified byte-manipulation primitives** in `project_telos` (`v0.5.2`):
   - **`bitcast`** (`Expr::BitCast`): IEEE-754 exact bit-preserving reinterpretation between `f64 <-> u64` and `f32 <-> u32`.
   - **`subslice`** (`Expr::SubSlice`): Zero-copy sub-view of `slice<u8>` or `mut_slice<u8>` with Z3-proved `0 <= start && 0 <= len && start <= slice_len(s) - len`.
   - **`slice_copy`** (`Stmt::SliceCopy`): Bulk byte copy `(slice_copy dst dst_ofs src src_ofs len)` with Z3-proved bounds on both slices, lowering to `llvm.memcpy` (when `src: slice<u8>`) or `llvm.memmove` (when `src: mut_slice<u8>`, safe for intra-buffer node splits!).
2. **Complete Waves 3 & 4 of `lite3-cpp` (`telos` branch)** so 100% of `lite3-cpp`'s core engine executes Z3-verified Telos machine code:
   - **Wave 3 (`lite3_node_write.telos`, `lite3_btree_write.telos`)**: `init_structure`, `set_impl` (root/child B-tree splits, hash-collision sorted insertion, in-place overwrite, aligned bytes, append fallback), `arr_append_impl`, and `erase`.
   - **Wave 4 (`lite3_iter.telos` + decoder unification)**: Flat-stack Z3-verified B-tree in-order cursor powering `Iterator`, `ViewIterator`, and `json.cpp`'s `walk_btree_node`, plus `Buffer::get_*`/`arr_get_*` & `to_yyjson_val` decoder routing and `bitcast`-powered `lite3_telos_read_f64`.
   - **Full-Library Differential Oracle (`test_telos_differential`)**: Head-to-head legacy C++ vs verified Telos across Waves 1–4.
3. **Clean Branch Promotion**: Archive pre-Telos C++ as branch `cpp` (`18f8cf4`), add a bootstrap guard (`LITE3CPP_USE_TELOS=OFF` when built inside `project_telos` to eliminate circularity), promote `telos` → `main` in `/home/darkfell/dev/lib/lite3-cpp`, and verify `lite3-cpp`, `project_telos`, and `project_insight` all build & pass cleanly!

---

## 2. Section 1 — `project_telos` `v0.5.2` Primitives

### 2.1 `Expr::BitCast`
- **Syntax**:
  - S-expr: `(bitcast <target_type> <expr>)`
  - JSON: `{"op": "bitcast", "type": <type>, "operand": <expr>}`
- **Typing Rules (`TypeChecker`)**:
  - Exactly 4 legal pairs: `f64 -> u64`, `u64 -> f64`, `f32 -> u32`, `u32 -> f32`. Any other source/target pair emits `InvalidBitCast`.
- **Effects**: Pure (inherits operand effects).
- **Z3 Formal Semantics (`vc_prover.cpp`, `test_engine.cpp`)**:
  - `f64 -> u64` / `f32 -> u32`: `Z3_mk_fpa_to_ieee_bv(ctx, fp_expr)` (note: handle Z3's unspecified NaN bit-pattern cleanly; round-trip `(bitcast f64 (bitcast u64 x))` and exact non-NaN bit patterns are exact!).
  - `u64 -> f64`: `Z3_mk_fpa_to_fp_bv(ctx, bv64, Z3_mk_fpa_sort_64(ctx))`.
  - `u32 -> f32`: `Z3_mk_fpa_to_fp_bv(ctx, bv32, Z3_mk_fpa_sort_32(ctx))`.
- **LLVM Lowering (`llvm_codegen.cpp`)**: `builder.CreateBitCast(val, target_llvm_ty)` (zero-cost register move `movq`/`movd`).

### 2.2 `Expr::SubSlice`
- **Syntax**:
  - S-expr: `(subslice <slice_expr> <start_i64> <len_i64>)`
  - JSON: `{"op": "subslice", "slice": <expr>, "start": <expr>, "len": <expr>}`
- **Typing Rules (`TypeChecker`)**:
  - `slice` must be `slice<u8>` or `mut_slice<u8>`; result type matches `slice` (`slice<u8>` → `slice<u8>`, `mut_slice<u8>` → `mut_slice<u8>`).
  - `start` and `len` must have type `i64`.
- **Borrow Checker (`borrow_check.cpp`)**:
  - Treats `subslice` as borrowing/projecting from its base slice (tracks alias origin identically to slice reads/passes).
- **Z3 Proof Obligation (`vc_prover.cpp`)**:
  - Must prove `start >= 0 && len >= 0 && start <= slice_len(s) - len` (overflow-free subtraction!); otherwise emits `SubSliceOutOfBounds` with concrete counterexample witness!
  - Post-condition on result: `slice_len(subslice(s, start, len)) == len`.
- **LLVM Lowering (`llvm_codegen.cpp`)**:
  - When `len == 0` or `ptr == nullptr`: preserves null-safe pointer (`ptr == nullptr ? nullptr : GEP inbounds i8, ptr, start`) so `GEP nullptr, 0` never triggers UB, and constructs `{new_ptr, len}` (zero copy!).

### 2.3 `Stmt::SliceCopy`
- **Syntax**:
  - S-expr: `(slice_copy <dst> <dst_ofs> <src> <src_ofs> <len>)`
  - JSON: `{"stmt": "slice_copy", "dst": <expr>, "dst_ofs": <expr>, "src": <expr>, "src_ofs": <expr>, "len": <expr>}`
- **Typing Rules (`TypeChecker`)**:
  - `dst` must be `mut_slice<u8>`.
  - `src` must be `slice<u8>` OR `mut_slice<u8>`.
  - `dst_ofs`, `src_ofs`, `len` must be `i64`.
- **Effects**: Requires `write_mem` AND `read_mem` (fails closed with `EffectViolation` if either is missing!).
- **Z3 Proof Obligation (`vc_prover.cpp`)**:
  - Must prove ALL FIVE bounds (overflow-free):
    1. `len >= 0`
    2. `dst_ofs >= 0`
    3. `dst_ofs <= slice_len(dst) - len`
    4. `src_ofs >= 0`
    5. `src_ofs <= slice_len(src) - len`
  - On failure, emits `SliceCopyOutOfBounds` with concrete counterexample witness!
  - Preserves `slice_len(dst)` across the statement (does not invalidate slice length invariants).
- **LLVM Lowering (`llvm_codegen.cpp`)**:
  - Guard `len > 0` before calling intrinsic (so `nullptr` + `len == 0` is 100% UB-free!).
  - If `src` is `slice<u8>` (distinct from `mut_slice<u8>` via Telos's borrow-checked `noalias` invariant): `builder.CreateMemCpy(dst_ptr + dst_ofs, Align(1), src_ptr + src_ofs, Align(1), len)`.
  - If `src` is `mut_slice<u8>` (may alias `dst`, e.g. intra-buffer B-tree node split!): `builder.CreateMemMove(dst_ptr + dst_ofs, Align(1), src_ptr + src_ofs, Align(1), len)`.

---

## 3. Section 2 — `lite3-cpp` Waves 3 & 4 (`telos` Branch)

### 3.1 Wave 3 Modules
1. **`telos/modules/lite3_node_write.telos`**:
   - Z3-bounds-proved LE writers (`write_u32_le`, `write_u64_le`, `write_i64_le`), `zero_range(buf, ofs, len)`, `init_node_at(buf, ofs, node_type)`, `node_set_gen_type`, `node_inc_gen`, `node_set_size_kc`, `node_set_key_count`, `node_set_size`, `node_set_hash_at`, `node_set_kv_ofs_at`, `node_set_child_ofs_at`.
2. **`telos/modules/lite3_btree_write.telos`**:
   - Struct `Lite3TelosWriteRes { new_used_size: i64, val_ofs: i64, needed_bytes: i64 }`.
   - `lite3_telos_init_structure(buf: mut_slice<u8>, node_type: u8) -> result<i64, i32>`
   - `lite3_telos_set_entry(buf: mut_slice<u8>, used_size: i64, root_ofs: i64, key: slice<u8>, key_hash: u32, val_type: u8, val_payload: slice<u8>, val_len: i64, align_bytes: i64, has_payload: bool) -> result<Lite3TelosWriteRes, i32>`
     - Returns `Err(-10)` (`NEED_CAPACITY`) if `buf.len - used_size` is insufficient for a split or entry write, allowing C++ `Buffer` to grow & rebase `m_data` (handling self-aliasing `key`/`val_ptr` safely!) and retry — ZERO heap allocator inside Telos!
     - Uses `slice_copy` for root split (`mut_slice -> mut_slice` `memmove`), key writes, and payload writes (`slice -> mut_slice` `memcpy`).
   - `lite3_telos_arr_append_entry(buf: mut_slice<u8>, used_size: i64, root_ofs: i64, val_type: u8, val_payload: slice<u8>, val_len: i64, has_payload: bool) -> result<Lite3TelosWriteRes, i32>`
   - `lite3_telos_erase_key(buf: mut_slice<u8>, used_size: i64, root_ofs: i64, key: slice<u8>, key_hash: u32) -> result<bool, i32>`
   - Note on `set_impl` capacity retry: if a split succeeds and *then* leaf insertion needs more capacity, `lite3_telos_set_entry` either returns the updated `new_used_size` OR checks worst-case needed capacity (`split_budget + leaf_budget`) up front before mutating `buf` so `Err(-10)` is **100% atomic** (zero partial mutation on retry!). Checking worst-case capacity up front (`max_splits * 96 + node_alignment + pad + klen + vlen`) guarantees 100% atomicity AND at most ONE retry!

### 3.2 Wave 4 Modules
1. **`telos/modules/lite3_iter.telos`**:
   - Struct `Lite3TelosIterStep { status: i32, new_depth: i32, key_ofs: i64, key_len: i64, val_ofs: i64, val_type: u8 }`.
   - Flat caller-owned stack buffer (`mut_slice<u8>` of >= 160 bytes = 10 frames × `{offset: i64, key_index: i64}`):
     - `lite3_telos_iter_init(buf: slice<u8>, node_ofs: i64, stack: mut_slice<u8>) -> result<Lite3TelosIterStep, i32>`
     - `lite3_telos_iter_next(buf: slice<u8>, is_array: bool, cur_depth: i32, stack: mut_slice<u8>) -> result<Lite3TelosIterStep, i32>`
   - Z3-proved depth termination (`depth < 10`), bounds-checked node/key-tag/value access, automatic tombstone (`Type::Invalid`) skipping.
2. **Decoder & Read Unification**:
   - Add `lite3_telos_read_f64(buf: slice<u8>, val_ofs: i64) -> result<f64, i32>` in `lite3_btree_read.telos` using `(bitcast f64 ...)`!
   - Route `Iterator`, `ViewIterator`, `json.cpp`'s `walk_btree_node`/`to_yyjson_val` value decoders, and `Buffer::get_*`/`arr_get_*` decoders through `lite3_telos_*` when `LITE3CPP_USE_TELOS=1`.
3. **Expanded `test_telos_differential`**:
   - Side-by-side legacy C++ vs verified Telos across Wave 1, Wave 2, Wave 3 (writers, splits, updates, aligned bytes, array append, erase, compact), and Wave 4 (`Iterator`/`ViewIterator` & JSON round-trip)!

---

## 4. Section 3 — Bootstrap Guard & Branch Promotion (`telos` → `main`)

1. **`project_telos/CMakeLists.txt`** (and `lite3-cpp/CMakeLists.txt`):
   - In `project_telos/CMakeLists.txt`, before `add_subdirectory(.../lite3-cpp ...)`, set `set(LITE3CPP_USE_TELOS OFF CACHE BOOL "" FORCE)` so building `project_telos` from scratch never depends on an already-built `telos` binary!
   - In `lite3-cpp/CMakeLists.txt`, default `LITE3CPP_USE_TELOS` to `ON` for standalone/downstream builds (and cleanly auto-detect `TELOS_ROOT` / `TELOS_BIN`).
2. **Branch Promotion**:
   - Create historic branch `cpp` at `18f8cf4` (`git branch cpp 18f8cf4 && git push -u origin cpp`).
   - Fast-forward `/home/darkfell/dev/lib/lite3-cpp` `main` to `telos`, remove the temporary `/home/darkfell/dev/lib/lite3-cpp-telos` worktree, verify `lite3-cpp` (`ON` & `OFF`), `project_telos` (`13/13` CTest + 3 isolation checks), and `project_insight` (`493/493`) all build & pass cleanly, and push!
