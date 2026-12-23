# Project Telos — Milestone 5b (`v0.5.1`) Design Specification
## `project_insight` C++ CFG/DFG → Telos Migration Bridge, `telos ws run` / `--depfile` / `TelosMacros.cmake`, `telos-cpp-migration` Antigravity Skill, and `lite3-cpp` (`Morphe`) `telos` Branch Strangler-Fig Migration (Waves 1 & 2)

**Date**: 2026-12-22  
**Status**: Proposed (Ready for Review)  
**Repositories Touched**:
- `project_insight` (`insight_core` ONLY — strictly outside `INSIGHT_ANALYSIS_ONLY=ON`, keeping `project_telos` 100% Clang-free!)
- `project_telos` (`telos ws run`, `telos ws build --depfile`, `cmake/TelosMacros.cmake`, 5th plugin skill `telos-cpp-migration`, docs)
- `lib/lite3-cpp-telos` (isolated Git worktree on new branch `telos` of `git@github.com:jasoncoposky/lite3-cpp`; `/home/darkfell/dev/lib/lite3-cpp` stays untouched on `main`!)
- **Untouched**: `project_dendron`, `l3kvg`, `L3KV`, `/home/darkfell/dev/lib/lite3-cpp` (`main`).

---

## 1. Goal & Scope

Milestone 5a (`v0.5.0`) delivered multi-module `TelosIR` v0.5, modular cross-module Z3 proofs, whole-workspace `InsightGraph` verification, `telos_refactor`, persistent `l3kvg` `telos_workspace`, incremental multi-module LLVM 18 `.o`/ELF/`.a`/`.h` linking, `telos ws` CLI, 15 warm MCP tools, and the portable Antigravity plugin (`plugin/telos/`).

**Milestone 5b (`v0.5.1`)** delivers the **end-to-end legacy C++ → verified Telos strangler-fig migration pipeline**, leveraging `project_insight`'s existing Clang C++ → CFG/DFG indexing (`ClangIngestDriver`, `InsightGraph`, `OwnershipInferrer`, `ContractMiner`, `SDGSlicer`, `ModRefClusterer`, `ConcurrencyAnalyzer`) and proving it on the first real systems library—**`lite3-cpp` (future `Morphe`)** on a dedicated `telos` branch:

1. **`project_insight` Migration Bridge (`insight_core` Only — 4 New MCP Tools: 21 → 25 Total)**:
   - `AbiLayoutExtractor` (`insight_extract_abi_layout`): Exact Clang `ASTContext::getASTRecordLayout` byte sizes, alignments, packing, and field offsets (handling anonymous unions like `PackedNodeLayout`).
   - `MigrationPlanner` (`insight_plan_migration_order`): Bottom-up Tarjan SCC wave planner over `InsightGraph`'s call graph classifying symbols into `auto_liftable`, `agent_guided`, and `ffi_boundary`.
   - `TelosIrLifter` (`insight_lift_to_telos_ir`): Hybrid Semantic Lifter combining Clang AST + `InsightGraph` ownership/contract mining to emit canonical `TelosIR` v0.5 skeletons stamped with `LegacyOrigin { file, symbol, line, legacy_sha256 }`—mechanically lifting clean pure/bitwise/bounded-loop C++ subsets while emitting structured `lift_notes[]` for complex C++ idioms.
   - `StranglerShimEmitter` (`insight_emit_strangler_shim`): Generates thin C++20 forwarding shims bridging C++ types (`std::string_view`, `std::span`, `std::optional`, raw byte pointers) onto Telos's generated C11/C++20 `.h` + `.a`.
   - **Zero coupling**: `project_insight` emits canonical `TelosIR` v0.5 JSON/S-expr strings directly (no dependency on `project_telos`); all 4 units live strictly inside `insight_core` after `if(INSIGHT_ANALYSIS_ONLY) return()`.
2. **`project_telos` Pure-Telos Runner, Depfile & Transitional CMake Glue**:
   - **`telos ws run`** (9th `telos ws` action, plus `run_entry` option on `telos_ws_build` or `telos_ws_run` MCP tool): Executes a workspace entry function directly via multi-module ORC LLJIT (`TelosLlvmBackend::run_workspace_jit`) for 2-step `git clone && telos ws run` UX on pure-Telos repos.
   - **`telos ws build --depfile <out.d>`**: Emits a standard GCC/Ninja `.d` Makefile depfile listing `telos.workspace.json` and every `.telos`/`.telos.json` module file for zero-op incremental Ninja/CMake builds.
   - **`cmake/TelosMacros.cmake`**: Reusable `telos_add_library()` and `telos_add_executable()` CMake macros using `--depfile` for clean Ninja/Make integration during strangler-fig transitions.
   - **5th Antigravity Plugin Skill (`plugin/telos/skills/telos-cpp-migration/SKILL.md`)**: Encodes the repeatable `project_insight` → `project_telos` → differential C++ oracle migration workflow.
3. **`lite3-cpp` (`Morphe`) `telos` Branch — Waves 1 & 2 Strangler-Fig Migration (`lib/lite3-cpp-telos`)**:
   - Real `telos` branch of `git@github.com:jasoncoposky/lite3-cpp` checked out in clean sibling git worktree `/home/darkfell/dev/lib/lite3-cpp-telos` (keeping `/home/darkfell/dev/lib/lite3-cpp` untouched on `main`).
   - Multi-module Telos workspace (`telos/telos.workspace.json`) containing **5 Z3-verified `TelosIR` v0.5 modules** stamped with `LegacyOrigin` provenance:
     - **Wave 1 (Pure Leaf Utilities & Packed Wire Tag Codec)**: `lite3_hash.telos`, `lite3_hex.telos`, `lite3_key_tag.telos`.
     - **Wave 2 (Zero-Copy 96-Byte Packed Node & B-Tree Read/Lookup Core)**: `lite3_node_layout.telos`, `lite3_btree_read.telos`.
   - `LITE3CPP_USE_TELOS=ON` CMake/Ninja integration (via `TelosMacros.cmake` + `--depfile`) linking `liblite3_telos.a` + `lite3_telos.h` through thin C++ forwarding shims.
   - **Dual Verification Oracle**: 100% of existing `lite3-cpp_test` (2,447 LOC across 4 test suites) passing with BOTH `LITE3CPP_USE_TELOS=ON` and `LITE3CPP_USE_TELOS=OFF`, PLUS a new dedicated differential equivalence suite `test_telos_differential` verifying bit-for-bit parity between legacy C++ and Telos across edge cases, signed-char keys, hash collisions, multi-level B-tree splits, and truncated/malformed buffers.

### Explicit Non-Goals for Milestone 5b (Tracked on Post-M5b Roadmap)
- **`Morphe` (`lite3-cpp`) Waves 3–4 + Pure-Telos Systems Primitives**: Mutable `Buffer` B-tree splits, `yyjson` bridge, and pure-Telos `bitcast` (`f64↔u64`/`f32↔u32`), zero-copy `subslice(s, ofs, len)`, and Z3-proved `slice_copy` (`@llvm.memcpy`/`@llvm.memmove`) — followed by promoting `telos` → `main`, archiving the legacy C++ branch as historic record, and executing the ecosystem rename (`Morphe` · `MorpheKV` · `MorpheKVG`).
- **Milestone 6a — 2-Step Pure-Telos Onboarding & Packaging**: Cross-repo `dependencies` + `telos.lock` in `telos.workspace.json`, `./bootstrap.sh` (`CMakePresets.json` + Ninja + sibling-first `FetchContent`), and GitHub Actions prebuilt release binaries.
- **`project_prisma` (`<prisma-canvas>`)**: Standalone ESM multi-lens Web Component (`lithos-pep`, `dendron-active`, `telos-workspace`, `morphe-kvg`) + `telos ws export-graph --format prisma-json`.
- **Milestone 6 — Generics / Monomorphization & Head-to-Head C++ Shootout**: Using `lite3-cpp`'s real-world `benchmark.cpp` / `compare_benchmark.cpp` (`LITE3CPP_USE_TELOS=ON` vs `OFF`).
- **Strict Boundaries Preserved**: No Clang inside `project_telos`, no LLVM in `telos_{ir,verify,refactor,workspace}`, no `l3kvg` outside `telos_workspace`/`telos`, and no edits to `project_dendron`, `l3kvg`, or `/home/darkfell/dev/lib/lite3-cpp` (`main`).

---

## 2. Architecture Overview

```mermaid
flowchart TB
    subgraph INSIGHT["project_insight (insight_core ONLY — Clang 18 lives HERE)"]
        ING["ClangIngestDriver + InsightGraph<br/>(CFG · DFG · Ownership · Contracts · SDG · ModRef)"]
        ABI["AbiLayoutExtractor<br/>(ASTContext::getASTRecordLayout)"]
        PLAN["MigrationPlanner<br/>(Tarjan SCC Bottom-Up Waves)"]
        LIFT["TelosIrLifter<br/>(Hybrid Semantic Lifter + LegacyOrigin)"]
        SHIM["StranglerShimEmitter<br/>(C++20 -> Telos C ABI Shims)"]
        IMCP["insight MCP Server (25 Tools)"]
        ING --> PLAN
        ING --> LIFT
        ABI --> LIFT
        ABI --> SHIM
        PLAN --> IMCP
        LIFT --> IMCP
        SHIM --> IMCP
    end

    subgraph AGENT["AI Agent (Antigravity Plugin: plugin/telos/)"]
        SKILL["telos-cpp-migration · telos-spec-first<br/>telos-repair-loop · telos-completeness-gate"]
    end

    subgraph TELOS["project_telos v0.5.1 (ZERO Clang · ZERO Custom Runtime)"]
        WS["telos ws verify / patch / test / run / build --depfile"]
        TMCP["telos MCP Server (16 Tools)"]
        MAC["cmake/TelosMacros.cmake"]
    end

    subgraph LITE3["lib/lite3-cpp-telos (Branch: telos · Worktree)"]
        TMOD["telos/ (5 Verified TelosIR v0.5 Modules)<br/>Wave 1: hash · hex · key_tag<br/>Wave 2: node_layout · btree_read"]
        LIB["liblite3_telos.a + lite3_telos.h + .d depfile"]
        CPP["lite3-cpp C++ Shims (LITE3CPP_USE_TELOS=ON)"]
        ORACLE["lite3-cpp_test (2,447 LOC) + test_telos_differential"]
        TMOD --> LIB --> CPP --> ORACLE
    end

    IMCP <--> AGENT
    AGENT <--> TMCP
    WS --> LIB
    MAC --> LITE3
```

---

## 3. Section 1 — `project_insight` C++ → Telos Migration Bridge

### 3.1 Strict `INSIGHT_ANALYSIS_ONLY` Boundary
All new headers and sources live under `project_insight/include/insight/migration/` and `project_insight/src/migration/`, compiled strictly into `insight_core` (after `if(INSIGHT_ANALYSIS_ONLY) return()` in `project_insight/CMakeLists.txt`). `insight_graph` and `insight_analysis` remain 100% untouched, zero-Clang, zero-LLVM, and zero-`l3kvg`.

### 3.2 Component Specifications

#### A. `AbiLayoutExtractor` (`include/insight/migration/abi_layout_extractor.hpp`, `src/migration/abi_layout_extractor.cpp`)
```cpp
struct FieldLayoutInfo {
    std::string name;
    std::string canonical_type;
    uint64_t byte_offset = 0;
    uint64_t field_size_bytes = 0;
    uint64_t field_align_bytes = 0;
    uint64_t array_count = 0;       // 0 for non-array, >0 for constant arrays (e.g., uint32_t[7])
    bool is_union_member = false;
};

struct RecordAbiLayout {
    std::string qualified_name;
    uint64_t size_bytes = 0;
    uint64_t align_bytes = 0;
    bool is_packed = false;
    bool is_trivially_copyable = false;
    bool is_standard_layout = false;
    std::vector<FieldLayoutInfo> fields;
};
```
- Uses Clang's `ASTContext::getASTRecordLayout(RD)` and `ASTContext::getTypeInfoInChars` on a translation unit (via `compile_commands.json` or standalone `file_path` + args).
- Flattens anonymous `union` / `struct` members cleanly with their exact parent-relative byte offsets (marking `is_union_member = true`), accurately extracting `lite3cpp::PackedNodeLayout`:
  - `size_bytes == 96`, `align_bytes == 1`, `is_packed == true`
  - `gen_type` @ `+0` (4B), `hashes[7]` @ `+4` (28B), `size_kc` @ `+32` (4B), `kv_ofs[7]`/`kv_offsets[7]` @ `+36` (28B), `child_ofs[8]`/`child_offsets[8]` @ `+64` (32B).

#### B. `MigrationPlanner` (`include/insight/migration/migration_planner.hpp`, `src/migration/migration_planner.cpp`)
- Operates on `const InsightGraph&` (ingested by `ClangIngestDriver`).
- Filters functions by optional `namespace_filter` (e.g., `"lite3cpp"`), builds the internal call graph across `SymbolKind::Function` nodes (`EdgeKind::CALLS`), runs Tarjan's SCC algorithm, and computes topological **bottom-up wave depth** (`wave = 1 + max(wave(callee))`, with `wave = 1` for leaf functions with 0 internal callees).
- Classifies each function's `liftability`:
  - `"auto_liftable"`: scalar/fixed-width integer/float/bool/byte-pointer+len/span/string_view parameters & returns, no exceptions, no STL containers (`std::vector`/`std::string`/`std::map`), no virtual dispatch.
  - `"agent_guided"`: uses C++ STL containers, exceptions, complex pointer arithmetic, templates, or mutable class state.
  - `"ffi_boundary"`: calls external third-party C libraries (`yyjson_*`, `malloc`/`free`, etc.).
- Attaches `ModRefClusterer` group IDs and `SDGSlicer` caller counts so agents migrate lowest-blast-radius leaves first.

#### C. `TelosIrLifter` (`include/insight/migration/telos_ir_lifter.hpp`, `src/migration/telos_ir_lifter.cpp`)
- Hybrid Semantic Lifter accepting `(compile_commands_path | file_path, symbol_names[], module_name, format)`:
  1. **Type Mapping**:
     - `void`→`void`, `bool`→`bool`, `int32_t`/`int`→`i32`, `int64_t`→`i64`, `uint8_t`/`std::byte`→`u8`, `uint32_t`→`u32`, `uint64_t`/`size_t`→`u64`, `float`→`f32`, `double`→`f64`.
     - `(const uint8_t* ptr, size_t len)` / `std::string_view` / `std::span<const std::byte>` → `slice<u8>`.
     - `(uint8_t* ptr, size_t len)` / `std::span<std::byte>` → `mut_slice<u8>`.
     - `const char*` (C-string) → `str_z`.
     - `std::optional<T>` or `bool` + out-params → `result<T, i32>` (with struct wrapper when multiple out-params exist, e.g., `decode_key_tag` → `result<KeyTagDecoded, i32>`).
  2. **Provenance & Effect/Contract Extraction**:
     - Computes SHA-256 of the normalized C++ function source span (`legacy_sha256`) and stamps every emitted `FuncDecl` with exact `LegacyOrigin { file, symbol, line, legacy_sha256 }`.
     - Infers `effects` (`Pure`, `ReadMem`, `WriteMem`, `Alloc`, `Lock`, `Io`, `Ffi`) from `InsightGraph` + Clang `const`/`noexcept`/side-effect analysis.
     - Seeds candidate `requires` from early guard clauses (`if (vo >= bound) return false;` → bounds hint) and `ContractMiner` invariants.
  3. **Mechanical Pure-Subset Body Lifting**:
     - Directly lifts Clang AST statements/expressions within the clean pure/scalar/bitwise/slice/bounded-loop subset (`VarDecl`, `BinaryOperator`, `UnaryOperator`, `ImplicitCastExpr`/`CStyleCastExpr`/`CXXStaticCastExpr` including signed-`char` sign-extension!, `IfStmt`, `WhileStmt`/`ForStmt`, `ReturnStmt`, `ArraySubscriptExpr` on byte spans), using Clang's `Expr::EvaluateAsInt` / constant evaluator to fold `constexpr` constants (`config::node_key_count`, `NODE_GEN_MASK`, `sizeof(...)`) directly into canonical literals and consulting `LLVMLifter` / `InsightGraph` alias/MemorySSA edges when available for effect & mutability inference.
     - For unsupported C++ constructs (`CXXThrowExpr`, `std::vector`, `reinterpret_cast`, placement new, etc.), emits a clean placeholder stub body plus explicit structured `lift_notes[]` entries explaining the exact C++ idiom for the `telos-cpp-migration` agent skill to synthesize and prove!

#### D. `StranglerShimEmitter` (`include/insight/migration/strangler_shim_emitter.hpp`, `src/migration/strangler_shim_emitter.cpp`)
- Emits deterministic C++20 forwarding header/source snippets guarded by `#ifdef <GUARD_MACRO>` (default `LITE3CPP_USE_TELOS`), translating:
  - `std::string_view` / `std::span<const std::byte>` / `(const uint8_t*, size_t)` ↔ `telos_slice_u8{data, len}`
  - `std::span<uint8_t>` / `(uint8_t*, size_t)` ↔ `telos_mut_slice_u8{data, len}`
  - `telos_result_<T>_i32` ↔ `std::optional<T>` / `bool` + out-params / throwing wrapper
  - `uint64_t` `f64_bits` ↔ `std::bit_cast<double>(bits)`

#### E. MCP Registration (4 New Tools → 25 Total in `project_insight/src/mcp/server.cpp`)
- `insight_extract_abi_layout`
- `insight_plan_migration_order`
- `insight_lift_to_telos_ir`
- `insight_emit_strangler_shim`

---

## 4. Section 2 — `project_telos` Pure-Telos Runner, `--depfile`, `TelosMacros.cmake` & `telos-cpp-migration` Skill

### 4.1 `telos ws run`, `telos ws build --depfile` & M5a Minor Polish
- **M5a Minor Polish (`src/verify/graph_lower.cpp`)**: Mirror `Expr::AtomicCas` `desired` -> `global_data_shadow_[target]` DFG edge (matching `AtomicStore` and `AtomicFetchAdd`) so IFDS taint propagation is 100% uniform across all three atomic write forms.
- **`telos ws run [--dir <path>] [--module <name>] [--fn <name>] [-O0|-O2|-O3] [--cpu <name>] [strictness flags]`**:
  - Verifies the workspace (using warm `l3kvg` proof cache), locates the entry module (explicit `--module` or auto-detected unique module defining `export_c` `fn` matching `--fn`, default `"main"`), runs `TelosLlvmBackend::run_workspace_jit(*vo.verified, entry_mod, entry_fn, cg_opts)`, and returns structured JSON + exit code `0`/`1`/`2`.
  - Also registers dedicated MCP tool #16 **`telos_ws_run`** (`workspace_dir`, optional `entry_module`, `entry_fn`, `opt_level`, `cpu`, strictness flags) with POSIX stdout capture so pure-Telos agents can run multi-module programs directly in-process!
- **`telos ws build --depfile <path.d>`**:
  - After emitting `--emit-exe`, `--emit-lib`, and/or `--emit-header`, atomically writes a standard GCC/Ninja `.d` Makefile depfile listing every emitted primary artifact as target and `telos.workspace.json` + all workspace module `.telos`/`.telos.json` paths (properly space-escaped for Ninja/Make) as prerequisites!

### 4.2 `cmake/TelosMacros.cmake`
Provides two clean, zero-boilerplate CMake functions (supporting Ninja `DEPFILE` natively on CMake >= 3.20!):
```cmake
telos_add_library(<target_name>
    WORKSPACE <dir_containing_telos_workspace_json>
    [OPT O0|O2|O3]
    [CPU <cpu_name>]
    [TELOS_BIN <path_to_telos>]
)
```
- Runs `telos ws build --dir <ws> -<OPT> --emit-lib <out.a> --emit-header <out.h> --depfile <out.d>` via `add_custom_command(... DEPFILE <out.d>)`.
- Creates an `IMPORTED STATIC` library target + `INTERFACE` include directory for `<out.h>` + `Threads::Threads` linkage so downstream CMake targets simply write `target_link_libraries(my_lib PRIVATE <target_name>)`!

### 4.3 5th Antigravity Plugin Skill (`plugin/telos/skills/telos-cpp-migration/SKILL.md`)
- Documented 5-phase strangler-fig runbook:
  1. Worktree isolation (`git worktree add ../<repo>-telos -b telos`).
  2. `project_insight` indexing (`insight_ingest_codebase` → `insight_extract_abi_layout` → `insight_plan_migration_order`).
  3. Hybrid lifting (`insight_lift_to_telos_ir` → `telos_ws_patch` preserving `LegacyOrigin` provenance).
  4. Proof & tightness gate (`telos_ws_verify` with zero relaxed flags → `telos_ws_build` with `run_tests: true, require_path_complete: true` → `telos_mutate_audit` with `fail_on_ambiguity: true`).
  5. Shim & live differential C++ oracle (`insight_emit_strangler_shim` → `TelosMacros.cmake` → run 100% legacy C++ tests + differential equivalence suite).
- Validated by `test_telos_e2e` plugin integrity test (updated from 4 skills → 5 skills).

---

## 5. Section 3 — `lite3-cpp` (`Morphe`) `telos` Branch Strangler-Fig Migration (Waves 1 & 2)

### 5.1 Repository & Worktree Layout
- Worktree path: `/home/darkfell/dev/lib/lite3-cpp-telos` (branch `telos` branched from `main` of `/home/darkfell/dev/lib/lite3-cpp`).
- Committed Telos workspace: `telos/telos.workspace.json` + 5 `.telos` modules (`.telos_ws/` added to `.gitignore`).

### 5.2 The 5 Verified `TelosIR` v0.5 Modules (All Stamped with `LegacyOrigin`)

| Wave | Module | Public / `export_c` Functions | Mathematical Guarantees Proved by Telos |
|---|---|---|---|
| **1** | `lite3_hash.telos` | `lite3_telos_djb2_hash(key: slice<u8>) -> u32` | Wrapping `u32` DJB2 matching C++ signed-`char` sign-extension (`if b >= 128 { b - 256 }` in `i32` cast to `u32`), Z3-proved bounds (`0 <= i < key.len`) & termination (`decreases key.len - i`), zero inner-loop bounds checks! |
| **1** | `lite3_hex.telos` | `lite3_telos_hex_encode(src: slice<u8>, dst: mut_slice<u8>) -> result<i64, i32>`<br/>`lite3_telos_hex_decode(src: slice<u8>, dst: mut_slice<u8>) -> result<i64, i32>` | Z3-proved output capacity (`dst.len >= 2 * src.len` / `src.len % 2 == 0 && dst.len >= src.len / 2`), nibble range & invalid-hex error codes, `noalias` + `inbounds` GEP. |
| **1** | `lite3_key_tag.telos` | `lite3_telos_key_tag_byte_count(klen: u64) -> u64`<br/>`lite3_telos_encode_key_tag(dst: mut_slice<u8>, key_len: u64) -> result<u64, i32>`<br/>`lite3_telos_decode_key_tag(buf: slice<u8>, vo: i64) -> result<KeyTagDecoded, i32>` | Z3-proved shift safety (`ShiftOutOfRange`-free), varint length `1..4`, exact `vo + tb + klen <= buf.len` & `klen > 0` bounds proof! |
| **2** | `lite3_node_layout.telos` | `read_u32_le`, `read_u64_le`, `read_i64_le`, `node_gen`, `node_type`, `node_size`, `node_key_count`, `node_hash_at`, `node_kv_ofs_at`, `node_child_ofs_at` | Exact offsets `+0/+4/+32/+36/+64` (96-byte `PackedNodeLayout`, verified against `insight_extract_abi_layout`), zero UB unaligned reads (LLVM `-O2` load-combines 4-byte LE reads into single `mov`), Z3-proved index bounds `0 <= idx < 7` / `0 <= idx < 8` & `ofs + 96 <= buf.len`! |
| **2** | `lite3_btree_read.telos` (imports `lite3_hash`, `lite3_key_tag`, `lite3_node_layout`) | `lite3_telos_find_key_value_ofs(buf: slice<u8>, root_ofs: i64, key: slice<u8>, key_hash: u32) -> result<i64, i32>`<br/>`lite3_telos_find_arr_value_ofs(buf: slice<u8>, root_ofs: i64, index: u32) -> result<i64, i32>`<br/>`lite3_telos_read_type`, `lite3_telos_read_bool`, `lite3_telos_read_i64`, `lite3_telos_read_f64_bits`, `lite3_telos_read_str_span`, `lite3_telos_read_bytes_span`, `lite3_telos_arr_size` | Complete zero-copy B-tree lookup & value decoder over `slice<u8>`, Z3-proved loop termination (`decreases (sub 10 depth)` matching `tree_height_max = 9`), hash-collision exact key verification, and Z3-proved malformed/truncated buffer rejection (zero OOB reads on adversarial buffers!). |

### 5.3 Strangler-Fig Integration & Differential Oracle (`lib/lite3-cpp-telos`)
- `CMakeLists.txt` adds `option(LITE3CPP_USE_TELOS "Link verified Telos Wave 1-2 static library" ON)` and includes `TelosMacros.cmake` (`telos_add_library(lite3_telos WORKSPACE ${CMAKE_CURRENT_SOURCE_DIR}/telos OPT O2)`).
- Forwarding shims (`include/lite3_telos_shim.hpp` + guarded calls inside `include/utils/hash.hpp`, `src/utils/hex.cpp`, `include/packed_node_layout.hpp`, and `src/buffer.cpp`'s `BufferView` read/lookup paths) route migrated paths into `lite3_telos_*` when `LITE3CPP_USE_TELOS` is defined (using C++20 `std::is_constant_evaluated()` inside `constexpr djb2_hash` / `key_tag_byte_count` so `consteval operator""_hk` keeps compiling at compile time while runtime calls dispatch directly into `lite3_telos_*`!), while preserving 100% fallback when `LITE3CPP_USE_TELOS=OFF`.
- New GTest executable `test_telos_differential` links `lite3-cpp` (with `LITE3CPP_USE_TELOS=ON`) alongside the legacy C++ reference implementation (exposed via `lite3cpp::legacy` helpers / non-Telos reference translation unit) and tests legacy C++ vs. `lite3_telos_*` head-to-head across:
  - `djb2_hash`: empty, ASCII, UTF-8, high-bit `0x80..0xFF` bytes (signed-char sign-extension parity!), long keys.
  - `hex_encode`/`hex_decode`: empty, all 256 byte values, uppercase/lowercase hex, odd-length & invalid-char rejection.
  - `key_tag`: 1/2/3/4-byte varint boundary lengths (`62, 63, 16382, 16383, 4194302, 4194303`), truncated & zero-length malformed inputs.
  - `BufferView` B-tree lookup & decode: flat & multi-level split objects (200+ keys), nested objects & arrays (100+ elements), all value types (`Null`, `Bool`, `Int64`, `Float64` including `-0.0`/`NaN`/`Inf`, `String`, `Bytes`, `Object`, `Array`), hash-collision lookups, missing keys, and adversarial truncated/corrupted byte buffers!

---

## 6. Verification & Acceptance Criteria

1. **`project_insight`**:
   - New Catch2 test suite `tests/migration/test_telos_migration_bridge.cpp` passes (verifying all 4 tools & 25 MCP tools, including live ABI extraction & Wave 1–2 lifting against real `lite3-cpp` files).
   - Full `insight_tests` suite passes (`478+` test cases, 0 regressions).
   - `INSIGHT_ANALYSIS_ONLY=ON` build inside `project_telos` remains 100% zero-Clang, zero-LLVM, zero-`l3kvg`.
2. **`project_telos`**:
   - All 13/13 CTest suites PASS with 0 warnings under `-Wall -Wextra`, covering new tests for `telos ws run`, `telos_ws_run` MCP tool (16 tools total), `telos ws build --depfile`, `cmake/TelosMacros.cmake`, and 5-skill `plugin/telos/` integrity.
   - `ZERO_CLANG_IN_TELOS: PASS`, `ZERO_LLVM_IN_NON_LLVM_LIBS: PASS`, `ZERO_L3KVG_OUTSIDE_WORKSPACE: PASS`.
3. **`lib/lite3-cpp-telos` (branch `telos`)**:
   - `telos ws verify --dir telos` passes with 0 diagnostics (strict defaults, no relaxed flags).
   - `telos ws test --dir telos --require-path-complete` passes 100%.
   - `cmake -G Ninja -DLITE3CPP_BUILD_TESTS=ON -DLITE3CPP_USE_TELOS=ON` builds cleanly (and a second Ninja run is a 0-work no-op thanks to `--depfile`!).
   - Both `lite3-cpp_test` (100% of legacy tests) and `test_telos_differential` PASS under `LITE3CPP_USE_TELOS=ON`, and `lite3-cpp_test` also PASSES under `LITE3CPP_USE_TELOS=OFF`.
   - `/home/darkfell/dev/lib/lite3-cpp` (`main`), `project_dendron`, and `l3kvg` remain completely untouched.
