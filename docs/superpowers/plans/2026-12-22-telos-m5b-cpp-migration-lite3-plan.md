# Project Telos Milestone 5b (`v0.5.1`) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use `superpowers:subagent-driven-development` to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Deliver the end-to-end legacy C++ CFG/DFG → verified Telos strangler-fig migration pipeline across `project_insight` (4 new Clang-powered migration tools, 25 MCP tools total), `project_telos` (`v0.5.1`: `telos ws run` / `telos_ws_run`, `--depfile`, `cmake/TelosMacros.cmake`, `telos-cpp-migration` plugin skill), and `lib/lite3-cpp-telos` (real `telos` branch of `lite3-cpp` with Z3-verified Wave 1 & Wave 2 modules passing 100% of `lite3-cpp_test` + a dedicated differential equivalence oracle).

**Architecture:** Clang stays 100% isolated inside `project_insight`'s `insight_core` (after `if(INSIGHT_ANALYSIS_ONLY) return()`), emitting canonical `TelosIR` v0.5 JSON/S-expr + ABI layouts + C++20 shims without depending on `project_telos`. `project_telos` stays 100% Clang-free, compiles multi-module `.telos` workspaces to relocatable `.a` + C11/C++20 `.h` + Ninja/Make `.d` depfiles via `TelosMacros.cmake`, and `/home/darkfell/dev/lib/lite3-cpp-telos` (git worktree on branch `telos` of `lite3-cpp`) links `liblite3_telos.a` via `LITE3CPP_USE_TELOS=ON` while leaving `/home/darkfell/dev/lib/lite3-cpp` (`main`) untouched.

**Architecture Diagram:**

```mermaid
flowchart TB
    subgraph INS["project_insight (insight_core · Clang 18)"]
        ABI["AbiLayoutExtractor<br/>(getASTRecordLayout)"]
        PLAN["MigrationPlanner<br/>(Tarjan SCC + ModRef + SDG)"]
        LIFT["TelosIrLifter<br/>(AST + EvaluateAsInt + LLVMLifter + LegacyOrigin)"]
        SHIM["StranglerShimEmitter<br/>(C++20 -> Telos C ABI)"]
        IMCP["insight MCP Server (25 Tools)"]
        ABI --> IMCP
        PLAN --> IMCP
        LIFT --> IMCP
        SHIM --> IMCP
    end

    subgraph TEL["project_telos v0.5.1 (ZERO Clang)"]
        CLI["telos ws run / build --depfile<br/>MCP Server (16 Tools)"]
        MAC["cmake/TelosMacros.cmake"]
        SKL["plugin/telos/skills/telos-cpp-migration/SKILL.md"]
    end

    subgraph L3["lib/lite3-cpp-telos (Branch: telos)"]
        W1["Wave 1: lite3_hash · lite3_hex · lite3_key_tag"]
        W2["Wave 2: lite3_node_layout · lite3_btree_read"]
        OR["liblite3_telos.a + lite3_telos.h<br/>lite3-cpp_test + test_telos_differential"]
        W1 --> W2 --> OR
    end

    IMCP --> W1
    CLI --> OR
    MAC --> L3
    SKL -.-> L3
```

**Tech Stack:** C++20 (`-Wall -Wextra`), CMake 3.25+, Ninja, Clang 18 (`project_insight` `insight_core` ONLY), LLVM 18.1.3 (`telos_llvm` ONLY), Z3, `nlohmann_json`, Catch2 (`project_insight`), GoogleTest (`lite3-cpp`).

## Global Constraints

- **Zero Clang inside `project_telos`**: `ldd project_telos/build/telos | grep -i clang` MUST remain empty; `INSIGHT_ANALYSIS_ONLY=ON` inside `project_insight` MUST remain 100% zero-Clang, zero-LLVM, zero-`l3kvg`.
- **Zero `project_telos` dependency inside `project_insight`**: `project_insight` emits canonical `TelosIR` v0.5 JSON/S-expr strings directly.
- **Zero LLVM in `telos_{ir,verify,refactor,workspace}`** and **zero `l3kvg` outside `telos_workspace`/`telos`**.
- **Zero modifications to `project_dendron`, `l3kvg`, or `/home/darkfell/dev/lib/lite3-cpp` (`main`)**: all `lite3-cpp` migration commits go strictly to the `telos` branch in worktree `/home/darkfell/dev/lib/lite3-cpp-telos`.
- **Zero custom Telos runtime library**: `liblite3_telos.a` links ONLY standard `libc` + `-pthread`.
- **Zero compiler warnings** under `-Wall -Wextra` in `project_telos` and clean builds in `project_insight` and `lite3-cpp-telos`.

## File Map

| Task | Repo | Create | Modify | Test |
|---|---|---|---|---|
| **Task 1** | `project_insight` | `include/insight/migration/abi_layout_extractor.hpp`, `src/migration/abi_layout_extractor.cpp`, `include/insight/migration/migration_planner.hpp`, `src/migration/migration_planner.cpp`, `tests/migration/test_telos_migration_bridge.cpp` | `CMakeLists.txt` (strictly after `INSIGHT_ANALYSIS_ONLY` return!) | `insight_tests "[migration]"` + full `insight_tests` |
| **Task 2** | `project_insight` | `include/insight/migration/telos_ir_lifter.hpp`, `src/migration/telos_ir_lifter.cpp`, `include/insight/migration/strangler_shim_emitter.hpp`, `src/migration/strangler_shim_emitter.cpp` | `CMakeLists.txt`, `src/mcp/server.cpp`, `tests/migration/test_telos_migration_bridge.cpp` | `insight_tests "[migration]"` + full `insight_tests` + `project_telos` zero-Clang check |
| **Task 3** | `project_telos` | `cmake/TelosMacros.cmake`, `plugin/telos/skills/telos-cpp-migration/SKILL.md` | `CMakeLists.txt` (`0.5.1`), `include/telos/ir.hpp`, `src/verify/graph_lower.cpp`, `src/cli/cli_common.hpp`, `src/cli/cli_workspace.cpp`, `src/cli/cli_commands.cpp`, `src/cli/mcp_server.cpp`, `tests/test_telos_verify.cpp`, `tests/test_telos_e2e.cpp`, `README.md` | All 13 `project_telos` CTest suites + all 3 binary isolation checks |
| **Task 4** | `lib/lite3-cpp-telos` (branch `telos`) | `telos/telos.workspace.json`, `telos/modules/lite3_hash.telos`, `telos/modules/lite3_hex.telos`, `telos/modules/lite3_key_tag.telos`, `include/lite3_telos_shim.hpp` | `.gitignore`, `CMakeLists.txt`, `include/utils/hash.hpp`, `src/utils/hex.cpp`, `include/packed_node_layout.hpp` | `telos ws verify/test` + `lite3-cpp_test` (`ON` & `OFF`) + Ninja no-op rebuild check |
| **Task 5** | `lib/lite3-cpp-telos` (branch `telos`) | `telos/modules/lite3_node_layout.telos`, `telos/modules/lite3_btree_read.telos`, `test/test_telos_differential.cpp` | `telos/telos.workspace.json`, `CMakeLists.txt`, `include/lite3_telos_shim.hpp`, `src/buffer.cpp` | `telos ws verify/test --require-path-complete` + `lite3-cpp_test` (`ON` & `OFF`) + `test_telos_differential` |

---

### Task 1 (`project_insight`): `AbiLayoutExtractor` & `MigrationPlanner`

**Files (`project_insight`):**
- Create: `include/insight/migration/abi_layout_extractor.hpp`
- Create: `src/migration/abi_layout_extractor.cpp`
- Create: `include/insight/migration/migration_planner.hpp`
- Create: `src/migration/migration_planner.cpp`
- Create: `tests/migration/test_telos_migration_bridge.cpp`
- Modify: `CMakeLists.txt` (add `src/migration/*.cpp` to `insight_core` with `-fno-rtti` where Clang headers are included, strictly AFTER `if(INSIGHT_ANALYSIS_ONLY) return()`!)

**Interfaces:**
- Consumes: `insight::InsightGraph`, `insight::ClangIngestDriver`, `insight::ModRefClusterer`, `insight::SDGSlicer`, Clang `ASTContext::getASTRecordLayout`.
- Produces:
  - `struct FieldLayoutInfo`, `struct RecordAbiLayout`, `struct AbiExtractionResult`
  - `class AbiLayoutExtractor`:
    - `extract_from_source(std::string_view code, std::string_view filename, const std::vector<std::string>& record_names = {}, const std::vector<std::string>& extra_args = {}) const`
    - `extract_from_file(const std::string& file_path, const std::vector<std::string>& record_names = {}, const std::vector<std::string>& compile_args = {}) const`
    - `extract_from_compile_commands(const std::string& compile_commands_path, const std::vector<std::string>& record_names = {}) const`
  - `enum class Liftability { AutoLiftable, AgentGuided, FfiBoundary };`
  - `struct MigrationSymbolPlan`, `struct MigrationWave`, `struct MigrationPlanResult`
  - `class MigrationPlanner`:
    - `plan(const InsightGraph& graph, std::string_view namespace_filter = {}) const`

- [ ] **Step 1: Write failing Catch2 tests in `tests/migration/test_telos_migration_bridge.cpp`**

Test:
1. `AbiLayoutExtractor::extract_from_file` directly on `/home/darkfell/dev/lib/lite3-cpp/include/packed_node_layout.hpp` (with `-I/home/darkfell/dev/lib/lite3-cpp/include -std=c++20`) targeting `lite3cpp::PackedNodeLayout`:
   - Assert `size_bytes == 96`, `align_bytes == 1`, `is_packed == true`, `is_trivially_copyable == true`, `is_standard_layout == true`.
   - Assert exact byte offsets & sizes: `gen_type` @ `0` (4B), `hashes` @ `4` (28B, `array_count == 7`), `size_kc` @ `32` (4B), `kv_ofs` @ `36` (28B, `array_count == 7`, `is_union_member == true`), `child_ofs` @ `64` (32B, `array_count == 8`, `is_union_member == true`).
2. `AbiLayoutExtractor::extract_from_source` on a standard padded C++ struct (`struct Padded { uint8_t tag; int64_t val; }`) verifying `size_bytes == 16`, `align_bytes == 8`, `is_packed == false`, `val.byte_offset == 8`.
3. `MigrationPlanner::plan` on a synthetic 3-tier C++ call graph (pure leaf `hash_fn`, mid-tier `lookup_fn` calling `hash_fn`, mutually recursive SCC `{rec_a, rec_b}`, `std::vector` function `vec_fn` → `AgentGuided`, and `yyjson_read` caller → `FfiBoundary`):
   - Assert `hash_fn` is in Wave 1 with `AutoLiftable`; `lookup_fn` is in Wave 2; `{rec_a, rec_b}` share an SCC wave; `vec_fn` is `AgentGuided`; `yyjson` caller is `FfiBoundary`.

- [ ] **Step 2: Register files in `project_insight/CMakeLists.txt` and verify test compilation fails**

Run: `cmake --build /home/darkfell/dev/project_insight/build --target insight_tests -j"$(nproc)"`
Expected: FAIL (`abi_layout_extractor.hpp` / `migration_planner.hpp` not yet implemented).

- [ ] **Step 3: Implement `AbiLayoutExtractor` (`abi_layout_extractor.{hpp,cpp}`)**

Use `clang::tooling::runToolOnCodeWithArgs` / `ClangTool` with a custom `ASTConsumer` + `RecursiveASTVisitor` calling `ctx.getASTRecordLayout(RD)`:
- Recursively flatten anonymous `RecordDecl` (`isAnonymousStructOrUnion()`) fields by adding parent offset to child `getFieldOffset(i) / 8`.
- Detect `is_packed` via `RD->hasAttr<clang::PackedAttr>()` or `layout.getAlignment().getQuantity() == 1 && has_multi_byte_field`.
- Compute `array_count` via `ctx.getAsConstantArrayType(field->getType())`.
- Note: mark `src/migration/abi_layout_extractor.cpp` with `-fno-rtti` in `CMakeLists.txt` (matching `clang_ingest.cpp`!).

- [ ] **Step 4: Implement `MigrationPlanner` (`migration_planner.{hpp,cpp}`)**

1. Collect all `SymbolKind::Function` nodes matching `namespace_filter` (excluding compiler builtins / system headers).
2. Build directed adjacency list over `EdgeKind::CALLS`, run iterative Tarjan SCC, and compute topological wave depth (`wave = 1 + max(wave(callee_scc))`) sorted deterministically by `(wave, scc_id, symbol_name)`.
3. Run `ModRefClusterer::cluster_classes(graph)` to attach `cluster_id` and compute direct caller count (`incoming CALLS`) per function.
4. Classify `Liftability` from signature/body node attributes & callee names (`std::vector`/`std::string`/`throw`/`virtual` → `AgentGuided`; external C calls like `yyjson_*`/`malloc`/`free`/`fopen` → `FfiBoundary`; clean scalar/bitwise/span/pointer+len → `AutoLiftable`).

- [ ] **Step 5: Build & run `insight_tests` + verify `project_telos` `INSIGHT_ANALYSIS_ONLY=ON` untouched & commit**

Run: `cmake --build /home/darkfell/dev/project_insight/build -j"$(nproc)" && /home/darkfell/dev/project_insight/build/insight_tests "[migration]" && /home/darkfell/dev/project_insight/build/insight_tests`
Expected: All `insight_tests` (478+ existing + new `[migration]`) PASS.

```bash
cd /home/darkfell/dev/project_insight && git add CMakeLists.txt include/insight/migration/ src/migration/ tests/migration/ && git commit -m "feat(insight): add AbiLayoutExtractor & MigrationPlanner for C++ to Telos migration"
```

---

### Task 2 (`project_insight`): `TelosIrLifter`, `StranglerShimEmitter` & 4 New MCP Tools (21 → 25)

**Files (`project_insight`):**
- Create: `include/insight/migration/telos_ir_lifter.hpp`
- Create: `src/migration/telos_ir_lifter.cpp`
- Create: `include/insight/migration/strangler_shim_emitter.hpp`
- Create: `src/migration/strangler_shim_emitter.cpp`
- Modify: `CMakeLists.txt` (add new `.cpp` files to `insight_core`, `-fno-rtti` on `telos_ir_lifter.cpp`, AFTER `INSIGHT_ANALYSIS_ONLY` return!)
- Modify: `src/mcp/server.cpp` (register 4 new MCP tools → 25 tools total!)
- Modify: `tests/migration/test_telos_migration_bridge.cpp`

**Interfaces:**
- Consumes: Task 1's `AbiLayoutExtractor` & `MigrationPlanner`, `ClangIngestDriver`, `InsightGraph`, `LLVMLifter` / `OwnershipInferrer` / `ContractMiner`, `dendron::synth::sha256_hex` (already linked by `insight_core`!).
- Produces:
  - `class TelosIrLifter`:
    - `lift_from_source(std::string_view code, std::string_view filename, const LiftRequest& req, const std::vector<std::string>& extra_args = {}) const`
    - `lift_from_compile_commands(const std::string& compile_commands_path, const LiftRequest& req) const`
    - Returns `LiftResult { bool ok; std::string module_json; std::string module_sexpr; std::vector<LiftedFunctionReport> functions; std::vector<std::string> lift_notes; std::string error; }`
  - `class StranglerShimEmitter`:
    - `emit(const ShimEmitRequest& req) const` → `ShimEmitResult { bool ok; std::string header_code; std::string error; }`
  - 4 new MCP tools in `project_insight/src/mcp/server.cpp`:
    - `insight_extract_abi_layout`
    - `insight_plan_migration_order`
    - `insight_lift_to_telos_ir`
    - `insight_emit_strangler_shim`

- [ ] **Step 1: Write failing Catch2 tests for `TelosIrLifter`, `StranglerShimEmitter` & all 4 new MCP tools**

Add tests to `tests/migration/test_telos_migration_bridge.cpp`:
1. **Live lift of real `lite3-cpp` functions**:
   - Lift `djb2_hash` (`include/utils/hash.hpp`), `key_tag_byte_count` & `encode_key_tag` & `decode_key_tag` (`include/packed_node_layout.hpp`) via `TelosIrLifter`:
     - Verify `module_json` parses as valid JSON with `ir_version: 5`, every lifted function has `origin.{file, symbol, line, legacy_sha256}` (64-char hex SHA-256!), `djb2_hash` / `key_tag_byte_count` are mechanically lifted with folded `constexpr` constants (`EvaluateAsInt`, e.g., `64`, `16384`, `4194304`), and `module_sexpr` is emitted cleanly.
   - Lift a C++ function using `std::vector` + `throw` (`hex_decode` in `src/utils/hex.cpp`): verify clean stub emission + non-empty actionable `lift_notes[]` explaining `std::vector`/`throw` -> `mut_slice<u8>` + `result<i64, i32>`.
2. **`StranglerShimEmitter`**: emit a `#ifdef LITE3CPP_USE_TELOS` C++20 shim header for `lite3_telos_djb2_hash` + `lite3_telos_decode_key_tag` and verify `#include "lite3_telos.h"`, `telos_slice_u8`, `std::is_constant_evaluated()`, and `std::bit_cast<double>` patterns.
3. **MCP Server 25-tool test**:
   - Instantiate `insight::MCPServer`, call `tools/list`, assert **25** tools including `insight_extract_abi_layout`, `insight_plan_migration_order`, `insight_lift_to_telos_ir`, `insight_emit_strangler_shim`.
   - Call all 4 new MCP tools end-to-end via `handle_message(...)` and assert `isError == false` and valid structured JSON responses!

- [ ] **Step 2: Run `insight_tests "[migration]"` to verify failure**

Run: `cmake --build /home/darkfell/dev/project_insight/build --target insight_tests -j"$(nproc)"`
Expected: FAIL (`telos_ir_lifter.hpp` / `strangler_shim_emitter.hpp` undefined).

- [ ] **Step 3: Implement `TelosIrLifter` & `StranglerShimEmitter`**

1. `src/migration/telos_ir_lifter.cpp`:
   - Parse target TU(s) with Clang (`-fno-rtti`), locate requested symbols by qualified or simple name, extract source text span via `SourceManager` and hash normalized source with `dendron::synth::sha256_hex` for `LegacyOrigin::legacy_sha256`.
   - Map C++ scalar/pointer+len/`string_view`/`span`/`optional` params & returns to `TelosIR` v0.5 JSON types; fold `constexpr` subexpressions via `expr->EvaluateAsInt(val, ctx)` (folding `1u << 6`, `config::node_key_count`, `NODE_GEN_MASK`, `sizeof(...)` directly to integer literals!).
   - Mechanically lift clean `CompoundStmt`, `DeclStmt`, `IfStmt`, `WhileStmt`, `ForStmt` (desugared to `init; while(cond) { body; inc; }`), `ReturnStmt`, `BinaryOperator`, `UnaryOperator`, `CastExpr` (including signed `char` -> `i32` -> `u32`!), `ArraySubscriptExpr` on byte spans into canonical `TelosIR` v0.5 JSON + canonical S-expr printer!
   - On unsupported C++ constructs (`CXXThrowExpr`, `CXXConstructExpr` of STL types, raw pointer arithmetic beyond slice indexing, `reinterpret_cast`), emit a clean placeholder body and push a concrete `lift_notes` entry (`file:line — construct X requires agent-guided Telos synthesis`).
   - Run `InsightGraph` effect/ownership hints when available (`ReadMem`/`WriteMem`/`Pure`/`Alloc`/`Lock`) and seed candidate `requires` from early guard `if (x >= bound) return false;` statements.
2. `src/migration/strangler_shim_emitter.cpp`:
   - Deterministically generate clean C++20 shim header guarded by `#ifdef <guard_macro>` mapping C++ signatures (`std::string_view`, `std::span<const std::byte>`, `std::optional<T>`, `double` via `std::bit_cast<double>`) onto Telos C ABI structs (`telos_slice_u8`, `telos_mut_slice_u8`, `telos_result_*`).

- [ ] **Step 4: Wire 4 new MCP tools in `project_insight/src/mcp/server.cpp`**

Add schemas and handlers for `insight_extract_abi_layout`, `insight_plan_migration_order`, `insight_lift_to_telos_ir`, and `insight_emit_strangler_shim` cleanly to `server.cpp` (21 → 25 tools total).

- [ ] **Step 5: Build & run full `insight_tests` + verify `project_telos` stays 100% zero-Clang & commit**

Run: `cmake --build /home/darkfell/dev/project_insight/build -j"$(nproc)" && /home/darkfell/dev/project_insight/build/insight_tests && cmake --build /home/darkfell/dev/project_telos/build -j"$(nproc)" && (! ldd /home/darkfell/dev/project_telos/build/telos | grep -i clang && echo "ZERO_CLANG_IN_TELOS: PASS")`
Expected: All `insight_tests` PASS, `project_telos` builds cleanly with 0 warnings and `ZERO_CLANG_IN_TELOS: PASS`.

```bash
cd /home/darkfell/dev/project_insight && git add CMakeLists.txt include/insight/migration/ src/migration/ src/mcp/server.cpp tests/migration/ && git commit -m "feat(insight): add TelosIrLifter, StranglerShimEmitter & 4 migration MCP tools (25 total)"
```

---

### Task 3 (`project_telos` `v0.5.1`): `AtomicCas` DFG Polish, `telos ws run` / `telos_ws_run`, `--depfile`, `TelosMacros.cmake` & `telos-cpp-migration` Skill

**Files (`project_telos`):**
- Create: `cmake/TelosMacros.cmake`
- Create: `plugin/telos/skills/telos-cpp-migration/SKILL.md`
- Modify: `CMakeLists.txt` (bump `0.5.0` → `0.5.1`)
- Modify: `include/telos/ir.hpp` (`kTelosVersion = "0.5.1"`)
- Modify: `src/cli/cli_common.hpp` (`kTelosVersion = "0.5.1"`, `WorkspaceBuildRequest::depfile`, `run_workspace_jit_capturing_stdout`)
- Modify: `src/cli/cli_common.cpp` (`run_workspace_jit_capturing_stdout`)
- Modify: `src/verify/graph_lower.cpp` (`AtomicCas` `global_data_shadow_` taint DFG edge)
- Modify: `src/cli/cli_workspace.cpp` (`ws run`, `--depfile <out.d>` atomic Makefile/Ninja depfile emission, `ws_action_run`)
- Modify: `src/cli/cli_commands.cpp` (update `print_usage` for `ws run` & `--depfile`)
- Modify: `src/cli/mcp_server.cpp` (register tool #16 `telos_ws_run` with POSIX stdout capture!)
- Modify: `tests/test_telos_verify.cpp` (`AtomicCas` global taint regression test)
- Modify: `tests/test_telos_e2e.cpp` (`telos ws run`, 16-tool MCP `telos_ws_run`, `--depfile` format + space escaping, 5-skill plugin check!)
- Modify: `README.md` (`v0.5.1`, 16 MCP tools, `telos ws run`, `--depfile`, `cmake/TelosMacros.cmake`, 5-skill plugin, M5b roadmap)

**Interfaces:**
- Consumes: Task 5's `TelosLlvmBackend::run_workspace_jit`, `TelosWorkspace::manifest()` & `root_dir()`.
- Produces:
  - CLI: `telos ws run [--dir <path>] [--module <name>] [--fn <name>] [-O0|-O2|-O3] [--cpu <name>] [strictness flags]`
  - CLI: `telos ws build ... --depfile <path.d>` (atomic GCC/Ninja `.d` depfile!)
  - MCP tool #16: `telos_ws_run` (`workspace_dir`, optional `entry_module`, `entry_fn`, `opt_level`, `cpu`, strictness flags)
  - `cmake/TelosMacros.cmake`: `telos_add_library(...)` & `telos_add_executable(...)` with Ninja `DEPFILE` support!
  - `plugin/telos/skills/telos-cpp-migration/SKILL.md`

- [ ] **Step 1: Write failing tests in `tests/test_telos_verify.cpp` and `tests/test_telos_e2e.cpp`**

1. `tests/test_telos_verify.cpp`: Test tainted `desired` value written via `Expr::AtomicCas` into a `GlobalDecl` `atomic<i64>` and read via `AtomicLoad` into a `Sink` → triggers `TaintViolation`!
2. `tests/test_telos_e2e.cpp`:
   - `telos ws run --dir <ws>` executes multi-module `main` via ORC LLJIT, returns JSON `ok: true, exit_value: 0, stdout: "WS_OK_V2\n"`.
   - `telos ws build --dir <ws> --emit-lib lib.a --emit-header h.h --depfile out.d` emits a valid GCC/Ninja `.d` file referencing `telos.workspace.json`, `modules/math.telos`, and `modules/app.telos`.
   - MCP `tools/list` returns **16** tools (including `telos_ws_run`), and calling `telos_ws_run` returns `ok: true, exit_value: 0, stdout: ...` with zero JSON-RPC stdout corruption!
   - Plugin integrity check verifies all **5** skills (adding `telos-cpp-migration`) and `cmake/TelosMacros.cmake` exists and contains `telos_add_library` + `DEPFILE`.

- [ ] **Step 2: Run targeted tests to verify failure**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_verify test_telos_e2e -j"$(nproc)" && /home/darkfell/dev/project_telos/build/test_telos_verify && /home/darkfell/dev/project_telos/build/test_telos_e2e`
Expected: FAIL on new `AtomicCas` taint, `ws run`, `--depfile`, 16-tool MCP, and 5th skill assertions.

- [ ] **Step 3: Implement `AtomicCas` shadow DFG, `telos ws run`, `--depfile`, `telos_ws_run`, `TelosMacros.cmake` & `telos-cpp-migration` skill**

1. `src/verify/graph_lower.cpp`: In `Expr::AtomicCas`, mirror `DFG(desired_node -> global_data_shadow_[target_node])` when `target_node` has a shadow data node (4 lines matching `AtomicFetchAdd`).
2. `src/cli/cli_workspace.cpp` & `src/cli/cli_common.{hpp,cpp}`:
   - Add `run_workspace_jit_capturing_stdout` wrapping `TelosLlvmBackend::run_workspace_jit` inside `capture_stdout_during`.
   - Add `ws_action_run` (auto-detecting the unique module defining `entry_fn` when `--module` is omitted, failing closed if 0 or >1 modules match!).
   - Add `--depfile <path.d>` to `ws_action_build` / `build_workspace_with_cache`: format `<escaped_outputs>: <escaped_manifest> <escaped_module_paths...>\n` and write via `telos::write_file_atomic` (rejecting empty `--depfile ""`!).
3. `src/cli/mcp_server.cpp`: Register tool #16 `telos_ws_run` reusing `get_or_open_warm_workspace` + `run_workspace_jit_capturing_stdout`.
4. Create `cmake/TelosMacros.cmake` implementing `telos_add_library` & `telos_add_executable` using `add_custom_command(... DEPFILE <out.d> ...)` (guarding `DEPFILE` for Ninja/Make generators cleanly on CMake >= 3.20!).
5. Create `plugin/telos/skills/telos-cpp-migration/SKILL.md` with valid YAML frontmatter and exact 5-phase strangler-fig runbook referencing all 4 `project_insight` migration MCP tools and `project_telos` workspace MCP tools.
6. Update `CMakeLists.txt` (`0.5.1`), `include/telos/ir.hpp` (`kTelosVersion`), `src/cli/cli_common.hpp`, and `README.md`.

- [ ] **Step 4: Build & run all 13 `project_telos` CTest suites + all 3 isolation checks + commit**

Run: `cmake --build /home/darkfell/dev/project_telos/build -j"$(nproc)" && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure && (! ldd /home/darkfell/dev/project_telos/build/telos | grep -i clang && echo "ZERO_CLANG_IN_TELOS: PASS") && (! nm -u /home/darkfell/dev/project_telos/build/libtelos_ir.a /home/darkfell/dev/project_telos/build/libtelos_verify.a /home/darkfell/dev/project_telos/build/libtelos_refactor.a /home/darkfell/dev/project_telos/build/libtelos_workspace.a | grep -i llvm && echo "ZERO_LLVM_IN_NON_LLVM_LIBS: PASS") && (! nm -u /home/darkfell/dev/project_telos/build/libtelos_ir.a /home/darkfell/dev/project_telos/build/libtelos_verify.a /home/darkfell/dev/project_telos/build/libtelos_refactor.a /home/darkfell/dev/project_telos/build/libtelos_llvm.a | grep -i l3kvg && echo "ZERO_L3KVG_OUTSIDE_WORKSPACE: PASS")`
Expected: 13/13 PASS, 0 warnings, all 3 isolation checks PASS.

```bash
cd /home/darkfell/dev/project_telos && git add -A && git commit -m "feat(telos): add telos ws run, telos_ws_run MCP #16, --depfile, TelosMacros.cmake, telos-cpp-migration skill & v0.5.1 docs"
```

---

### Task 4 (`lib/lite3-cpp-telos` — branch `telos`): Worktree Setup & Wave 1 Migration (`lite3_hash`, `lite3_hex`, `lite3_key_tag`)

**Files (`lib/lite3-cpp-telos` on branch `telos`):**
- Create worktree: `git -C /home/darkfell/dev/lib/lite3-cpp worktree add /home/darkfell/dev/lib/lite3-cpp-telos -b telos`
- Create: `telos/telos.workspace.json`
- Create: `telos/modules/lite3_hash.telos`
- Create: `telos/modules/lite3_hex.telos`
- Create: `telos/modules/lite3_key_tag.telos`
- Create: `include/lite3_telos_shim.hpp`
- Modify: `.gitignore` (add `.telos_ws/` and `build_telos*`!)
- Modify: `CMakeLists.txt` (add `LITE3CPP_USE_TELOS=ON`, include `TelosMacros.cmake`, `telos_add_library(lite3_telos ...)`, link `lite3_telos` into `lite3-cpp`)
- Modify: `include/utils/hash.hpp`, `src/utils/hex.cpp`, `include/packed_node_layout.hpp` (clean `#ifdef LITE3CPP_USE_TELOS` shims preserving `lite3cpp::legacy::*` reference functions AND `std::is_constant_evaluated()` compile-time `constexpr`!)

**Interfaces:**
- Consumes: Task 1–2 `project_insight` migration tools (run live against `lite3-cpp` to extract `PackedNodeLayout` ABI + Wave 1 lifted skeletons & exact `LegacyOrigin` SHA-256 hashes!), Task 3 `telos` binary + `cmake/TelosMacros.cmake` + `--depfile`.
- Produces:
  - Z3-verified Wave 1 `export_c` C ABI functions:
    - `uint32_t lite3_telos_djb2_hash(telos_slice_u8 key)`
    - `telos_result_i64_i32 lite3_telos_hex_encode(telos_slice_u8 src, telos_mut_slice_u8 dst)`
    - `telos_result_i64_i32 lite3_telos_hex_decode(telos_slice_u8 src, telos_mut_slice_u8 dst)`
    - `uint64_t lite3_telos_key_tag_byte_count(uint64_t klen_with_null)`
    - `telos_result_u64_i32 lite3_telos_encode_key_tag(telos_mut_slice_u8 dst, uint64_t key_len)`
    - `telos_result_KeyTagDecoded_i32 lite3_telos_decode_key_tag(telos_slice_u8 buf, int64_t vo)`

- [ ] **Step 1: Create clean `telos` worktree & run `project_insight` migration bridge on `lite3-cpp`**

1. Create `/home/darkfell/dev/lib/lite3-cpp-telos` on branch `telos` (verify `/home/darkfell/dev/lib/lite3-cpp` stays strictly on `main` and clean!).
2. Run `project_insight`'s new `insight_extract_abi_layout`, `insight_plan_migration_order`, and `insight_lift_to_telos_ir` against `lite3-cpp` to verify exact `PackedNodeLayout` offsets (`+0/+4/+32/+36/+64`, `96` bytes) and capture exact `LegacyOrigin` (`file`, `symbol`, `line`, `legacy_sha256`) for Wave 1 functions!

- [ ] **Step 2: Author & Z3-verify Wave 1 modules (`lite3_hash`, `lite3_hex`, `lite3_key_tag`)**

1. Initialize `telos/telos.workspace.json` via `telos ws init --dir telos --name lite3_telos --format sexpr`.
2. Author all 3 Wave 1 `.telos` modules (`ir_version 5`, `export_c true`, `(vis public)`, exact `LegacyOrigin`, Z3-proved `requires`/`ensures` + `while` `invariant`/`decreases`, and path-complete `TestDecl`s):
   - `lite3_hash.telos`: bit-exact DJB2 handling signed-char sign-extension (`if b >= 128` -> `cast(sub(cast(b, i32), 256), u32)` else `cast(b, u32)`).
   - `lite3_hex.telos`: `hex_encode` & `hex_decode` with Z3-proved bounds on `src` and `dst` (lowercase `'0'..'9','a'..'f'`, decoding `'0'..'9','a'..'f','A'..'F'`, error code `-1` odd length, `-2` invalid hex char, `-3` buffer too small).
   - `lite3_key_tag.telos`: `KeyTagDecoded { klen_with_null: u32, tag_bytes: u64 }`, `key_tag_byte_count`, `encode_key_tag`, `decode_key_tag` with Z3-proved shift safety & `vo + tb + klen <= buf.len`.
3. Verify strictly with ZERO relaxed flags:
   Run: `/home/darkfell/dev/project_telos/build/telos ws verify --dir /home/darkfell/dev/lib/lite3-cpp-telos/telos && /home/darkfell/dev/project_telos/build/telos ws test --dir /home/darkfell/dev/lib/lite3-cpp-telos/telos --require-path-complete`
   Expected: `ok: true`, 0 diagnostics, 100% path-complete tests PASS!

- [ ] **Step 3: Wire CMake/Ninja `TelosMacros.cmake` + Wave 1 C++ shims & verify both `LITE3CPP_USE_TELOS=ON` and `OFF`**

1. Update `CMakeLists.txt` in `lib/lite3-cpp-telos` with `option(LITE3CPP_USE_TELOS "..." ON)`, include `TelosMacros.cmake`, call `telos_add_library(lite3_telos WORKSPACE ${CMAKE_CURRENT_SOURCE_DIR}/telos OPT O2)`, and link `lite3_telos` into `lite3-cpp` when `LITE3CPP_USE_TELOS=ON`.
2. Add `include/lite3_telos_shim.hpp` and `#ifdef LITE3CPP_USE_TELOS` forwarding in `hash.hpp` (with `if (!std::is_constant_evaluated())`), `hex.cpp`, and `packed_node_layout.hpp`, preserving `lite3cpp::legacy::*` reference helpers for differential testing.
3. Build & test with **Ninja** (`LITE3CPP_USE_TELOS=ON`), verify a **second `ninja` run does 0 work** (proving `--depfile` incremental integration!), and verify `LITE3CPP_USE_TELOS=OFF` also builds & passes 100% of `lite3-cpp_test`!

Run:
```bash
cmake -S /home/darkfell/dev/lib/lite3-cpp-telos -B /home/darkfell/dev/lib/lite3-cpp-telos/build_telos_on -G Ninja -DLITE3CPP_BUILD_TESTS=ON -DLITE3CPP_USE_TELOS=ON && cmake --build /home/darkfell/dev/lib/lite3-cpp-telos/build_telos_on && ctest --test-dir /home/darkfell/dev/lib/lite3-cpp-telos/build_telos_on --output-on-failure && ninja -C /home/darkfell/dev/lib/lite3-cpp-telos/build_telos_on -n
cmake -S /home/darkfell/dev/lib/lite3-cpp-telos -B /home/darkfell/dev/lib/lite3-cpp-telos/build_telos_off -G Ninja -DLITE3CPP_BUILD_TESTS=ON -DLITE3CPP_USE_TELOS=OFF && cmake --build /home/darkfell/dev/lib/lite3-cpp-telos/build_telos_off && ctest --test-dir /home/darkfell/dev/lib/lite3-cpp-telos/build_telos_off --output-on-failure
```
Expected: 100% PASS on both `ON` and `OFF`; `ninja -n` reports `ninja: no work to do.`!

- [ ] **Step 4: Commit Wave 1 on branch `telos` in `lib/lite3-cpp-telos`**

```bash
cd /home/darkfell/dev/lib/lite3-cpp-telos && git add .gitignore CMakeLists.txt include/ src/ telos/telos.workspace.json telos/modules/ && git commit -m "feat(telos): add Wave 1 verified Telos modules (hash, hex, key_tag) & CMake/Ninja depfile integration"
```

---

### Task 5 (`lib/lite3-cpp-telos` — branch `telos`): Wave 2 Migration (`lite3_node_layout`, `lite3_btree_read`) & Differential Equivalence Oracle

**Files (`lib/lite3-cpp-telos` on branch `telos`):**
- Create: `telos/modules/lite3_node_layout.telos`
- Create: `telos/modules/lite3_btree_read.telos`
- Create: `test/test_telos_differential.cpp`
- Modify: `telos/telos.workspace.json`
- Modify: `CMakeLists.txt` (register `test_telos_differential` CTest target when `LITE3CPP_BUILD_TESTS AND LITE3CPP_USE_TELOS`)
- Modify: `include/lite3_telos_shim.hpp`
- Modify: `src/buffer.cpp` (route `BufferView` read/lookup core through `lite3_telos_*` when `LITE3CPP_USE_TELOS` is defined, preserving legacy C++ under `lite3cpp::legacy::BufferViewLegacy` for head-to-head differential testing!)

**Interfaces:**
- Consumes: Wave 1 modules (`lite3_hash`, `lite3_key_tag`), exact `PackedNodeLayout` ABI offsets verified by `insight_extract_abi_layout` (`+0/+4/+32/+36/+64`, `96` bytes).
- Produces:
  - `lite3_node_layout.telos`: `read_u32_le`, `read_u64_le`, `read_i64_le`, `node_gen`, `node_type`, `node_size`, `node_key_count`, `node_hash_at`, `node_kv_ofs_at`, `node_child_ofs_at` (all Z3-bounds-proved!).
  - `lite3_btree_read.telos` (importing `lite3_hash`, `lite3_key_tag`, `lite3_node_layout`):
    - `struct LookupHit { val_ofs: i64, val_type: u8 }`
    - `struct ByteSpan { ofs: i64, len: i64 }`
    - `lite3_telos_find_key(buf: slice<u8>, root_ofs: i64, key: slice<u8>, key_hash: u32) -> result<LookupHit, i32>`
    - `lite3_telos_find_arr(buf: slice<u8>, root_ofs: i64, index: u32) -> result<LookupHit, i32>`
    - `lite3_telos_read_bool(buf: slice<u8>, val_ofs: i64) -> result<bool, i32>`
    - `lite3_telos_read_i64(buf: slice<u8>, val_ofs: i64) -> result<i64, i32>`
    - `lite3_telos_read_f64_bits(buf: slice<u8>, val_ofs: i64) -> result<u64, i32>`
    - `lite3_telos_read_str_span(buf: slice<u8>, val_ofs: i64) -> result<ByteSpan, i32>`
    - `lite3_telos_read_bytes_span(buf: slice<u8>, val_ofs: i64) -> result<ByteSpan, i32>`
    - `lite3_telos_arr_size(buf: slice<u8>, root_ofs: i64) -> result<u32, i32>`

- [ ] **Step 1: Author & Z3-verify Wave 2 modules (`lite3_node_layout.telos` & `lite3_btree_read.telos`)**

1. `lite3_node_layout.telos`:
   - Implement `read_u32_le(buf: slice<u8>, ofs: i64) -> u32` with `(requires (and (gte (var ofs) (i64 0)) (lte (add (var ofs) (i64 4)) (slice_len (var buf)))))`, `read_u64_le`, `read_i64_le`.
   - Implement `PackedNodeLayout` accessors (`node_gen`, `node_type`, `node_size`, `node_key_count`, `node_hash_at`, `node_kv_ofs_at`, `node_child_ofs_at`) using exact verified byte offsets (`+0`, `+4 + 4*idx`, `+32`, `+36 + 4*idx`, `+64 + 4*idx`) and Z3-proved `ofs + 96 <= len(buf)` + index bounds (`0 <= idx < 7` / `0 <= idx < 8`).
   - Stamp `LegacyOrigin` provenance pointing to `include/packed_node_layout.hpp` & `include/node.hpp`.
2. `lite3_btree_read.telos`:
   - Import `lite3_hash`, `lite3_key_tag`, `lite3_node_layout`.
   - Implement `lite3_telos_find_key` (B-tree descent bounded by `depth < 10` with `(decreases (sub (i32 10) (var depth)))`, matching `lite3-cpp`'s exact hash-collision probing & exact key-byte comparison against `decode_key_tag`!) and `lite3_telos_find_arr` (array B-tree descent by `u32 index`).
   - Implement typed zero-copy decoders (`read_bool`, `read_i64`, `read_f64_bits`, `read_str_span`, `read_bytes_span`, `arr_size`) matching `lite3-cpp`'s exact value framing (including string null-terminator & length prefix encoding in `src/buffer.cpp` — read lines 1800–2020 of `src/buffer.cpp` first to verify exact byte-for-byte framing!).
3. Verify strictly via `telos ws verify` + `telos ws test --require-path-complete`:
   Run: `/home/darkfell/dev/project_telos/build/telos ws verify --dir /home/darkfell/dev/lib/lite3-cpp-telos/telos && /home/darkfell/dev/project_telos/build/telos ws test --dir /home/darkfell/dev/lib/lite3-cpp-telos/telos --require-path-complete`
   Expected: `ok: true`, 0 diagnostics, 100% path-complete tests PASS!

- [ ] **Step 2: Wire `BufferView` read/lookup core in `src/buffer.cpp` to `lite3_telos_*`**

Route `BufferView::try_get_*`, `BufferView::arr_try_get_*`, `BufferView::get_type_noexcept`, `BufferView::try_get_value`, and `BufferView::arr_size` through `lite3_telos_*` when `LITE3CPP_USE_TELOS` is defined (using `std::bit_cast<double>` for `f64_bits`), while exposing the legacy C++ reference path under `lite3cpp::legacy` for differential testing and `LITE3CPP_USE_TELOS=OFF`!

- [ ] **Step 3: Write & run `test/test_telos_differential.cpp` + full `lite3-cpp_test`**

Cover side-by-side differential equivalence between `lite3cpp::legacy` and `lite3_telos_*`:
- `djb2_hash`: empty, ASCII, UTF-8, every high-bit signed-`char` byte `0x80..0xFF`, 256-byte keys.
- `hex_encode`/`hex_decode`: empty, all 256 byte values, upper/lower/mixed hex, odd-length & invalid-char rejection.
- `key_tag`: 1/2/3/4-byte varint boundary values (`62, 63, 16382, 16383, 4194302, 4194303`), zero-length & truncated buffers.
- `BufferView` B-tree & decoders: flat & multi-level split objects (200+ keys), nested objects & arrays (100+ elements), all value types (`Null`, `Bool`, `Int64`, `Float64` including `-0.0`/`NaN`/`Inf` bit-exact via `std::memcmp`, `String`, `Bytes`, `Object`, `Array`), hash-collision keys, missing keys, out-of-bounds array indices, and systematically truncated/corrupted byte buffers (every prefix length `0..buf.size()`!).

- [ ] **Step 4: Run full cross-repo verification across ALL 3 repos & commit Wave 2**

Run:
1. `lib/lite3-cpp-telos` (`LITE3CPP_USE_TELOS=ON` AND `OFF`, Ninja no-op check, `lite3-cpp_test` + `test_telos_differential`).
2. `project_insight` (`insight_tests` full suite).
3. `project_telos` (`13/13` CTest + `ZERO_CLANG_IN_TELOS` + `ZERO_LLVM_IN_NON_LLVM_LIBS` + `ZERO_L3KVG_OUTSIDE_WORKSPACE`).
4. Verify `/home/darkfell/dev/lib/lite3-cpp` (`main`), `project_dendron`, and `l3kvg` are 100% untouched!

```bash
cd /home/darkfell/dev/lib/lite3-cpp-telos && git add CMakeLists.txt include/ src/ test/ telos/telos.workspace.json telos/modules/ && git commit -m "feat(telos): add Wave 2 verified Telos modules (node_layout, btree_read) & differential C++ equivalence oracle"
```
