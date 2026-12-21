# Project Telos — Milestone 0 & Milestone 1 Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Factor `project_insight` into standalone zero-Clang `insight_graph` + `insight_analysis` libraries (Milestone 0) and build `project_telos` v0.1 (`TelosIR` → `InsightGraph` CFG+DFG → `insight_analysis` + Z3 Pre-Commit Barrier → LLVM 18 ORC JIT & Native AOT ELF binary + C ABI `.h` + `telos` CLI & `--stdio` MCP server), gated by the mandatory 3-Layer Clang-18 vs. Telos Bit-for-Bit Parity Gate on `Hello, World!`.

**Architecture:** `project_insight`'s CMake is split non-breakingly via `INSIGHT_ANALYSIS_ONLY=ON/OFF` so `project_telos` consumes `insight_graph` and `insight_analysis` alongside `project_dendron`'s `dendron_synth` + `dendron_smt_z3` with zero Clang dependency. Inside `project_telos`, four cleanly layered static/executable targets (`telos_ir`, `telos_verify`, `telos_llvm`, `telos`) enforce a C++ type-level verification barrier: LLVM 18 codegen accepts only a `VerifiedTelosModule` produced after type/effect checking, IFDS uninitialized-variable analysis, Z3 `SMTPathVerifier` branch feasibility checking, and `GraphStatsAnalyzer` dead-symbol auditing.

**Architecture Diagram:**

```mermaid
flowchart TB
    AGENT["AI Agent / Human<br/>(JSON-Schema AST or Bijective S-Expr)"]

    subgraph Telos["project_telos (Zero Clang Dependency)"]
        IR["telos_ir<br/>ir.hpp · codec.hpp · typecheck.hpp"]
        VER["telos_verify<br/>graph_lower.hpp · verifier.hpp · synth_profile.hpp"]
        LLVM["telos_llvm (LLVM 18.1.3)<br/>llvm_codegen.hpp (accepts ONLY VerifiedTelosModule)"]
        CLI["telos CLI & --stdio MCP JSON-RPC 2.0 Server"]
        IR --> VER --> LLVM --> CLI
    end

    subgraph Deps["Shared Ecosystem Libraries"]
        DENDRON["project_dendron<br/>dendron_synth · dendron_smt_z3 · lite3-cpp"]
        INSIGHT["project_insight (INSIGHT_ANALYSIS_ONLY=ON)<br/>insight_graph · insight_analysis"]
        LLVM18["LLVM 18.1.3 (/usr/lib/llvm-18)"]
    end

    AGENT <--> CLI
    DENDRON --> IR
    DENDRON --> VER
    INSIGHT --> VER
    LLVM18 --> LLVM
```

**Tech Stack:** C++20, CMake ≥ 3.25, LLVM 18.1.3 (`/usr/lib/llvm-18/lib/cmake/llvm`, RTTI enabled), `project_insight` (`insight_graph`, `insight_analysis`), `project_dendron` (`dendron_synth`, `dendron_smt_z3`, `lite3-cpp`), Z3, `nlohmann_json`, `clang-18` + `objcopy` (verification gate only, never linked into `project_telos`).

## Global Constraints

- **Zero Clang inside `project_telos`**: `project_telos/CMakeLists.txt` MUST NEVER call `find_package(Clang)` or link any `clang*` library.
- **Type-Enforced Verification Barrier**: `VerifiedTelosModule` has a private constructor (friend: `TelosVerifier`); every `telos_llvm` entrypoint takes `const VerifiedTelosModule&`.
- **No Shell Injection**: Native linking in `telos_llvm` and subprocess execution in parity tests MUST use `fork()` + `execv()`/`execvp()` with explicit `argv[]` (never `std::system()` or `popen()` with untrusted paths).
- **Mandatory Milestone 1 Gating Assertion**: `test_clang_vs_telos_parity` MUST verify (1) identical runtime stdout/stderr/exit status, (2) 100% bit-for-bit identical `.text` and `.rodata.str1.1` bytes & SHA-256 against `clang-18 -O2 -fPIC -fno-exceptions -fno-rtti -fno-asynchronous-unwind-tables -c`, and (3) clean `VerifiedTelosModule` proof + sealed `telos.ir.v1` bundle.
- **Clean `project_insight` Baseline**: Milestone 0 touches ONLY `/home/darkfell/dev/project_insight/CMakeLists.txt` (leave `features_capabilities.md` untracked) and must pass 100% of both `INSIGHT_ANALYSIS_ONLY=ON` and `INSIGHT_ANALYSIS_ONLY=OFF` (`478/478 insight_tests`).
- **Wire Bounds & Fail-Closed Defaults**: `kMaxIrDepth = 128`, MCP `--stdio` max line length `1 MiB` (`1048576` bytes), keyed HMAC-SHA256 sealing required by default unless `--allow-unkeyed` is explicitly passed.

---

### Task 1: Milestone 0 — Non-Breaking `project_insight` CMake Library Factoring

**Files:**
- Modify: `/home/darkfell/dev/project_insight/CMakeLists.txt:1-225`

**Interfaces:**
- Consumes: Existing `src/graph/{graph,edge}.cpp`, all 18 `src/analysis/*.cpp`, and `project_dendron` (`dendron_smt_z3`).
- Produces:
  - CMake option `INSIGHT_ANALYSIS_ONLY` (default `OFF`).
  - Static library target `insight_graph` (`PUBLIC` include `${CMAKE_CURRENT_SOURCE_DIR}/include`, C++20 STL only).
  - Static library target `insight_analysis` (`PUBLIC` links `insight_graph dendron_smt_z3`).
  - Existing `insight_core` umbrella target links `PUBLIC insight_graph insight_analysis` when `INSIGHT_ANALYSIS_ONLY=OFF`.

- [ ] **Step 1: Verify baseline `project_insight` CMakeLists.txt & zero upward dependencies**

Run:
```bash
grep -rnE '#include.*(clang|llvm|L3KVG|frontend/|storage/|cli/|mcp/|refactor/)' \
  /home/darkfell/dev/project_insight/include/insight/graph \
  /home/darkfell/dev/project_insight/src/graph \
  /home/darkfell/dev/project_insight/include/insight/analysis \
  /home/darkfell/dev/project_insight/src/analysis || echo "ZERO_UPWARD_DEPS"
```
Expected: `ZERO_UPWARD_DEPS`

- [ ] **Step 2: Refactor `/home/darkfell/dev/project_insight/CMakeLists.txt` to expose `insight_graph` and `insight_analysis`**

Update `/home/darkfell/dev/project_insight/CMakeLists.txt` so that:
1. `option(INSIGHT_ANALYSIS_ONLY "Build only insight_graph and insight_analysis (no Clang/LLVM/L3KVG)" OFF)` is declared immediately after `project(...)`.
2. `project_dendron` is added once via `if(NOT TARGET dendron_core)` right before `insight_analysis`:
```cmake
option(INSIGHT_ANALYSIS_ONLY "Build only insight_graph and insight_analysis libraries (no Clang/LLVM/L3KVG)" OFF)

set(DENDRON_DIR "${CMAKE_CURRENT_SOURCE_DIR}/../project_dendron" CACHE PATH "Path to project_dendron")
if(NOT TARGET dendron_core)
    add_subdirectory(${DENDRON_DIR} ${CMAKE_CURRENT_BINARY_DIR}/dendron EXCLUDE_FROM_ALL)
endif()

# Core graph data structure (C++20 STL only)
add_library(insight_graph STATIC
    src/graph/graph.cpp
    src/graph/edge.cpp
)
target_include_directories(insight_graph PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
    $<INSTALL_INTERFACE:include>
)
target_compile_features(insight_graph PUBLIC cxx_std_20)

# Program analysis & SMT verification library (zero Clang/LLVM/L3KVG)
add_library(insight_analysis STATIC
    src/analysis/modref_cluster.cpp
    src/analysis/provenance.cpp
    src/analysis/slicer.cpp
    src/analysis/sdg_slicer.cpp
    src/analysis/icfg.cpp
    src/analysis/taint_analysis.cpp
    src/analysis/uninit_analysis.cpp
    src/analysis/lcp_analysis.cpp
    src/analysis/typestate_analysis.cpp
    src/analysis/smt_path_verifier.cpp
    src/analysis/concurrency_analyzer.cpp
    src/analysis/alias_analysis.cpp
    src/analysis/context_sensitive_alias.cpp
    src/analysis/memory_ssa.cpp
    src/analysis/svfg.cpp
    src/analysis/control_dependence.cpp
    src/analysis/alias_dataflow.cpp
    src/analysis/graph_stats.cpp
)
target_link_libraries(insight_analysis PUBLIC insight_graph dendron_smt_z3)
target_compile_features(insight_analysis PUBLIC cxx_std_20)

if(INSIGHT_ANALYSIS_ONLY)
    return()
endif()
```
3. Below `if(INSIGHT_ANALYSIS_ONLY) return() endif()`:
   - Remove the 20 moved sources (`src/graph/*` and `src/analysis/*`) from `add_library(insight_core STATIC ...)`.
   - Add `insight_graph insight_analysis` to `target_link_libraries(insight_core PUBLIC ...)`.
   - Remove the duplicate `add_subdirectory(${DENDRON_DIR} ...)` near line 216 (keep `target_link_libraries(insight_core PUBLIC insight_graph insight_analysis dendron_dialects dendron_lens_lite3 dendron_active_lite3 dendron_synth dendron_smt_z3)`).

- [ ] **Step 3: Test standalone `INSIGHT_ANALYSIS_ONLY=ON` build (zero Clang/LLVM/L3KVG)**

Run:
```bash
rm -rf /tmp/test_insight_analysis_only_build && \
cmake -S /home/darkfell/dev/project_insight -B /tmp/test_insight_analysis_only_build -DINSIGHT_ANALYSIS_ONLY=ON && \
cmake --build /tmp/test_insight_analysis_only_build --target insight_graph insight_analysis -j$(nproc) && \
ls -lh /tmp/test_insight_analysis_only_build/libinsight_graph.a /tmp/test_insight_analysis_only_build/libinsight_analysis.a && \
rm -rf /tmp/test_insight_analysis_only_build
```
Expected: Both `libinsight_graph.a` and `libinsight_analysis.a` build cleanly with zero Clang/LLVM/L3KVG messages in CMake configure output.

- [ ] **Step 4: Test full backward-compatible `INSIGHT_ANALYSIS_ONLY=OFF` build and run all 478 `insight_tests`**

Run:
```bash
cmake -S /home/darkfell/dev/project_insight -B /home/darkfell/dev/project_insight/build -DINSIGHT_ANALYSIS_ONLY=OFF && \
cmake --build /home/darkfell/dev/project_insight/build --target insight insight_tests -j$(nproc) && \
/home/darkfell/dev/project_insight/build/insight_tests
```
Expected: `All tests passed (6901 assertions in 478 test cases)`.

- [ ] **Step 5: Commit & push Milestone 0 in `project_insight`**

```bash
cd /home/darkfell/dev/project_insight && \
git add CMakeLists.txt && \
git commit -m "build(insight): split insight_graph and insight_analysis with INSIGHT_ANALYSIS_ONLY mode" && \
git push origin feat/dendron-smt
```

---

### Task 2: `project_telos` CMake Scaffold, `TelosIR` v0.1 Data Model & Bijective JSON/Lite3/S-Expr Codecs

**Files:**
- Create: `/home/darkfell/dev/project_telos/CMakeLists.txt`
- Create: `/home/darkfell/dev/project_telos/include/telos/ir.hpp`
- Create: `/home/darkfell/dev/project_telos/include/telos/codec.hpp`
- Create: `/home/darkfell/dev/project_telos/src/ir/ir.cpp`
- Create: `/home/darkfell/dev/project_telos/src/ir/codec_lite3.cpp`
- Create: `/home/darkfell/dev/project_telos/src/ir/codec_sexpr.cpp`
- Create: `/home/darkfell/dev/project_telos/tests/test_telos_ir.cpp`

**Interfaces:**
- Consumes: `lite3-cpp` (`buffer.hpp`, `json.hpp`), `dendron_synth` (`dendron/synth.hpp`), `nlohmann_json::nlohmann_json`.
- Produces:
  - `namespace telos`:
    - `enum class TypeKind : uint8_t { Void, Bool, I32, I64, U8, StrZ, Struct, Enum, Slice, Own, Ref, MutRef, Handle }`
    - `struct TelosType { TypeKind kind; bool operator==(const TelosType&) const = default; }`
    - `namespace EffectBits { inline constexpr uint32_t Pure=0, ReadMem=1u<<0, WriteMem=1u<<1, Alloc=1u<<2, Lock=1u<<3, Io=1u<<4, Ffi=1u<<5; }`
    - `struct LegacyOrigin { std::string repo; std::string usr; std::string legacy_symbol; bool operator==(const LegacyOrigin&) const = default; }`
    - `enum class UnaryOp : uint8_t { Neg, Not }`
    - `enum class BinaryOp : uint8_t { Add, Sub, Mul, Div, Eq, Neq, Lt, Lte, Gt, Gte, And, Or }`
    - `struct Expr`, `struct Stmt`, `struct ParamDecl`, `struct ExternFuncDecl`, `struct FuncDecl`, `struct TelosModule`, `struct SymbolRename`, `struct TelosPatch`
    - `constexpr uint32_t kMaxIrDepth = 128;`
    - Helpers: `type_to_string`, `string_to_type`, `effects_to_names`, `names_to_effects`, `unary_op_to_string`, `string_to_unary_op`, `binary_op_to_string`, `string_to_binary_op`, `make_hello_world_module()`
    - Codecs (`include/telos/codec.hpp`):
      - `template <typename T> struct CodecResult { bool ok = false; T value{}; std::vector<dendron::synth::RepairDiagnostic> diagnostics; }`
      - `std::string encode_json(const TelosModule& mod);`
      - `CodecResult<TelosModule> decode_json(std::string_view json);`
      - `CodecResult<lite3cpp::Buffer> encode_lite3(const TelosModule& mod);`
      - `CodecResult<TelosModule> decode_lite3(const lite3cpp::Buffer& buf);`
      - `CodecResult<TelosModule> decode_lite3(std::span<const uint8_t> bytes);`
      - `std::string encode_sexpr(const TelosModule& mod);`
      - `CodecResult<TelosModule> decode_sexpr(std::string_view sexpr);`
      - `CodecResult<TelosModule> decode_telos_auto(std::string_view text);`
      - `std::string encode_patch_json(const TelosPatch& patch);`
      - `CodecResult<TelosPatch> decode_patch_json(std::string_view json);`

- [ ] **Step 1: Create `/home/darkfell/dev/project_telos/CMakeLists.txt` (zero Clang!)**

```cmake
cmake_minimum_required(VERSION 3.25)
project(project_telos VERSION 0.1.0 LANGUAGES C CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

find_package(nlohmann_json REQUIRED)
find_package(Threads REQUIRED)

# Ecosystem dependencies (ZERO Clang!)
set(DENDRON_DIR "${CMAKE_CURRENT_SOURCE_DIR}/../project_dendron" CACHE PATH "Path to project_dendron")
if(NOT TARGET dendron_core)
    add_subdirectory(${DENDRON_DIR} ${CMAKE_CURRENT_BINARY_DIR}/dendron EXCLUDE_FROM_ALL)
endif()

set(INSIGHT_DIR "${CMAKE_CURRENT_SOURCE_DIR}/../project_insight" CACHE PATH "Path to project_insight")
set(INSIGHT_ANALYSIS_ONLY ON CACHE BOOL "Build only insight_graph and insight_analysis" FORCE)
if(NOT TARGET insight_analysis)
    add_subdirectory(${INSIGHT_DIR} ${CMAKE_CURRENT_BINARY_DIR}/insight EXCLUDE_FROM_ALL)
endif()

# LLVM 18.1.3 (Backend only — no Clang!)
find_package(LLVM 18 REQUIRED CONFIG HINTS /usr/lib/llvm-18/lib/cmake/llvm)
message(STATUS "Telos found LLVM ${LLVM_PACKAGE_VERSION} in ${LLVM_DIR}")

add_library(telos_ir STATIC
    src/ir/ir.cpp
    src/ir/codec_lite3.cpp
    src/ir/codec_sexpr.cpp
)
target_include_directories(telos_ir PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
    $<INSTALL_INTERFACE:include>
)
target_link_libraries(telos_ir PUBLIC
    dendron_synth
    lite3-cpp
    nlohmann_json::nlohmann_json
)
target_compile_options(telos_ir PRIVATE -Wall -Wextra)

enable_testing()
add_executable(test_telos_ir tests/test_telos_ir.cpp)
target_link_libraries(test_telos_ir PRIVATE telos_ir)
add_test(NAME test_telos_ir COMMAND test_telos_ir)
```

- [ ] **Step 2: Write `/home/darkfell/dev/project_telos/include/telos/ir.hpp` and `/home/darkfell/dev/project_telos/include/telos/codec.hpp`**

Create `include/telos/ir.hpp` defining `TypeKind`, `TelosType`, `EffectBits`, `LegacyOrigin`, `UnaryOp`, `BinaryOp`, `Expr` (using `std::variant<LitBool, LitI32, LitI64, LitStrZ, Var, Unary, Binary, Call>` with `std::unique_ptr<Expr>` for recursive children and deep value equality `operator==` + `clone()`), `Stmt` (`std::variant<Let, Assign, If, Return, ExprStmt>` with `operator==` + `clone()`), `ParamDecl`, `ExternFuncDecl`, `FuncDecl`, `TelosModule` (`ir_version = 1`, `module_name`, `externs`, `functions`), `SymbolRename`, `TelosPatch` (`upsert_externs`, `upsert_functions`, `remove_symbol_ids`, `rename_symbols`), and `make_hello_world_module()`.

Create `include/telos/codec.hpp` declaring `CodecResult<T>`, `kMaxIrDepth = 128`, `encode_json`, `decode_json`, `encode_lite3`, `decode_lite3` (buffer & span), `encode_sexpr`, `decode_sexpr`, `decode_telos_auto`, `encode_patch_json`, `decode_patch_json`, and `sexpr_grammar_spec()`.

- [ ] **Step 3: Write the failing test `/home/darkfell/dev/project_telos/tests/test_telos_ir.cpp`**

Include deterministic assertions (standalone C++20 test harness returning 0 on pass, non-zero on fail, printing pass counts):
1. `test_hello_world_json_roundtrip`: `decode_json(encode_json(hello)) == hello` and deterministic JSON string equality.
2. `test_hello_world_lite3_roundtrip`: `decode_lite3(encode_lite3(hello)) == hello`.
3. `test_hello_world_sexpr_roundtrip`: `decode_sexpr(encode_sexpr(hello)) == hello`, AND parsing the exact canonical spec S-expression literal:
   ```lisp
   (module "hello"
     (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
     (fn "fn:main" (name "main") (export_c true) (params) (ret i32) (effects ffi io)
       (body
         (expr (call "extern:puts" (str_z "Hello, World!")))
         (ret (i32 0)))))
   ```
   produces a `TelosModule` equal to `make_hello_world_module()`.
4. `test_complex_control_flow_and_origin_bijection`: module with `If`/`else`, `Let` with and without `init`, `Assign`, `Unary` (`Neg`/`Not`), all `BinaryOp`s, `LitBool`/`LitI32`/`LitI64`/`LitStrZ`, `LegacyOrigin`, `requires_exprs`/`ensures_exprs` round-trips identically through JSON, Lite3, S-expr, and `decode_telos_auto`.
5. `test_depth_limit_and_malformed_diagnostics`: deeply nested expression (`depth > 128`) and malformed JSON/S-expr fail closed with `SynthStage::Decode` `RepairDiagnostic`s.
6. `test_patch_json_roundtrip`: `TelosPatch` with upserts, removes, and renames round-trips identically.

- [ ] **Step 4: Run configure/build to verify TDD red state (missing `.cpp` implementations)**

Run:
```bash
cmake -S /home/darkfell/dev/project_telos -B /home/darkfell/dev/project_telos/build && \
cmake --build /home/darkfell/dev/project_telos/build --target test_telos_ir
```
Expected: FAIL (missing `src/ir/{ir,codec_lite3,codec_sexpr}.cpp`).

- [ ] **Step 5: Implement `src/ir/ir.cpp`, `src/ir/codec_lite3.cpp`, and `src/ir/codec_sexpr.cpp`**

- `src/ir/ir.cpp`: deep-copy constructors/assignment, `operator==` for recursive `Expr`/`Stmt`, string conversion helpers (`type_to_string`, `string_to_type`, `effects_to_names`, `names_to_effects`, op conversions), `make_hello_world_module()`.
- `src/ir/codec_lite3.cpp`:
  - Canonical deterministic JSON encoder (exact field order: `ir_version`, `module_name`, `externs`, `functions`) via `nlohmann::ordered_json`.
  - Strict JSON decoder enforcing `ir_version == 1`, rejecting unknown `op`/`kind`/`type`/effect names with exact `json_path` and `dendron::synth::rank_candidates(...)` suggestions, enforcing `depth <= kMaxIrDepth`.
  - `encode_lite3`: encodes canonical JSON into `lite3cpp::Buffer` via `lite3cpp::lite3_json::from_json_string(encode_json(mod))`.
  - `decode_lite3`: validates non-empty buffer, converts via `lite3cpp::lite3_json::to_json_string(buf)` and parses via `decode_json(...)` (wrapping `lite3cpp` exceptions cleanly into `SynthStage::Decode` diagnostics).
  - `encode_patch_json` / `decode_patch_json` for `TelosPatch`.
- `src/ir/codec_sexpr.cpp`:
  - Recursive-descent S-expression lexer/parser (strings with `\"`, `\\`, `\n`, `\t`, `\r`, `\0`; atoms; signed 64-bit integers; `true`/`false`; `;` line comments; depth bounded by `kMaxIrDepth`).
  - Canonical pretty-printer matching the spec syntax:
    - `(module "<name>" (extern ...) ... (fn ...))`
    - `(extern "<id>" (c_name "<c>") (params (<n> <t>) ...) (ret <t>) (effects <e>...))`
    - `(fn "<id>" (name "<n>") (export_c true|false) [(origin "<repo>" "<usr>" "<sym>")] (params ...) (ret <t>) (effects ...) [(requires ...)] [(ensures ...)] (body <stmt>...))`
    - Statements: `(let <name> <type> [<expr>])`, `(set <name> <expr>)`, `(if <cond> (then <stmt>...) [(else <stmt>...)])`, `(ret [<expr>])`, `(expr <expr>)`
    - Expressions: `(bool true|false)`, `(i32 <n>)`, `(i64 <n>)`, `(str_z "<s>")`, `(var <name>)`, `(neg <e>)`, `(not <e>)`, `(<binop> <lhs> <rhs>)` where `<binop>` ∈ `{add, sub, mul, div, eq, neq, lt, lte, gt, gte, and, or}`, `(call "<callee_id>" <arg>...)`.
  - `decode_telos_auto`: skips leading whitespace; `'('` → `decode_sexpr`, `'{'` → `decode_json`, otherwise returns `SynthStage::Decode` error.

- [ ] **Step 6: Build and run `test_telos_ir`**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target test_telos_ir -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure -R test_telos_ir
```
Expected: `100% tests passed, 0 tests failed out of 1`.

- [ ] **Step 7: Commit Task 2**

```bash
cd /home/darkfell/dev/project_telos && \
git add CMakeLists.txt include/telos/ir.hpp include/telos/codec.hpp src/ir/ir.cpp src/ir/codec_lite3.cpp src/ir/codec_sexpr.cpp tests/test_telos_ir.cpp && \
git commit -m "feat(telos): scaffold project_telos with TelosIR v0.1 and bijective JSON/Lite3/S-expr codecs"
```

---

### Task 3: `TelosTypeChecker` — Types, Scope, Definite Return, Div-by-Zero & Transitive Effects

**Files:**
- Create: `/home/darkfell/dev/project_telos/include/telos/typecheck.hpp`
- Create: `/home/darkfell/dev/project_telos/src/ir/typecheck.cpp`
- Modify: `/home/darkfell/dev/project_telos/CMakeLists.txt` (add `src/ir/typecheck.cpp` to `telos_ir`)
- Modify: `/home/darkfell/dev/project_telos/tests/test_telos_ir.cpp` (add type-checker test cases)

**Interfaces:**
- Consumes: `telos/ir.hpp`, `dendron::synth::RepairDiagnostic`, `dendron::synth::rank_candidates`.
- Produces:
  - `struct TypeCheckResult { bool ok = false; std::vector<dendron::synth::RepairDiagnostic> diagnostics; };`
  - `class TelosTypeChecker { public: [[nodiscard]] TypeCheckResult check(const TelosModule& mod) const; };`

- [ ] **Step 1: Create `/home/darkfell/dev/project_telos/include/telos/typecheck.hpp` and add failing type-checker tests to `tests/test_telos_ir.cpp`**

Add tests covering every rule:
1. `test_typecheck_hello_world_ok`: canonical `Hello, World!` passes with 0 diagnostics.
2. `test_typecheck_effect_violation`: `pure` function calling `extern:puts` (`ffi io`) fails with `code == "EffectViolation"`, `json_path == "$.functions[0].body[0].expr"`.
3. `test_typecheck_transitive_effect_violation`: `pure` `caller` calling `helper` (`io`) fails with `code == "EffectViolation"`.
4. `test_typecheck_unknown_callee_candidates`: calling `"extern:put"` fails with `code == "UnknownCallee"` and `candidates[0] == "extern:puts"`.
5. `test_typecheck_missing_return`: `i32` function where `else` branch lacks `Return` fails with `code == "MissingReturn"`.
6. `test_typecheck_if_non_bool_cond`: `if (1)` fails with `code == "TypeMismatch"`, `expected == "bool"`, `actual == "i32"`.
7. `test_typecheck_static_div_by_zero`: `Binary(Div, LitI32(10), LitI32(0))` fails with `code == "StaticDivByZero"`.
8. `test_typecheck_duplicate_symbol_id` & `test_typecheck_duplicate_c_symbol`: duplicate IDs or conflicting `export_c`/`c_name` fail closed.
9. `test_typecheck_uninit_let_allowed_by_typechecker`: `Let { name: "x", type: I32, init: nullopt }` followed by `Return(Var("x"))` passes type-checking (it is well-typed, so Task 4's IFDS `UninitializedVariableProblem` catches it!).

- [ ] **Step 2: Run build to confirm TDD red state**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target test_telos_ir
```
Expected: FAIL (missing `src/ir/typecheck.cpp`).

- [ ] **Step 3: Implement `/home/darkfell/dev/project_telos/src/ir/typecheck.cpp` and add it to `CMakeLists.txt`**

Implement:
- Symbol table pass: validate non-empty `id`/`name`, detect duplicate `symbol_id` across `externs` + `functions`, detect duplicate `c_name` across `externs` + `export_c` functions, disallow `Void` parameter or `Let` variable types.
- Build symbol vocabulary (`std::vector<std::string_view>`) for `dendron::synth::rank_candidates(query, vocab, 5)`.
- Function body pass with lexical scope stack (`std::vector<std::unordered_map<std::string, TelosType>>`):
  - Track `definite_return(stmts)` recursively: `Return` → true; `If` → `definite_return(then_body) && definite_return(else_body)`; sequence → true if any statement definitely returns.
  - Validate `Expr` types recursively:
    - `Unary::Neg` requires `I32`/`I64`; `Unary::Not` requires `Bool`.
    - `Binary` arithmetic (`Add`/`Sub`/`Mul`/`Div`) requires matching `I32` or `I64`, returns same; `Div` rejects literal `0` (`LitI32{0}` or `LitI64{0}`) with `StaticDivByZero`.
    - `Binary` relational (`Lt`/`Lte`/`Gt`/`Gte`) requires matching `I32` or `I64`, returns `Bool`.
    - `Binary` equality (`Eq`/`Neq`) requires matching scalar types (`Bool`/`I32`/`I64`/`U8`), returns `Bool`.
    - `Binary` logical (`And`/`Or`) requires `Bool` operands, returns `Bool`.
    - `Call`: resolve `callee_id` against symbol map (if missing, emit `UnknownCallee` with `rank_candidates`); check arg count + arg types; check `(callee_effects & ~caller.effects) == 0` (else emit `EffectViolation` listing missing effect names).
  - `Var` lookup searches scope stack inner-to-outer; if missing, emit `UnknownVariable` with `rank_candidates` over visible variable names.
  - `Return`: `Void` function must not return a value; non-`Void` function must return matching `ret_type`.
  - Exact JSONPath constructed cleanly at every statement/expression (`$.functions[i].body[j].then_body[k]...`).

- [ ] **Step 4: Build and run `test_telos_ir`**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target test_telos_ir -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure -R test_telos_ir
```
Expected: `100% tests passed`.

- [ ] **Step 5: Commit Task 3**

```bash
cd /home/darkfell/dev/project_telos && \
git add CMakeLists.txt include/telos/typecheck.hpp src/ir/typecheck.cpp tests/test_telos_ir.cpp && \
git commit -m "feat(telos): add TelosTypeChecker with transitive effect containment and RepairDiagnostics"
```

---

### Task 4: `GraphLowerer`, `insight_analysis` + Z3 Pre-Commit Barrier, Speculative `apply_and_verify_patch` & `telos.ir.v1` Profile

**Files:**
- Create: `/home/darkfell/dev/project_telos/include/telos/graph_lower.hpp`
- Create: `/home/darkfell/dev/project_telos/src/verify/graph_lower.cpp`
- Create: `/home/darkfell/dev/project_telos/include/telos/verifier.hpp`
- Create: `/home/darkfell/dev/project_telos/src/verify/verifier.cpp`
- Create: `/home/darkfell/dev/project_telos/include/telos/synth_profile.hpp`
- Create: `/home/darkfell/dev/project_telos/src/verify/synth_profile.cpp`
- Create: `/home/darkfell/dev/project_telos/tests/test_telos_verify.cpp`
- Modify: `/home/darkfell/dev/project_telos/CMakeLists.txt` (add `telos_verify` target + `test_telos_verify`)

**Interfaces:**
- Consumes: `telos_ir`, `insight_graph`, `insight_analysis` (`InterproceduralCFG`, `UninitializedVariableProblem`, `IFDSSolver<UninitFact>`, `SMTPathVerifier`, `GraphStatsAnalyzer`, `SDGSlicer`), `dendron_synth`.
- Produces:
  - `struct LoweredGraph`: `{ insight::InsightGraph graph; std::unordered_map<insight::NodeId, std::string> node_id_to_json_path; std::unordered_map<std::string, insight::NodeId> symbol_id_to_node_id; std::unordered_map<std::string, insight::NodeId> fn_entry_nodes; std::vector<BranchRecord> branches; }`
  - `LoweredGraph lower_to_insight_graph(const TelosModule& mod);`
  - `struct TelosVerifyOptions { bool strict_dead_branches = true; bool strict_dead_code = true; unsigned smt_timeout_ms = 5000; };`
  - `struct TelosVerificationReport { size_t graph_nodes = 0; size_t graph_edges = 0; size_t uninit_warnings = 0; size_t dead_branches = 0; size_t unreferenced_internal_symbols = 0; std::vector<std::string> checked_branches; std::vector<std::string> dead_symbol_names; };`
  - `class VerifiedTelosModule` (private constructor, `friend class TelosVerifier`, const accessors `module()`, `graph()`, `node_id_to_json_path()`, `symbol_id_to_node_id()`, `report()`, `certificate()`).
  - `struct TelosVerifyOutcome { bool ok = false; std::optional<VerifiedTelosModule> verified; TelosVerificationReport report; std::vector<dendron::synth::RepairDiagnostic> diagnostics; };`
  - `struct PatchBlastRadius { std::vector<std::string> added_symbols; std::vector<std::string> modified_symbols; std::vector<std::string> removed_symbols; std::vector<std::string> renamed_symbols; std::vector<std::string> affected_symbol_ids; size_t forward_slice_nodes = 0; size_t backward_slice_nodes = 0; };`
  - `struct PatchOutcome { bool ok = false; std::optional<VerifiedTelosModule> verified; PatchBlastRadius blast_radius; std::vector<dendron::synth::RepairDiagnostic> diagnostics; };`
  - `class TelosVerifier { public: static TelosVerifyOutcome verify(const TelosModule& mod, TelosVerifyOptions opts = {}); static PatchOutcome apply_and_verify_patch(const TelosModule& base, const TelosPatch& patch, TelosVerifyOptions opts = {}); };`
  - `void register_telos_synth_profile(dendron::synth::SynthesisRegistry& registry, TelosVerifyOptions default_opts = {});`
  - `std::string build_telos_json_schema();`

- [ ] **Step 1: Add `telos_verify` and `test_telos_verify` to `/home/darkfell/dev/project_telos/CMakeLists.txt`**

```cmake
add_library(telos_verify STATIC
    src/verify/graph_lower.cpp
    src/verify/verifier.cpp
    src/verify/synth_profile.cpp
)
target_link_libraries(telos_verify PUBLIC
    telos_ir
    insight_graph
    insight_analysis
    dendron_synth
)
target_compile_options(telos_verify PRIVATE -Wall -Wextra)

add_executable(test_telos_verify tests/test_telos_verify.cpp)
target_link_libraries(test_telos_verify PRIVATE telos_verify)
add_test(NAME test_telos_verify COMMAND test_telos_verify)
```

- [ ] **Step 2: Write headers (`graph_lower.hpp`, `verifier.hpp`, `synth_profile.hpp`) and failing test `/home/darkfell/dev/project_telos/tests/test_telos_verify.cpp`**

Test cases in `tests/test_telos_verify.cpp`:
1. `test_verify_hello_world_clean`: `TelosVerifier::verify(make_hello_world_module())` succeeds; `verified.has_value()`; `graph_nodes > 0`, `uninit_warnings == 0`, `dead_branches == 0`, `unreferenced_internal_symbols == 0`, `certificate().z3_status == ProofCheckStatus::Proven`.
2. `test_ifds_catches_uninit_variable`: function with `(let x i32)` (no init) followed by `(ret (var x))` fails with `code == "UninitializedUse"` and exact `json_path` pointing to the return statement! Also verify that `(let x i32)` initialized in BOTH `then` and `else` branches before `(ret (var x))` PASSES!
3. `test_smt_catches_contradictory_dead_branch`: function taking `(x i32)` with `(if (and (gt (var x) (i32 5)) (lt (var x) (i32 2))) (then (ret (i32 1))) (else (ret (i32 0))))` fails with `stage == SynthStage::FormalProof`, `code == "DeadBranch"`! And a satisfiable branch `(if (gt (var x) (i32 0)) ...)` PASSES!
4. `test_graph_stats_catches_dead_internal_fn`: module with an unexported uncalled helper function `fn:orphan` fails with `code == "DeadCode"` when `strict_dead_code = true`, whereas an `export_c = true` function PASSES!
5. `test_speculative_patch_rollback_and_blast_radius`:
   - Applying a broken patch (e.g., removing `"extern:puts"` while `"fn:main"` calls it, or introducing an uninit read) returns `ok == false`, leaves `base` untouched, and reports actionable diagnostics.
   - Applying a valid patch adding an exported helper `fn:add` and renaming an internal helper symbol via `rename_symbols` succeeds (`ok == true`), preserves all `Call` references by `symbol_id` in O(1), and reports non-empty `blast_radius` from `SDGSlicer`.
6. `test_dendron_synth_profile_sealed_bundle`: registers `"telos.ir.v1"`, exports Draft-2020-12 JSON Schema (parses as valid JSON with `"ir_version"` & `"functions"`), runs `SynthesisPipeline::verify_and_package` with `HmacSha256Sealer` on `Hello, World!`, unpacks via `unpack_verified_bundle(..., UnpackOptions{.require_keyed_seal = true, .allow_verified_only = true})`, and decodes the canonical Lite3 payload back to an identical `TelosModule`!

- [ ] **Step 3: Run build to confirm TDD red state**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target test_telos_verify
```
Expected: FAIL (missing `src/verify/*.cpp`).

- [ ] **Step 4: Implement `src/verify/graph_lower.cpp`**

Follow the exact `insight_analysis` graph conventions verified in `icfg.cpp`, `uninit_analysis.cpp`, and `smt_path_verifier.cpp`:
- For each `ExternFuncDecl`: add `SymbolKind::Function` node (`name = ext.c_name`, attrs `telos.symbol_id`, `telos.is_extern = "true"`, `telos.effects`), record in `symbol_id_to_node_id`.
- For each `FuncDecl`:
  - Add `SymbolKind::Function` node (`name = fn.name`, attrs `telos.symbol_id`, `telos.export_c`, `telos.effects`), record in `symbol_id_to_node_id`.
  - Add `ControlKind::FunctionEntry` (`fn.name + "_entry"`) and `ControlKind::FunctionExit` (`fn.name + "_exit"`), linked from function symbol via `EdgeKind::CONTAINS`.
  - For each parameter: add `DataKind::Parameter` node (`param_index`, `var_name`, `is_parameter = "true"`, `type`), linked from function symbol via `EdgeKind::CONTAINS` and `entry` via `EdgeKind::DEFINES`.
  - Lower statements recursively:
    - `Let { name, type, init }`:
      - Create `DataKind::Variable` node `var_id` (`var_name = name`, `type = type_to_string(type)`, `has_init = init ? "true" : "false"`), linked from function symbol via `EdgeKind::CONTAINS`.
      - Create `ControlKind::BasicBlock` `bb` (record `node_id_to_json_path[bb]`).
      - Link `prev_bb → bb` via `EdgeKind::FLOWS_TO`.
      - Add `EdgeKind::DECLARES` (`bb → var_id`).
      - If `init` present: emit `EdgeKind::USES` (`bb → used_var`) for reads in `*init` (note: emit reads in a preceding `read_bb` if `init` reads any variable, or directly on `bb` since `var_id` is freshly declared!), emit call edges if `*init` contains `Call`, and add `EdgeKind::DEFINES` (`bb → var_id`).
    - `Assign { name, value }`:
      - Emit `read_bb` (for `USES` of variables in `value`, including self-reads like `x = x + 1`!) followed by `assign_bb` with `EdgeKind::DEFINES` (`assign_bb → target_var_id`) so `is_defined_before_use` cannot mask reading an uninitialized variable in its own RHS.
    - `If { cond, then_body, else_body }`:
      - Create `ControlKind::Branch` `br` (record `node_id_to_json_path[br]`), attach `USES` edges for variables in `cond`, format `cond` into C-style condition string via `format_smt_condition(cond)` (e.g., `((x > 5) && (x < 2))`, `true` → `1`, `false` → `0`) and set `"condition_expr"` attribute on `br`.
      - Create `then_entry` and `else_entry` `BasicBlock`s; add `EdgeKind::BRANCH_TRUE` (`br → then_entry`, `"condition_expr" = cond_str`) and `EdgeKind::BRANCH_FALSE` (`br → else_entry`, `"condition_expr" = cond_str`).
      - Record `BranchRecord{fn.id, fn_entry, br, then_entry, else_entry, cond_str, json_path}` for `SMTPathVerifier`.
      - Lower `then_body` and `else_body`; create `merge` `BasicBlock` if either branch falls through.
    - `Return { value }` / `ExprStmt { expr }`:
      - Create `BasicBlock` `bb`, emit `USES` for variables read, emit `INVOKE_CALL` + `CALLS` (`bb → callee_sym_node`) + `DataKind::CallSite` + `PARAM_BINDING` for any `Call`s; for `Return`, link `bb → fn_exit` via `EdgeKind::FLOWS_TO`.
- Note on `GraphStatsAnalyzer`: `GraphStatsAnalyzer::analyze` treats any `Symbol` node with `in_degree == 0` (excluding `"main"`) as unreferenced. Since `INVOKE_CALL`/`CALLS` edges target callee `SymbolKind::Function` nodes, called functions have `in_degree > 0` while dead internal functions have `in_degree == 0`!

- [ ] **Step 5: Implement `src/verify/verifier.cpp` and `src/verify/synth_profile.cpp`**

In `src/verify/verifier.cpp`:
- `TelosVerifier::verify(mod, opts)`:
  1. Run `TelosTypeChecker::check(mod)` — if errors, return fail-closed immediately.
  2. Run `lower_to_insight_graph(mod)`.
  3. Build `insight::InterproceduralCFG icfg(lowered.graph)`.
  4. Run `insight::UninitializedVariableProblem uninit_prob(lowered.graph, icfg)` + `insight::IFDSSolver<insight::UninitFact> solver(uninit_prob, icfg); solver.solve(); auto warnings = uninit_prob.collect_warnings(solver);`. Map each warning via `lowered.node_id_to_json_path` to `RepairDiagnostic{SynthStage::Validate, ErrorCode::ValidationError, "UninitializedUse", path, ...}`.
  5. Run `insight::SMTPathVerifier smt(opts.smt_timeout_ms)`:
     - For each `BranchRecord` in `lowered.branches`:
       - Compute shortest CFG path from `fn_entry` to `br` (BFS over `FLOWS_TO`/`BRANCH_TRUE`/`BRANCH_FALSE`), append `then_entry` → `smt.verify_path(then_path, lowered.graph, icfg)`, and append `else_entry` → `smt.verify_path(else_path, lowered.graph, icfg)`.
       - If either branch returns `PathFeasibility::Infeasible`, increment `report.dead_branches` and emit `RepairDiagnostic{SynthStage::FormalProof, ErrorCode::ValidationError, "DeadBranch", br.json_path, ...}` (blocking when `opts.strict_dead_branches`).
  6. Run `insight::GraphStatsAnalyzer stats; auto metrics = stats.analyze(lowered.graph);`:
     - Filter `metrics.unreferenced_symbols` to internal `FuncDecl`s where `name != "main"` and `!export_c` (exclude `extern`s only if unused? No: unused `extern`s are also dead declarations unless called, or flag unreferenced internal `FuncDecl`s — specifically check `fn.name != "main" && !fn.export_c`). If any exist and `opts.strict_dead_code`, emit `RepairDiagnostic{SynthStage::Validate, ErrorCode::ValidationError, "DeadCode", ...}`.
  7. If `diagnostics.empty()`: construct `VerifiedTelosModule` with populated `VerificationCertificate` (`validated = true`, `z3_status = ProofCheckStatus::Proven`, one `ProofCheckResult` per checked branch + uninit + stats check).
- `TelosVerifier::apply_and_verify_patch(base, patch, opts)`:
  1. Clone `staged = base` (`base` is never mutated!).
  2. Apply `remove_symbol_ids`, `upsert_externs`, `upsert_functions`, and `rename_symbols` (updating `name` on matching `FuncDecl` or `c_name` on `ExternFuncDecl` while all `Call::callee_id` references stay valid by `symbol_id` in O(1)!). Fail closed if `rename_symbols` references an unknown `symbol_id`.
  3. Record `added_symbols`, `modified_symbols`, `removed_symbols`, `renamed_symbols`.
  4. Lower `base` and `staged`, run `insight::SDGSlicer(staged_graph)` forward & backward slices from every modified/renamed/added function symbol node to compute `forward_slice_nodes`, `backward_slice_nodes`, and `affected_symbol_ids`.
  5. Run `TelosVerifier::verify(staged, opts)`; return `PatchOutcome` with `verified` only if `ok == true`.

In `src/verify/synth_profile.cpp`:
- `build_telos_json_schema()`: emits a complete Draft-2020-12 JSON Schema for `TelosModule` (`ir_version`, `module_name`, `externs`, `functions`, `$defs` for `TelosType`, `EffectName`, `LegacyOrigin`, `Stmt`, `Expr`).
- `register_telos_synth_profile(registry, default_opts)`:
  - Creates a minimal `dendron::Schema` (for `schema_fingerprint` stability) with dialect `"telos.ir"`, version `1`.
  - Registers `SynthesisProfile`:
    - `name = "telos.ir.v1"`
    - `artifact_kind = ArtifactKind::CustomEnvelope`
    - `trust_tier = TrustTier::StateMutating`
    - `auto_approve_verified = false`
    - `custom_schema_builder`: returns `build_telos_json_schema()`
    - `custom_envelope_codec`: decodes `input_lite3` (if non-empty) or `decode_telos_auto(input_json)`, runs `TelosVerifier::verify(mod, default_opts)`, encodes canonical Lite3 via `encode_lite3(mod)`, returns `CustomEnvelopeDecodeResult{true, bytes, std::make_shared<VerifiedTelosModule>(std::move(*out.verified)), {}}` (or diagnostics on failure).

- [ ] **Step 6: Build and run `test_telos_verify`**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target test_telos_verify -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure
```
Expected: `100% tests passed, 0 tests failed out of 2` (`test_telos_ir`, `test_telos_verify`).

- [ ] **Step 7: Commit Task 4**

```bash
cd /home/darkfell/dev/project_telos && \
git add CMakeLists.txt include/telos/graph_lower.hpp include/telos/verifier.hpp include/telos/synth_profile.hpp src/verify/graph_lower.cpp src/verify/verifier.cpp src/verify/synth_profile.cpp tests/test_telos_verify.cpp && \
git commit -m "feat(telos): add InsightGraph lowerer, IFDS+Z3+Stats pre-commit gate, speculative patching, and telos.ir.v1 profile"
```

---

### Task 5: Executable LLVM 18 Backend & Mandatory 3-Layer Clang-18 vs. Telos Bit-for-Bit Parity Gate

**Files:**
- Create: `/home/darkfell/dev/project_telos/include/telos/llvm_codegen.hpp`
- Create: `/home/darkfell/dev/project_telos/src/codegen/llvm_codegen.cpp`
- Create: `/home/darkfell/dev/project_telos/tests/test_telos_llvm.cpp`
- Modify: `/home/darkfell/dev/project_telos/CMakeLists.txt` (add `telos_llvm` target + `test_telos_llvm`)

**Interfaces:**
- Consumes: `telos_verify` (`VerifiedTelosModule`), LLVM 18 (`Core`, `Support`, `IRReader`, `Passes`, `Target`, `Native`, `NativeCodeGen`, `OrcJIT`, `ExecutionEngine`, `MC`, `Object`, `TargetParser`).
- Produces:
  - `enum class OptLevel : uint8_t { O0, O2 };`
  - `struct CodegenOptions { std::string target_triple; std::string cpu; OptLevel opt_level = OptLevel::O2; bool emit_node_metadata = true; };`
  - `struct CodegenResult { bool ok = false; std::string llvm_ir; std::string error; };`
  - `struct JitRunResult { bool ok = false; int64_t exit_value = 0; std::string error; };`
  - `struct LinkResult { bool ok = false; std::string error; };`
  - `class TelosLlvmBackend`:
    - `static CodegenResult emit_ir(const VerifiedTelosModule& verified, const CodegenOptions& opts = {});`
    - `static CodegenResult emit_object(const VerifiedTelosModule& verified, const std::string& obj_path, const CodegenOptions& opts = {});`
    - `static LinkResult link_executable(const std::string& obj_path, const std::string& exe_path);`
    - `static JitRunResult run_jit(const VerifiedTelosModule& verified, std::string_view entry_fn = "main", const CodegenOptions& opts = {});`
    - `static std::string emit_c_header(const VerifiedTelosModule& verified);`

- [ ] **Step 1: Add `telos_llvm` and `test_telos_llvm` to `/home/darkfell/dev/project_telos/CMakeLists.txt`**

```cmake
llvm_map_components_to_libnames(TELOS_LLVM_LIBS
    core
    support
    passes
    target
    native
    nativecodegen
    orcjit
    executionengine
    mc
    object
    targetparser
)

add_library(telos_llvm STATIC
    src/codegen/llvm_codegen.cpp
)
target_include_directories(telos_llvm SYSTEM PRIVATE ${LLVM_INCLUDE_DIRS})
target_compile_definitions(telos_llvm PRIVATE ${LLVM_DEFINITIONS})
target_link_libraries(telos_llvm PUBLIC telos_verify PRIVATE ${TELOS_LLVM_LIBS})
target_compile_options(telos_llvm PRIVATE -Wall -Wextra)

add_executable(test_telos_llvm tests/test_telos_llvm.cpp)
target_link_libraries(test_telos_llvm PRIVATE telos_llvm)
add_test(NAME test_telos_llvm COMMAND test_telos_llvm)
```

> [!IMPORTANT]
> Note that `LLVM 18.1.3` on Ubuntu ships with RTTI enabled (`llvm-config-18 --has-rtti` == `YES`), matching `telos_ir`/`telos_verify` cleanly with zero `-fno-rtti` conflicts!

- [ ] **Step 2: Write `/home/darkfell/dev/project_telos/include/telos/llvm_codegen.hpp` and failing test `/home/darkfell/dev/project_telos/tests/test_telos_llvm.cpp`**

Include 5 comprehensive tests in `tests/test_telos_llvm.cpp`:
1. `test_emit_ir_and_verify_module`: emits LLVM 18 IR for `Hello, World!` at `-O0` and `-O2`, checks `ok == true`, checks `declare ... @puts`, `define ... @main`, `!telos.node_id` at `-O0`.
2. `test_orc_jit_hello_world_and_math`:
   - Runs `Hello, World!` via `TelosLlvmBackend::run_jit(...)` (capturing `stdout` via POSIX `pipe()` + `dup2()` to verify exact `"Hello, World!\n"` output and `exit_value == 0`).
   - Runs a verified branching arithmetic module (`if (x > 10) return x * 2; else return x + 5;`) via ORC JIT and verifies exact computed return value.
3. `test_aot_build_and_c_abi_header`:
   - Compiles a module with an `export_c: true` function `int32_t telos_add(int32_t a, int32_t b)` to `telos_add.o` + generated `telos_add.h`.
   - Compiles a tiny C harness `#include "telos_add.h"` with `cc` (via `fork`/`execv`), links against `telos_add.o`, runs it, and verifies `telos_add(19, 23) == 42`!
4. **`test_clang_vs_telos_parity` (MANDATORY GATING STEP)**:
   - Creates temp workspace `/tmp/telos_parity_gate_<pid>`.
   - **Baseline (`clang-18`)**: writes:
     ```cpp
     extern "C" int puts(const char*);
     int main() { puts("Hello, World!"); return 0; }
     ```
     Runs `clang-18 -O2 -fPIC -fno-exceptions -fno-rtti -fno-asynchronous-unwind-tables -c hello_clang.cpp -o hello_clang.o` and `cc hello_clang.o -o hello_clang` (all via `fork`/`execvp`).
   - **Candidate (`telos`)**: parses canonical S-expr `Hello, World!` (zero C/C++ source), verifies via `TelosVerifier::verify(...)`, emits `hello_telos.o` at `-O2` (with `emit_node_metadata = false` or stripped by O2; default target triple), links `hello_telos`.
   - **Layer 1 Assertion (Runtime Parity)**: executes both `./hello_clang` and `./hello_telos`, asserting `stdout_telos == stdout_clang == "Hello, World!\n"` (14 bytes), `stderr` empty, exit code `0`.
   - **Layer 2 Assertion (Bit-for-Bit `.text` and `.rodata.str1.1` Parity)**: runs `objcopy -O binary --only-section=.text` and `objcopy -O binary --only-section=.rodata.str1.1` on both `hello_clang.o` and `hello_telos.o`, reads the extracted raw bytes, computes `dendron::synth::sha256_hex(...)` on each, prints both SHA-256 digests + byte lengths, and **ASSERTS `text_telos == text_clang` (`sha256_text_telos == sha256_text_clang`) AND `rodata_telos == rodata_clang` (`sha256_rodata_telos == sha256_rodata_clang`)**!
   - **Layer 3 Assertion (Proof Advantage)**: asserts `verified->report().uninit_warnings == 0`, `dead_branches == 0`, `unreferenced_internal_symbols == 0`, and seals a `telos.ir.v1` `ExecutableBundle` via `SynthesisPipeline`.

- [ ] **Step 3: Run build to confirm TDD red state**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target test_telos_llvm
```
Expected: FAIL (missing `src/codegen/llvm_codegen.cpp`).

- [ ] **Step 4: Implement `/home/darkfell/dev/project_telos/src/codegen/llvm_codegen.cpp`**

Key details for exact LLVM 18.1.3 & Clang-18 `-O2` bit-for-bit parity:
- One-time target initialization (`std::call_once`): `llvm::InitializeNativeTarget()`, `llvm::InitializeNativeTargetAsmPrinter()`, `llvm::InitializeNativeTargetAsmParser()`.
- Create `llvm::TargetMachine`:
  - `triple = opts.target_triple.empty() ? llvm::sys::getDefaultTargetTriple() : opts.target_triple;`
  - `cpu = opts.cpu.empty() ? (llvm::Triple(triple).isX86() ? "x86-64" : "generic") : opts.cpu;`
  - `llvm::TargetOptions topts;`
  - `target->createTargetMachine(triple, cpu, "", topts, llvm::Reloc::PIC_, llvm::CodeModel::Small, opts.opt_level == OptLevel::O2 ? llvm::CodeGenOptLevel::Default : llvm::CodeGenOptLevel::None)`
- Module flags & datalayout:
  - `mod->setTargetTriple(triple);`
  - `mod->setDataLayout(tm->createDataLayout());`
  - `mod->setPICLevel(llvm::PICLevel::BigPIC);`
- Function attributes & linkage:
  - Every `FuncDecl`: `ExternalLinkage` if `fn.export_c || fn.name == "main"`, else `InternalLinkage`; add `llvm::Attribute::NoUnwind` (matches `-fno-exceptions -fno-asynchronous-unwind-tables`, no `.eh_frame` / unwind prologue difference!).
  - Every `ExternFuncDecl`: `ExternalLinkage`, `llvm::Attribute::NoUnwind`; for `StrZ` params add `llvm::Attribute::ReadOnly` + `llvm::Attribute::NoCapture` + `llvm::Attribute::NoUndef`.
- `LitStrZ` constants:
  - Emit `llvm::GlobalVariable` with `llvm::ConstantDataArray::getString(ctx, val, /*AddNull=*/true)`, `isConstant = true`, `PrivateLinkage`, `setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global)`, `setAlignment(llvm::Align(1))` — LLVM's x86_64 ELF emitter places this directly into `.rodata.str1.1` identically to `clang-18`!
- Entry block allocas for parameters and `Let` variables (`mem2reg` promotes them to SSA registers cleanly at `-O2`!).
- Attach `!telos.node_id` metadata to instructions when `opts.emit_node_metadata` is true.
- Fail-closed verification: `llvm::verifyModule(*mod, &err_os)` MUST succeed before optimization or emission!
- LLVM 18 `PassBuilder` optimization pipeline:
  - `LoopAnalysisManager LAM; FunctionAnalysisManager FAM; CGSCCAnalysisManager CGAM; ModuleAnalysisManager MAM;`
  - `PassBuilder PB(tm.get()); PB.registerModuleAnalyses(MAM); PB.registerCGSCCAnalyses(CGAM); PB.registerFunctionAnalyses(FAM); PB.registerLoopAnalyses(LAM); PB.crossRegisterProxies(LAM, FAM, CGAM, MAM);`
  - When `opts.opt_level == OptLevel::O2`: `PB.buildPerModuleDefaultPipeline(llvm::OptimizationLevel::O2).run(*mod, MAM);`
- `emit_object`: `llvm::legacy::PassManager pm; tm->addPassesToEmitFile(pm, dest, nullptr, llvm::CodeGenFileType::ObjectFile); pm.run(*mod);`
- `link_executable`: `fork()` + `execvp("cc", {"cc", obj_path, "-o", exe_path, nullptr})` + `waitpid()` (zero shell invocation!).
- `run_jit`: `llvm::orc::LLJITBuilder().create()`, register `DynamicLibrarySearchGenerator::GetForCurrentProcess(jit->getDataLayout().getGlobalPrefix())`, `addIRModule(ThreadSafeModule(...))`, `lookup(entry_fn)`, invoke function pointer returning `int32_t`/`int64_t`/`void`.
- `emit_c_header`: deterministic C/C++ compatible `.h` with `#pragma once`, `<stdint.h>`, `<stdbool.h>`, `#ifdef __cplusplus extern "C" { #endif`, exact C types (`void`, `bool`, `int32_t`, `int64_t`, `uint8_t`, `const char*`).

- [ ] **Step 5: Build and run `test_telos_llvm` (THE MANDATORY BIT-FOR-BIT PARITY GATE!)**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target test_telos_llvm -j$(nproc) && \
/home/darkfell/dev/project_telos/build/test_telos_llvm
```
Expected: ALL tests in `test_telos_llvm` PASS, including `test_clang_vs_telos_parity` reporting **100% bit-for-bit identical `.text` (17 bytes) and `.rodata.str1.1` (14 bytes) SHA-256** between `clang-18` and `telos`!

- [ ] **Step 6: Commit Task 5**

```bash
cd /home/darkfell/dev/project_telos && \
git add CMakeLists.txt include/telos/llvm_codegen.hpp src/codegen/llvm_codegen.cpp tests/test_telos_llvm.cpp && \
git commit -m "feat(telos): add LLVM 18 JIT/AOT/C-ABI backend and passing Clang-18 bit-for-bit parity gate"
```

---

### Task 6: `telos` CLI, `--stdio` MCP JSON-RPC 2.0 Server, End-to-End Tests & `README.md`

**Files:**
- Create: `/home/darkfell/dev/project_telos/src/cli/main.cpp`
- Create: `/home/darkfell/dev/project_telos/tests/test_telos_e2e.cpp`
- Modify: `/home/darkfell/dev/project_telos/CMakeLists.txt` (add `telos` executable + `test_telos_e2e`)
- Modify: `/home/darkfell/dev/project_telos/README.md`

**Interfaces:**
- Consumes: `telos_ir`, `telos_verify`, `telos_llvm`, `dendron_synth`, `nlohmann_json`.
- Produces:
  - Binary `/home/darkfell/dev/project_telos/build/telos`:
    - CLI subcommands:
      - `telos schema [--format json-schema|sexpr-spec]`
      - `telos fmt --input <file|-> --to json|sexpr|lite3 [--out <file>]`
      - `telos verify --input <file|-> --author <id> [--key-file <path> | --allow-unkeyed] [--out bundle.l3b]` (exit `0` verified, `2` diagnostics, `1` usage/IO/sealer error)
      - `telos patch --base <file> --patch <file> [--out <file>]`
      - `telos run --input <file|bundle.l3b> [--fn main] [--key-file <path> | --allow-unkeyed]`
      - `telos build --input <file|bundle.l3b> --out <bin> [--emit-ir out.ll] [--emit-obj out.o] [--emit-header out.h] [--target <triple>] [-O0|-O2] [--key-file <path> | --allow-unkeyed]`
    - MCP `--stdio` JSON-RPC 2.0 server (`telos --stdio [--key-file <path> | --allow-unkeyed]`):
      - Bounded `1 MiB` (`1048576` bytes) line framing; stdout JSON-RPC only; stderr logs only.
      - Methods: `initialize`, `notifications/initialized`, `resources/list`, `resources/read` (`telos://schema`, `telos://sexpr-grammar`), `tools/list`, `tools/call` (`telos_get_schema`, `telos_convert_format`, `telos_verify`, `telos_patch_and_verify`, `telos_run_jit`, `telos_build_native`, `telos_inspect_graph`).

- [ ] **Step 1: Add `telos` and `test_telos_e2e` to `/home/darkfell/dev/project_telos/CMakeLists.txt`**

```cmake
add_executable(telos src/cli/main.cpp)
target_link_libraries(telos PRIVATE telos_llvm)
target_compile_options(telos PRIVATE -Wall -Wextra)

add_executable(test_telos_e2e tests/test_telos_e2e.cpp)
target_link_libraries(test_telos_e2e PRIVATE telos_llvm)
target_compile_definitions(test_telos_e2e PRIVATE TELOS_CLI_PATH="$<TARGET_FILE:telos>")
add_test(NAME test_telos_e2e COMMAND test_telos_e2e)
```

- [ ] **Step 2: Write failing end-to-end test `/home/darkfell/dev/project_telos/tests/test_telos_e2e.cpp`**

Test cases (all spawning `TELOS_CLI_PATH` via `fork`/`execv` + pipes):
1. `test_cli_schema_and_fmt`: runs `telos schema --format json-schema`, `telos schema --format sexpr-spec`, and `telos fmt` S-expr → JSON → S-expr round-trip.
2. `test_cli_verify_repair_exit_codes`:
   - Broken module (calling `"extern:put"` in a `pure` function) exits with code `2` and JSON diagnostics containing `"UnknownCallee"` / `"extern:puts"`.
   - Fixed `Hello, World!` with `--allow-unkeyed --out hello.l3b` exits `0` and writes a valid sealed bundle; keyed verify without key fails closed with exit `1`, keyed verify with `--key-file` exits `0`.
3. `test_cli_run_and_build_hello_world`:
   - `telos run --input hello.telos` prints `"Hello, World!\n"` and exits `0`.
   - `telos build --input hello.l3b --allow-unkeyed -O2 --out ./hello_bin --emit-ir hello.ll --emit-obj hello.o --emit-header hello.h` exits `0`, and executing `./hello_bin` outputs `"Hello, World!\n"`.
4. `test_mcp_stdio_agent_self_repair_loop`:
   - Launches persistent `telos --stdio --allow-unkeyed` child process over stdin/stdout pipes.
   - Sends `initialize` → `resources/list` → `resources/read` (`telos://schema`, `telos://sexpr-grammar`) → `tools/list` (verifies all 7 tools present).
   - Calls `telos_verify` with broken S-expr (`extern:put`, missing `ffi io`) → asserts `isError: false` structured JSON result with `ok: false` and `candidates` containing `"extern:puts"`.
   - Calls `telos_verify` with repaired S-expr → asserts `ok: true` and non-empty `bundle_id`.
   - Calls `telos_inspect_graph` → asserts `graph_nodes > 0`, `uninit_warnings == 0`, `dead_branches == 0`.
   - Calls `telos_patch_and_verify` adding an exported `telos_add` function → asserts `ok: true` + `blast_radius`.
   - Calls `telos_run_jit` and `telos_build_native` → executes built binary and asserts exact `"Hello, World!\n"` output!
   - Sends >1 MiB oversized line → asserts clean JSON-RPC `-32600` error without crashing.

- [ ] **Step 3: Run build to confirm TDD red state**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target telos test_telos_e2e
```
Expected: FAIL (missing `src/cli/main.cpp`).

- [ ] **Step 4: Implement `/home/darkfell/dev/project_telos/src/cli/main.cpp`**

Implement:
- Keyed sealer loader (`--key-file` or `TELOS_HMAC_KEY` env var → `HmacSha256Sealer`; `--allow-unkeyed` → `Sha256IntegritySealer`; fail closed if neither is supplied when sealing/unpacking bundles!).
- Input loader supporting raw JSON, raw S-expr, or sealed `.l3b` bundle (auto-detected by `.l3b` extension or Lite3 bundle unpacking via `unpack_verified_bundle` with `UnpackOptions{.require_keyed_seal = sealer->is_keyed(), .allow_verified_only = true}`).
- All 6 CLI subcommands (`schema`, `fmt`, `verify`, `patch`, `run`, `build`).
- Persistent MCP `--stdio` JSON-RPC 2.0 loop:
  - Bounded `1 MiB` (`1048576` bytes) line reader.
  - Strictly writes JSON-RPC responses to `stdout` (redirecting `stdout` to a temp pipe during `telos_run_jit` so JIT-printed `"Hello, World!\n"` is captured into the JSON-RPC response's `"stdout"` field and NEVER corrupts the MCP stdio JSON-RPC stream!).
  - Supports all 2 resources and 7 tools.

- [ ] **Step 5: Write `/home/darkfell/dev/project_telos/README.md`**

Document:
- Operating thesis & architecture diagram
- Acronyms expanded on first use (AST, IR, CFG, DFG, SDG, IFDS, SMT, Z3, ORC JIT, AOT, ELF, MCP, CLI)
- Build & test instructions (including `project_insight` Milestone 0 + `project_telos` Milestone 1)
- Canonical `Hello, World!` S-expr & JSON examples
- CLI & MCP `--stdio` quickstart
- Clang-18 vs. Telos Bit-for-Bit Parity Gate verification instructions & results
- Roadmap (Milestones 0–4).

- [ ] **Step 6: Full Clean Verification Across Both Repositories**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure && \
/home/darkfell/dev/project_telos/build/test_telos_llvm && \
/home/darkfell/dev/project_insight/build/insight_tests
```
Expected:
- `project_telos`: 4/4 CTest suites pass (`test_telos_ir`, `test_telos_verify`, `test_telos_llvm` including `test_clang_vs_telos_parity`, `test_telos_e2e`).
- `project_insight`: `All tests passed (6901 assertions in 478 test cases)`.

- [ ] **Step 7: Commit & push Task 6**

```bash
cd /home/darkfell/dev/project_telos && \
git add CMakeLists.txt src/cli/main.cpp tests/test_telos_e2e.cpp README.md && \
git commit -m "feat(telos): add telos CLI, --stdio MCP server, end-to-end tests, and README" && \
git push origin main
```

---

## Self-Review Checklist

1. **Spec Coverage**:
   - Milestone 0 (`INSIGHT_ANALYSIS_ONLY`, `insight_graph`, `insight_analysis`, backward-compatible `insight_core`): Task 1.
   - `TelosIR` v0.1 (`TelosType`, `EffectBits`, `LegacyOrigin`, `ExternFuncDecl`, `FuncDecl`, `Stmt`, `Expr`, `TelosPatch`) + Lite3/JSON & S-expr bijective codecs + `kMaxIrDepth`: Task 2.
   - `TelosTypeChecker` (types, scope, definite-return, static div-by-0, transitive effects, edit-distance `RepairDiagnostic`s): Task 3.
   - `GraphLowerer` (`InsightGraph` CFG+DFG), `UninitializedVariableProblem`, `SMTPathVerifier` (Z3 dead branches), `GraphStatsAnalyzer`, speculative `apply_and_verify_patch` with `SDGSlicer` blast radius & O(1) rename, `telos.ir.v1` `dendron_synth` profile: Task 4.
   - Executable LLVM 18 backend (type-enforced `VerifiedTelosModule` barrier, ORC `LLJIT`, AOT `.o`/ELF via `fork`/`execv`, C ABI `.h` header) + mandatory 3-Layer Clang-18 vs. Telos Bit-for-Bit Parity Gate: Task 5.
   - `telos` CLI (6 subcommands) + `--stdio` MCP JSON-RPC 2.0 server (1 MiB framing, stdout capture during JIT, 2 resources, 7 tools) + E2E tests + README: Task 6.
2. **Placeholder Scan**: Zero `TODO`, `TBD`, or vague instructions.
3. **Type Consistency**: Every class/struct/function (`TelosModule`, `TelosPatch`, `TelosTypeChecker`, `LoweredGraph`, `VerifiedTelosModule`, `TelosVerifier`, `TelosLlvmBackend`, `register_telos_synth_profile`) matches across all tasks.
