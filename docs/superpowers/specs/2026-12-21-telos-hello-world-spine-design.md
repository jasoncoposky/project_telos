# Project Telos — Milestone 0 & Milestone 1 Design Specification
## Zero-Human-Review AST-to-LLVM Synthesis Compiler (`Hello, World!` Spine)

**Date**: 2026-12-21  
**Status**: Proposed (Ready for Review)  
**Repositories**: `project_insight` (Milestone 0: non-breaking library factoring), `project_telos` (Milestone 1: `TelosIR` v0.1 → `InsightGraph` CFG+DFG → `insight_analysis` + Z3 → LLVM 18 JIT/AOT + Clang-18 Bit-for-Bit Parity Gate).

---

## 1. Vision, Operating Thesis & Incremental Ladder

### 1.1 Operating Thesis
Traditional text-based programming languages force AI agents and humans to collaborate through flat UTF-8 text files—creating syntax toil, merge conflicts, fragile line-based diffs, and a **human code-review bottleneck** that caps agentic engineering velocity.

**Project Telos** replaces text source files with a **proof-carrying, AST-and-Graph-native compilation pipeline**:
- **Humans and AI collaborate on Intent & Contracts** (types, effects, preconditions/postconditions, invariants, typestate protocols, security/taint rules).
- **Implementation is synthesized directly as a structured, typed AST (`TelosModule`)** and lowered deterministically into `project_insight`'s **coupled Control Flow Graph + Data Flow Graph (`InsightGraph`)** for whole-program mathematical verification (IFDS dataflow, Z3 SMT proofs, SDG blast-radius containment, and—in Milestones 2–3—path-complete & semantic-mutation-verified tests).
- **Only verified modules reach LLVM 18**, which lowers them straight to native machine code for any target (`X86`, `AArch64`, `ARM`, `RISCV`, `WebAssembly`, etc.)—with **zero C/C++ text source files in the loop**.
- **Every code change (feature or refactoring) is a transactional speculative `TelosPatch`**, analyzed by `insight_analysis` and Z3 *before* commit, never after.

### 1.2 Incremental Milestone Ladder
- **Milestone 0 (`project_insight`)**: Factor monolithic `insight_core` into composable CMake targets (`insight_graph`, `insight_analysis` — zero Clang/LLVM/L3KVG dependencies!) while keeping `insight_core` 100% backward-compatible.
- **Milestone 1 (`project_telos` v0.1 — *This Spec*)**: Prove the entire end-to-end spine with **`Hello, World!`** (`TelosModule` JSON / S-expr / Lite3 → Type & Effect Checker → `InsightGraph` CFG+DFG → `insight_analysis` + Z3 Pre-Commit Gate → LLVM 18 ORC JIT & Native AOT ELF binary + C ABI `.h` header + `telos` CLI & `--stdio` MCP server), gated by a mandatory **3-Layer Clang-18 vs. Telos Bit-for-Bit Parity Gate**.
- **Milestone 2 (`project_telos` v0.2 — Future)**: First-class Z3 `requires`/`ensures` contract proofs, `while` loops with `invariant`/`decreases`, test-to-contract soundness ($T \models S$), and Z3 CFG path-completeness test synthesis.
- **Milestone 3 (`project_telos` v0.3 — Future)**: Algebraic `struct`/`enum`/`result<T,E>`, bounds-tracked `slice<T>`, `own`/`ref`/`mut_ref`, `insight_analysis` IFDS Taint + Typestate enforcement, and semantic AST mutation with `SpecAmbiguity` escalation.
- **Milestone 4 (`project_telos` v0.4 — Future)**: Persistent content-addressed `l3kvg` multi-module workspace, graph-native refactoring (`extract_function`, `inline_function`, `dead_code_elimination`, `modref_cluster`), `with_lock` concurrency proofs (`ConcurrencyAnalyzer`), and the `project_insight` Clang `EmitLLVMOnlyAction` legacy C/C++ → Telos strangler-fig bridge (e.g., migrating `lite3-cpp`).

### 1.3 Explicit Non-Goals for Milestone 1
- **No Clang dependency inside `project_telos`**: `project_telos` links only `dendron_synth`/`dendron_synth_z3`, `insight_graph`/`insight_analysis`, and LLVM 18.
- **No `struct`/`slice`/loops/concurrency yet in v0.1**: keep `TelosIR` v0.1 minimal and airtight so the `Hello, World!` spine, CFG+DFG verification barrier, speculative patching, and Clang-18 bit-for-bit parity gate are rock-solid first.
- **No modifications to `project_insight`'s 13 pre-existing uncommitted files**: Milestone 0 touches ONLY `project_insight/CMakeLists.txt` (selectively staged, leaving pre-existing user hunks untouched).

---

## 2. Architecture Overview

```mermaid
flowchart TB
    AGENT["AI Agent / Human<br/>(JSON-Schema AST or Bijective S-Expr)"]

    subgraph Telos["project_telos (Zero Clang Dependency)"]
        IR["telos_ir<br/>• TelosModule, TypeTable, EffectSet, TelosPatch<br/>• Canonical Lite3/JSON + Bijective S-Expr Codecs<br/>• TelosTypeChecker (Types, Scope, Definite-Return, Transitive Effects)"]
        VER["telos_verify<br/>• GraphLowerer: TelosModule → insight::InsightGraph (CFG+DFG)<br/>• Pre-Commit Barrier: IFDS Uninit + Z3 SMTPathVerifier + GraphStats + SDGSlicer<br/>• Speculative apply_and_verify_patch() (Zero-Regression Diff)<br/>• dendron_synth CustomEnvelope Profile ('telos.ir.v1') + Sealed Bundle"]
        LLVM["telos_llvm (LLVM 18.1.3)<br/>• Accepts ONLY VerifiedTelosModule<br/>• Exact LLVM 18 IR + !telos.node_id metadata + O0/O2 PassBuilder<br/>• In-Process ORC LLJIT · AOT Native .o / ELF Binary · C ABI .h Header"]
        CLI["telos CLI & --stdio MCP JSON-RPC 2.0 Server"]

        IR --> VER --> LLVM --> CLI
    end

    subgraph Deps["Shared Ecosystem Libraries"]
        DENDRON["project_dendron<br/>dendron_synth + dendron_synth_z3 + dendron_smt_z3"]
        INSIGHT["project_insight (INSIGHT_ANALYSIS_ONLY=ON)<br/>insight_graph + insight_analysis (Zero Clang/LLVM/L3KVG)"]
        LLVM18["LLVM 18.1.3<br/>Core · Support · Target · Native · OrcJIT · Passes"]
    end

    AGENT <--> CLI
    DENDRON --> IR
    DENDRON --> VER
    INSIGHT --> VER
    LLVM18 --> LLVM
```

---

## 3. Milestone 0: `project_insight` Non-Breaking Library Factoring

### 3.1 Dependency Verification (Confirmed Ground Truth)
Direct inspection confirmed that `include/insight/graph/*`, `src/graph/*`, `include/insight/analysis/*`, and all 18 files in `src/analysis/*.cpp` have **zero `#include`s of Clang, LLVM, L3KVG, `frontend/`, `storage/`, `cli/`, `mcp/`, or `refactor/`**.

### 3.2 CMake Target Split (`project_insight/CMakeLists.txt`)
- Add `option(INSIGHT_ANALYSIS_ONLY "Build only insight_graph and insight_analysis libraries (no Clang/LLVM/L3KVG)" OFF)`.
- Guard `project_dendron` inclusion with `if(NOT TARGET dendron_core)` so parent projects (`project_telos`) share one `project_dendron` build cleanly.
- Define **`insight_graph`** (`STATIC`):
  - Sources: `src/graph/graph.cpp`, `src/graph/edge.cpp`.
  - Dependencies: C++20 STL only (`PUBLIC` include `${CMAKE_CURRENT_SOURCE_DIR}/include`).
- Define **`insight_analysis`** (`STATIC`):
  - Sources: all 18 `src/analysis/*.cpp` files (`modref_cluster`, `provenance`, `slicer`, `sdg_slicer`, `icfg`, `taint_analysis`, `uninit_analysis`, `lcp_analysis`, `typestate_analysis`, `smt_path_verifier`, `concurrency_analyzer`, `alias_analysis`, `context_sensitive_alias`, `memory_ssa`, `svfg`, `control_dependence`, `alias_dataflow`, `graph_stats`).
  - Links `PUBLIC insight_graph dendron_smt_z3` (+ `nlohmann_json::nlohmann_json` if referenced by any analysis TU).
- When `INSIGHT_ANALYSIS_ONLY=ON`: skip `find_package(Clang)`, `find_package(LLVM)`, `L3KVG`, `Catch2`, `insight_core`, `insight`, and `insight_tests` completely!
- When `INSIGHT_ANALYSIS_ONLY=OFF` (default): `insight_core` removes the 20 graph/analysis sources from its direct list and links `PUBLIC insight_graph insight_analysis`, preserving 100% API/ABI compatibility for `insight` and `insight_tests`.

---

## 4. Milestone 1: `TelosIR` v0.1 Canonical Schema & Dual Codecs

### 4.1 Core Data Model (`include/telos/ir.hpp`)
- **Primitive Types (`TelosType`)**: `Void`, `Bool`, `I32`, `I64`, `U8`, `StrZ` (immutable null-terminated UTF-8 C string pointer `const char*`). Extensible `TypeKind` enum reserves slots for Milestone 3 `Struct`, `Enum`, `Slice`, `Own`, `Ref`, `MutRef`, `Handle`.
- **Effect Capabilities (`EffectBits`, `uint32_t` bitmask)**:
  - `Pure = 0`, `ReadMem = 1 << 0`, `WriteMem = 1 << 1`, `Alloc = 1 << 2`, `Lock = 1 << 3`, `Io = 1 << 4`, `Ffi = 1 << 5`.
- **Optional Provenance (`LegacyOrigin`)**: `{ repo, usr, legacy_symbol }` — Day-1 hook for future `project_insight` C/C++ → Telos strangler-fig lifting & differential equivalence.
- **Declarations**:
  - `ExternFuncDecl`: `{ id, c_name, params: [{name, type}], ret_type, effects }`
  - `FuncDecl`: `{ id, name, export_c, params: [{name, type}], ret_type, effects, origin?, requires_exprs[], ensures_exprs[], body: std::vector<Stmt> }`
- **Structured Statements (`Stmt`)**:
  - `Let { name, type, init: optional<Expr> }` (NOTE: allowing optional `init` enables explicit uninitialized-variable testing through `insight_analysis`'s `UninitializedVariableProblem`!)
  - `Assign { name, value: Expr }`
  - `If { cond: Expr, then_body: vector<Stmt>, else_body: vector<Stmt> }`
  - `Return { value: optional<Expr> }`
  - `ExprStmt { expr: Expr }`
- **Typed Expressions (`Expr`)**:
  - `LitBool { value }`, `LitI32 { value }`, `LitI64 { value }`, `LitStrZ { value }`
  - `Var { name }`
  - `Unary { op: Neg | Not, operand }`
  - `Binary { op: Add | Sub | Mul | Div | Eq | Neq | Lt | Lte | Gt | Gte | And | Or, lhs, rhs }`
  - `Call { callee_id, args: vector<Expr> }` (strictly resolves by stable `symbol_id` against `externs` or `functions`!)

### 4.2 Dual Lossless Wire Representation (`include/telos/codec.hpp`)
1. **Canonical Lite3 / JSON Codec (`src/ir/codec_lite3.cpp`)**:
   - Encodes/decodes `TelosModule` directly to/from `lite3cpp::Buffer` and RFC 8259 JSON (`ir_version: 1`, deterministic key ordering, strict field/type validation, bounded nesting depth `kMaxIrDepth = 128`).
2. **Lossless Bijective S-Expression Codec (`src/ir/codec_sexpr.cpp`)**:
   - ~150 LOC recursive-descent reader & canonical pretty-printer with zero precedence ambiguity and ~60% fewer LLM tokens than JSON.
   - Auto-detects format in `decode_telos_auto(std::string_view)`: leading `(` → S-expr, leading `{` → JSON.
   - **Bijection Invariant**: `decode_sexpr(encode_sexpr(mod)) == mod` and `decode_json(encode_json(mod)) == mod` and `decode_lite3(encode_lite3(mod)) == mod` for every valid `TelosModule`.

**Canonical `Hello, World!` Module (S-Expression):**
```lisp
(module "hello"
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:main" (name "main") (export_c true) (params) (ret i32) (effects ffi io)
    (body
      (expr (call "extern:puts" (str_z "Hello, World!")))
      (ret (i32 0)))))
```

---

## 5. Verification, Graph Lowering & LLVM 18 Codegen Spine

### 5.1 Stage 1 — `TelosTypeChecker` (`src/ir/typecheck.cpp`)
- Checks unique `symbol_id`s across `externs` and `functions`, unique `c_name`s / `export_c` symbol names, valid parameter/variable scoping, exact argument count & type matching, boolean `If` conditions, definite return on every control-flow path of non-`Void` functions, static divide-by-zero rejection on literal `0`, and **transitive effect containment** (`callee.effects ⊆ caller.effects`).
- Returns structured `dendron::synth::RepairDiagnostic`s with exact JSONPath (e.g., `$.functions[0].body[0].expr`), `expected`/`actual`, and top-5 edit-distance `candidates` via `dendron::synth::rank_candidates(...)`.

### 5.2 Stage 2 — Deterministic `TelosModule → InsightGraph` Lowerer (`src/verify/graph_lower.cpp`)
- Builds a clean `insight::InsightGraph` with zero Clang:
  - `SymbolKind::Function` for every `FuncDecl` and `ExternFuncDecl` (`telos.symbol_id`, `telos.effects`, `telos.export_c`).
  - `ControlKind::FunctionEntry`, `BasicBlock`, `Branch` (with `condition` attribute formatted for `SMTPathVerifier::parse_condition_ast`!), `FunctionExit` linked by `EdgeKind::CFG_NEXT`, `BRANCH_TRUE`, `BRANCH_FALSE`.
  - `DataKind::Parameter`, `Variable`, `Constant`, `Expression`, `CallSite` linked by `EdgeKind::DATA_FLOW`, `DEF_USE`, `INVOKE_CALL`, `PARAM_BINDING`, `RET_FLOW` (recording `Variable` def vs. use nodes accurately so `UninitializedVariableProblem` tracks uninitialized `Let` without `init` across branches!).
  - Maintains `std::unordered_map<insight::NodeId, std::string> node_id_to_json_path` and `std::unordered_map<std::string, insight::NodeId> symbol_id_to_node_id`.

### 5.3 Stage 3 — Pre-Commit Verification Barrier & Speculative Patching (`src/verify/verifier.cpp`)
- Runs on the lowered `InsightGraph` **before** codegen or commit:
  1. **`insight::InterproceduralCFG` + `insight::UninitializedVariableProblem` + `IFDSSolver<UninitFact>`**: any warning maps via `node_id_to_json_path` to a blocking `RepairDiagnostic(stage=Validate, code="UninitializedUse")`.
  2. **`insight::SMTPathVerifier` (Z3)**: verifies every `Branch`'s `then` and `else` paths are feasible; any statically infeasible branch (`PathFeasibility::Infeasible`, e.g., `if (x > 5 && x < 2)`) emits a `RepairDiagnostic(stage=FormalProof, code="DeadBranch")` (blocking when `strict_dead_branches = true`).
  3. **`insight::GraphStatsAnalyzer`**: computes `GraphMetricsReport` (`total_nodes`, `total_edges`, `unreferenced_symbols` excluding `"main"` and `export_c == true` symbols; blocking dead internal functions when `strict_dead_code = true`).
- **Speculative Staged Patch (`apply_and_verify_patch(base, patch, opts)`)**:
  - `TelosPatch`: `{ upsert_externs[], upsert_functions[], remove_symbol_ids[], rename_symbols[{id, new_name}] }`.
  - Applies `patch` to a staged copy of `base` (`base` is never mutated), computes semantic diff (`added`/`modified`/`removed`/`renamed` `symbol_id`s), lowers both graphs, computes exact forward/backward **`insight::SDGSlicer`** blast radius from modified symbols, runs all verification gates, and fails closed if any gate fails or introduces regressions vs. `base`.
- Only passing modules receive a **`VerifiedTelosModule`** (holding `TelosModule`, `insight::InsightGraph`, `TelosVerificationReport`, and `dendron::synth::VerificationCertificate`).

### 5.4 Stage 4 — Executable LLVM 18 Backend (`src/codegen/llvm_codegen.cpp`)
- **Type-enforced barrier**: Every codegen entrypoint takes `const VerifiedTelosModule&`.
- **LLVM 18 IR Emission**:
  - Initializes native/requested `llvm::TargetMachine` (`Reloc::PIC_`, `CodeModel::Small`), sets exact module `TargetTriple` and `DataLayout`.
  - Emits `extern "C"` declarations (matching Clang's ABI attributes for `puts`, etc.), `dso_local` function definitions with exact linkage (`ExternalLinkage` when `export_c == true` or `name == "main"`, `InternalLinkage` otherwise), `private unnamed_addr constant` null-terminated globals for `LitStrZ`, and `!telos.node_id` instruction metadata.
  - Validates every generated module with `llvm::verifyModule(*mod, &err_stream)` (fail-closed!).
  - Runs LLVM 18 `PassBuilder` optimization pipeline (`O0` or `O2` via `OptimizationLevel::O0` / `OptimizationLevel::O2`).
- **Outputs**:
  1. **In-Process ORC JIT (`llvm::orc::LLJITBuilder`)**: registers host process symbols (`DynamicLibrarySearchGenerator::GetForCurrentProcess`), loads `ThreadSafeModule`, looks up entry symbol (e.g., `"main"` or any exported function), and executes natively in-process.
  2. **AOT Native Object (`.o`) & Executable ELF Binary**: emits `.o` via `TargetMachine::addPassesToEmitFile(CGFT_ObjectFile / CodeGenFileType::ObjectFile)` and links cleanly via system `cc` (zero shell injection: `fork`/`execv` with explicit argv) to produce a standalone native executable (`./hello`).
  3. **Auto-Generated C ABI Header (`.h`)**: emits `#pragma once`, `<stdint.h>`, `<stdbool.h>`, `#ifdef __cplusplus extern "C" { #endif`, and exact C prototypes for every `export_c == true` function (excluding `main`).

---

## 6. `dendron_synth` Profile, `telos` CLI & `--stdio` MCP Server

### 6.1 `dendron_synth` Profile (`telos.ir.v1`)
- Registered in `src/verify/synth_profile.cpp` as `ArtifactKind::CustomEnvelope` (`TrustTier::StateMutating`, `auto_approve_verified = false`):
  - `custom_schema_builder`: emits Draft-2020-12 JSON Schema for `TelosModule`.
  - `custom_envelope_codec`: decodes JSON / S-expr / Lite3 `TelosModule`, runs `verify_module(...)`, encodes canonical `TelosModule` Lite3 into `ExecutableBundle::payload_lite3`.
  - Sealed with `dendron::synth::HmacSha256Sealer` (keyed by default via `--key-file` / `TELOS_HMAC_KEY`) or explicit `--allow-unkeyed` (`"keyed": false`).

### 6.2 `telos` CLI & `--stdio` MCP JSON-RPC 2.0 Server (`src/cli/main.cpp`)
- **CLI Subcommands**:
  - `telos schema [--format json-schema|sexpr-spec]`
  - `telos fmt --input <file|-> --to json|sexpr|lite3 [--out <file>]`
  - `telos verify --input <file|-> --author <id> [--out bundle.l3b]` (exit `0` verified, `2` repairable diagnostics, `1` usage/IO/sealer error)
  - `telos patch --base <file> --patch <file> [--out <file>]`
  - `telos run --input <file|bundle.l3b> [--fn main]` (executes via LLVM 18 ORC JIT)
  - `telos build --input <file|bundle.l3b> --out <bin> [--emit-ir out.ll] [--emit-obj out.o] [--emit-header out.h] [--target <triple>] [-O0|-O2]`
- **MCP `--stdio` JSON-RPC 2.0 Server (`telos --stdio [--key-file <path> | --allow-unkeyed]`)**:
  - Bounded 1 MiB line framing, stdout JSON-RPC only, stderr diagnostics only.
  - Resources: `telos://schema`, `telos://sexpr-grammar`
  - Tools: `telos_get_schema`, `telos_convert_format`, `telos_verify`, `telos_patch_and_verify`, `telos_run_jit`, `telos_build_native`, `telos_inspect_graph`.

---

## 7. Mandatory Gating Verification Step: Clang-18 vs. Telos Bit-for-Bit Parity Gate

As the **first Milestone 1 end-to-end verification gate (`test_clang_vs_telos_parity`)**, we build two `Hello, World!` programs side-by-side:
1. **Baseline (C++ compiled with `clang-18`)**:
   ```cpp
   extern "C" int puts(const char*);
   int main() { puts("Hello, World!"); return 0; }
   ```
   Compiled with `clang-18 -O2 -fPIC -fno-exceptions -fno-rtti -fno-asynchronous-unwind-tables -c hello_clang.cpp -o hello_clang.o` and linked via `cc hello_clang.o -o hello_clang`.
2. **Candidate (Pure `TelosIR` Graph compiled with `telos`)**:
   Pure `TelosModule` S-expr/JSON (zero C/C++ source files) verified through `TelosTypeChecker` + `InsightGraph` + `insight_analysis` + Z3, compiled via `telos build -O2 --emit-obj hello_telos.o --emit-ir hello_telos.ll --out hello_telos`.

**Three Mandatory Assertions:**
1. **Runtime Bit-for-Bit Parity**: Executing `./hello_clang` and `./hello_telos` produces byte-for-byte identical `stdout` (`"Hello, World!\n"`, 14 bytes), empty `stderr`, and exit status `0`.
2. **Machine-Code (`.text`) & Read-Only Data (`.rodata`) Bit-for-Bit Parity**: Extracting `.text` and `.rodata.str1.1` (via `objcopy -O binary`) from `hello_clang.o` and `hello_telos.o` produces **100% bit-for-bit identical machine instruction bytes and string constant bytes (`SHA-256(.text_telos) == SHA-256(.text_clang)` and `SHA-256(.rodata_telos) == SHA-256(.rodata_clang)`)**!
3. **Zero-Human-Review Proof Advantage**: The Telos compilation simultaneously produces a verified `InsightGraph` report (`0` uninit warnings, `0` infeasible branches, `0` dead functions) and a sealed `ExecutableBundle`—proving zero codegen penalty alongside automated whole-program verification.

---

## 8. Complete Verification Plan

1. **Milestone 0 (`project_insight`)**:
   - Build `project_insight` normally (`INSIGHT_ANALYSIS_ONLY=OFF`) → run `insight_tests` (zero regressions; confirm all 13 pre-existing uncommitted files remain untouched).
   - Build standalone `-DINSIGHT_ANALYSIS_ONLY=ON` in a separate build directory → verify `insight_graph` and `insight_analysis` build cleanly with zero Clang/LLVM/L3KVG dependency.
2. **Milestone 1 (`project_telos`)**:
   - **`test_telos_ir`**: bijective JSON ↔ Lite3 ↔ S-expr round-trips; `TelosTypeChecker` error matrix (`pure` calling `ffi io`, missing return, unknown callee edit-distance candidate `"extern:put" → "extern:puts"`, type mismatch, literal div-by-zero).
   - **`test_telos_verify`**: `TelosIR → InsightGraph` lowering; `UninitializedVariableProblem` catching uninitialized `Let` read; `SMTPathVerifier` catching contradictory dead branch (`x > 5 && x < 2`); `GraphStatsAnalyzer` dead internal function detection; `apply_and_verify_patch` rollback on broken patch + blast-radius & O(1) `rename_symbol` on valid patch; `telos.ir.v1` `dendron_synth` sealed bundle round-trip.
   - **`test_telos_llvm`**: `llvm::verifyModule`, ORC JIT execution of `Hello, World!` + arithmetic/branching functions, AOT native `./hello` execution, `export_c: true` `.o` + generated `.h` linked with a C harness, and the **3-Layer Clang-18 vs. Telos Bit-for-Bit Parity Gate (`test_clang_vs_telos_parity`)**.
   - **`test_telos_e2e`**: `telos` CLI subcommands + persistent `telos --stdio` MCP session demonstrating agent synthesis → `RepairDiagnostic` self-repair → ORC JIT run → native `./hello` build.
