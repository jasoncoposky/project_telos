# Project Telos — Milestone 5a (`v0.5.0`) Design Specification
## Multi-Module `TelosIR` v0.5, Persistent `l3kvg` Workspace & Incremental Proof/Object Cache (`telos_workspace`), Graph-Native Transactional Refactoring (`telos_refactor`), and Portable Antigravity SDLC Plugin

**Date**: 2026-12-22  
**Status**: Proposed (Ready for Review)  
**Repository**: `project_telos` (zero Clang dependency; zero LLVM and zero `l3kvg` in `telos_ir`/`telos_verify`/`telos_refactor`; consumes prebuilt `l3kvg_engine`, `project_insight` `INSIGHT_ANALYSIS_ONLY=ON`, `project_dendron`, Z3, and LLVM 18.1.3)

---

## 1. Goal & Scope

Milestone 4 (`v0.4.0`) completed the single-module verified systems & concurrency compiler (`u32`/`u64`/`f32`/`f64`, bitwise/`cast`, `mut_slice<T>`/`box<T>`/`buf<T>` LIFO RAII, `GlobalDecl`, `mutex<T>`/`atomic<T>`/`thread_handle<R>`, inline LLVM 18 atomics, zero-malloc `pthread` trampolines, Stage 3c `ConcurrencyAnalyzer`).

**Milestone 5** is cleanly split into two focused milestones:
- **Milestone 5a (`v0.5.0`, this specification)**: Multi-module workspaces, persistent `l3kvg` graph/proof/object caching, graph-native transactional refactoring, warm MCP workspace tools, and the portable Antigravity Telos SDLC Plugin.
- **Milestone 5b (next spec)**: `project_insight` Clang/LLVM-IR migration bridge extensions (`insight_extract_abi_layout`, `insight_plan_migration_order`, `insight_lift_to_telos_ir`, `insight_emit_strangler_shim`), `telos-cpp-migration` plugin skill, and the first real-world strangler-fig legacy C++ migration on a dedicated `telos` branch of `lite3-cpp`.

### Milestone 5a Deliverables
0. **Opening Milestone 4 Review Housekeeping (Task 0)**:
   - Split monolithic `src/codegen/llvm_codegen.cpp` cleanly into `src/codegen/llvm_abi.cpp`, `src/codegen/llvm_lower.cpp`, and `src/codegen/llvm_driver.cpp` (with private `src/codegen/llvm_codegen_internal.hpp`).
   - Fix `lower_const_init_ssa` short-circuit `&&`/`||` evaluation for constant `GlobalDecl` initializers.
   - Seed `GlobalDecl` changes into `SDGSlicer` blast-radius calculation in `apply_and_verify_patch`.
   - Unify Z3 expression-eval helpers and canonical S-expr snippet formatting in `mutator.cpp`; tighten `on_verified_report` doc comment in `synth_profile.hpp`, clean up minor comment/unused-setup items in `graph_lower.cpp` and `test_telos_concurrency.cpp`.
1. **Additive `TelosIR` v0.5 (`ir_version: 1 | 2 | 3 | 4 | 5`) & Modular Multi-Module Verification (`telos_ir`, `telos_verify`)**:
   - `Visibility { Private, Public }` on `StructDecl`, `EnumDecl`, `GlobalDecl`, and `FuncDecl`.
   - `ImportDecl { std::string module_name; std::string alias; std::vector<std::string> symbols; }` on `TelosModule` + `TelosPatch::{upsert_imports, remove_import_modules}`.
   - Cross-module qualified references (`"<alias>::fn:foo"`, `"<alias>::g:mtx"`, `"<alias>::MyStruct"`), resolved against an immutable `ImportedSymbolTable` with strict `VisibilityViolation` and `CircularModuleImport` checks.
   - Modular Z3 contract proofs (`TelosVcProver` uses imported `requires`/`ensures` without re-proving callee bodies), cross-module `TelosTypeChecker` & `TelosBorrowChecker` checks (`effects`, `taint_role`, `typestate_op`, `Send`/`Sync`), and deterministic module-namespaced whole-workspace `InsightGraph` stitching (`SDGSlicer`, IFDS Uninit/Taint, IDE Typestate, Stage 3c `ConcurrencyAnalyzer`, `GraphStatsAnalyzer`).
   - Incremental per-module LLVM 18 `.o` lowering (`telos_llvm`) with deterministic internal symbol prefixing (`__telos_m_<mod>_<name>`), external declarations carrying proven LLVM attributes across module boundaries, and native linking into an ELF executable (`-pthread`) or static library `.a` + unified C11/C++20 `.h` header.
2. **Persistent `l3kvg` Workspace Engine (`telos_workspace` — Zero LLVM, Zero Clang)**:
   - Clean separation between **Git-committed formal source of truth** (`telos.workspace.json` + one canonical `.telos`/`.telos.json` file per module) and **git-ignored local derived store** (`.telos_ws/` backed by `l3kvg::Engine` behind an `IWorkspaceStore` interface).
   - Content-addressed SHA-256 `interface_sha256` per module (only `Public` API + contracts + effects), fail-closed per-function Z3 proof cache (`proof:<key>`), incremental `.o` object cache (`.telos_ws/obj/<key>.o`), persisted whole-workspace `InsightGraph` nodes/edges + symbol usage index, and transactional multi-module `WorkspacePatch` with `SDGSlicer` blast radius and atomic commit/rollback.
3. **Graph-Native Transactional Refactoring (`telos_refactor` — Zero LLVM, Zero Clang, Zero `l3kvg`)**:
   - Six verification-gated operations producing atomic `WorkspacePatch`es (with `dry_run` preview): `rename_symbol` (cross-module), `move_symbol` (cross-module), `extract_function`, `inline_function`, `dead_code_elimination` (workspace-wide), and advisory `modref_cluster` (via `insight::ModRefClusterer`).
4. **CLI `telos ws`, Warm 15-Tool `--stdio` MCP Server & Portable Antigravity Plugin (`plugin/telos/`)**:
   - `telos ws <init|sync|status|verify|build|test|patch|refactor>` CLI subcommand group.
   - Five new MCP tools (`telos_ws_status`, `telos_ws_verify`, `telos_ws_patch`, `telos_ws_build`, `telos_ws_refactor`) with warm in-process `TelosWorkspace` caching inside the persistent `--stdio` MCP server.
   - Portable Antigravity plugin at `project_telos/plugin/telos/` (`plugin.json`, `mcp_config.json`, `rules/AGENTS.md`, `skills/telos-{spec-first,repair-loop,completeness-gate,workspace-refactor}/SKILL.md`, plus `plugin/install.sh` for symlinking into `~/.gemini/config/plugins/telos`).

### Explicit Non-Goals for Milestone 5a
- **No Clang dependency inside `project_telos`**, **no LLVM inside `telos_ir`/`telos_verify`/`telos_refactor`/`telos_workspace`**, **no `l3kvg` inside `telos_ir`/`telos_verify`/`telos_refactor`**, and **zero modifications to `project_insight`, `project_dendron`, or `l3kvg`**.
- **No `project_insight` Clang migration tools or `lite3-cpp` `telos` branch yet** — deferred cleanly to Milestone 5b.
- **No background `telosd` daemon** — persistent `--stdio` MCP server holds `l3kvg::Engine` warm in-process across agent turns.
- **No dedicated benchmark / optimization shootout yet** — deferred to Milestone 6 after feature completeness.

---

## 2. Architecture Overview

```mermaid
flowchart TB
    AGENT["AI Agent / Human<br/>(Antigravity Plugin: plugin/telos/)"]

    subgraph CLI["telos CLI & Persistent --stdio MCP Server"]
        C1["Single-Module CLI (9) + telos ws (8 actions)"]
        MCP["MCP Server (15 Tools · 2 Resources)<br/>Warm In-Process TelosWorkspace Cache"]
    end

    subgraph WS["telos_workspace (Zero LLVM · Zero Clang)"]
        MAN["telos.workspace.json + Git .telos/.telos.json Sync"]
        STORE["IWorkspaceStore → L3KVGWorkspaceStore (.telos_ws/)<br/>• mod:&lt;name&gt; Lite3 Blobs + interface_sha256<br/>• Whole-Workspace InsightGraph + Symbol Usage Index<br/>• Fail-Closed Z3 Proof Cache + .o Object Cache Index"]
        TX["Transactional WorkspacePatch<br/>Dirty-Cone + SDGSlicer Blast Radius + Atomic Commit/Rollback"]
        MAN --> TX
        STORE <--> TX
    end

    subgraph REF["telos_refactor (Zero LLVM · Zero L3KVG)"]
        OPS["rename_symbol · move_symbol · extract_function<br/>inline_function · dead_code_elimination · modref_cluster"]
    end

    subgraph VER["telos_verify (Zero LLVM · Zero L3KVG)"]
        GL["GraphLowerer (Module-Namespaced NodeIds + Cross-Module Edges)"]
        INS["insight_analysis: IFDS Uninit/Taint · IDE Typestate · ConcurrencyAnalyzer · GraphStats · SDGSlicer · ModRefClusterer"]
        VC["TelosVcProver (Modular Imported Contract Proofs)"]
        VTM["VerifiedTelosModule / VerifiedWorkspace"]
        GL --> INS --> VTM
        VC --> VTM
    end

    subgraph IR["telos_ir (ir_version 1..5 · Zero LLVM · Zero L3KVG)"]
        AST["ImportDecl · Visibility · Qualified Cross-Module Refs · ImportedSymbolTable"]
        CHK["TelosTypeChecker + TelosBorrowChecker (Cross-Module Aware)"]
        AST --> CHK
    end

    subgraph LLVM["telos_llvm (LLVM 18.1 · Zero Clang)"]
        DRV["llvm_abi.cpp · llvm_lower.cpp · llvm_driver.cpp"]
        LNK["Incremental Per-Module .o Emitter + Native ELF (-pthread) / Static .a / Unified .h Linker + Multi-Module ORC LLJIT"]
        DRV --> LNK
    end

    AGENT <--> CLI
    CLI --> WS
    CLI --> LLVM
    WS --> REF
    WS --> VER
    REF --> VER
    VER --> IR
    LLVM --> VER
```

### Target Library Dependency DAG (Strict Layering)
- `telos_ir` → `dendron_synth`, `lite3-cpp`, `nlohmann_json`
- `telos_verify` → `telos_ir`, `insight_graph`, `insight_analysis`, `dendron_synth`
- `telos_refactor` → `telos_verify`
- `telos_workspace` → `telos_refactor`, `telos_verify`, prebuilt `l3kvg_engine` (when `L3KVG_ROOT` is present; always enabled in workspace dev environment, with fail-closed error if `L3KVGWorkspaceStore` is requested without `l3kvg_engine`)
- `telos_llvm` → `telos_verify`, `Threads::Threads`, `LLVM 18.1` (ZERO dependency on `l3kvg` or `telos_workspace`)
- `telos` (CLI + MCP executable) → `telos_llvm`, `telos_workspace`, `Threads::Threads`

To keep `telos_llvm` cleanly decoupled from `l3kvg`, `telos_llvm` exposes pure multi-module compilation/linking primitives (`emit_module_object(VerifiedTelosModule, ImportedModuleAbiTable, OptLevel, cpu, out_o)`, `link_objects_to_exe(objs, out_exe)`, `link_objects_to_static_lib(objs, out_a)`, `emit_workspace_header(modules, out_h)`, `run_workspace_tests_jit(modules, ...)`), while a thin coordinator in `src/cli/` wires `telos_workspace`'s `.o` cache to `telos_llvm`. That way **`telos_llvm` has ZERO dependency on `l3kvg`**, and **`telos_workspace` has ZERO dependency on LLVM**.

---

## 3. Section 1 — `TelosIR` v0.5 Multi-Module Semantics & Modular Verification

### 3.1 Additive `TelosIR` v0.5 Schema (`include/telos/ir.hpp`)
- `ir_version`: `1 | 2 | 3 | 4 | 5`. `uses_v5_features(const TelosModule&)` returns `true` iff `!mod.imports.empty()` or any declaration has an explicit non-default `visibility` (or any qualified `alias::...` reference appears).
- New enum & struct:
  ```cpp
  enum class Visibility : uint8_t {
      Private = 0,
      Public  = 1,
  };

  struct ImportDecl {
      std::string module_name;           // Target module name in telos.workspace.json
      std::string alias;                 // Local namespace qualifier (defaults to module_name if omitted)
      std::vector<std::string> symbols;  // Empty => import all Public declarations from module_name
      bool operator==(const ImportDecl&) const = default;
  };
  ```
- Added fields:
  - `StructDecl::visibility` (default `Visibility::Private` for `ir_version >= 5`, `Public` implicit if referenced by an `export_c` function).
  - `EnumDecl::visibility` (same default).
  - `GlobalDecl::visibility` (default `Visibility::Private`).
  - `FuncDecl::visibility` (if `export_c == true`, coerced/required to be `Visibility::Public`; rejecting `export_c == true` with explicit `Private` as a `VisibilityViolation`).
  - `TelosModule::imports` (`std::vector<ImportDecl>`).
  - `TelosPatch::upsert_imports` (`std::vector<ImportDecl>`) and `TelosPatch::remove_import_modules` (`std::vector<std::string>`).
- **Bijective Tri-Format Codecs (JSON, Direct Lite3, Canonical S-Expr)**:
  - S-expr forms:
    - `(import "math_utils")` or `(import "math_utils" (as "math"))` or `(import "math_utils" (as "math") (symbols "fn:hash_u64" "struct:Bucket"))`
    - Optional `(vis public)` / `(vis private)` clause on `(struct ...)`, `(enum ...)`, `(global ...)`, `(fn ...)` (omitted in v1–v4 output to preserve 100% byte-identical v1–v4 canonical round-trips).
  - Cross-module qualified identifiers:
    - Function call / spawn / test target: `"<alias>::fn:<name>"`
    - Imported global reference: `Expr::Var` with name `"<alias>::<global_name>"`
    - Imported struct/enum type name: `TelosType::name == "<alias>::<TypeName>"` (validated against `ImportedSymbolTable` and rejecting ambiguous/nested `::` chains).

### 3.2 `ImportedSymbolTable` & Validation Rules
- `ImportedSymbolTable` (in `include/telos/ir.hpp` or `include/telos/module_index.hpp`) maps `alias -> ImportedModuleView` containing pointers/copies of only the resolved `Public` `StructDecl`, `EnumDecl`, `GlobalDecl`, and `FuncDecl` signatures (`params`, `ret_type`, `effects`, `requires_exprs`, `ensures_exprs`, `taint_role`, `typestate_op`, `export_c`, plus `owner_module` and canonical C/LLVM linkage name).
- **New `RepairDiagnostic` Codes**:
  - `UnknownImportModule` — `ImportDecl::module_name` not found in workspace.
  - `DuplicateImportAlias` — two `ImportDecl`s bind the same `alias` in one module.
  - `VisibilityViolation` — importing or referencing a `Private` symbol, or marking an `export_c` function `Private`, or exposing a `Private` struct/enum in the signature of a `Public` function/global.
  - `UnknownImportedSymbol` — `ImportDecl::symbols` entry or qualified reference does not exist in target module (with Levenshtein edit-distance candidates).
  - `CircularModuleImport` — workspace module import graph contains a cycle (diagnostic message lists exact ordered cycle `A -> B -> A`).
- **Modular Z3 Verification (`TelosVcProver`)**:
  - When verifying function `f` in module `M` calling `"alias::fn:g"`:
    - `TelosVcProver` checks `g.requires_exprs` (substituting call arguments and rewriting any struct/enum references inside `g`'s contract into `M`'s Z3 sort namespace) and assumes `g.ensures_exprs` on the fresh return value—never loading or re-solving `g`'s body!
    - `TelosTypeChecker` enforces `g.effects ⊆ f.effects`, `Send`/`Sync` across `Spawn("alias::fn:g", ...)`, and `TaintRole`/`TypestateOp` contracts.
    - `TelosBorrowChecker` enforces exact borrow/affine/pinned-borrow laws on arguments passed to imported functions and imported `GlobalDecl` mutexes/atomics (imported globals inherit `CannotMoveGlobal` and root-mutex `WithLock` re-entrancy protection).
- **Whole-Workspace `InsightGraph` Stitching (`GraphLowerer`)**:
  - Deterministic module-namespaced `NodeId`: module index `m` (`1..N`, assigned in topological order) encodes local node `k` as `(static_cast<uint64_t>(m) << 32) | k`.
  - Cross-module calls emit `EdgeKind::CALLS` + `PARAM_BINDING` + `RETURNS` edges directly to the target module's lowered `FuncDecl` entry node; cross-module `Spawn` emits `EdgeKind::CALLS` + `EdgeKind::USES`; cross-module `GlobalDecl` accesses emit `EdgeKind::USES` + `POINTS_TO` edges to the defining module's global node (including context-sensitive `ref<mutex<T>>` specialization across modules up to `kMaxSpecializationsPerFn = 64`!).
  - Unmodified `project_insight` passes then execute over the stitched workspace graph:
    - Cross-module IFDS Taint (`source` in module A → `sink` in module B).
    - Cross-module IDE Typestate (`open` in module A → missing `close` in module B).
    - Cross-module Stage 3c `ConcurrencyAnalyzer` (AB/BA `DeadlockCycle` or `DoubleLock` spanning two modules sharing a `Public` `GlobalDecl` `mutex<T>`!).
    - Cross-module `GraphStatsAnalyzer` (unreferenced internal symbols across the workspace).
    - Cross-module `SDGSlicer` (exact forward/backward blast radius of any patch).

### 3.3 Per-Module LLVM 18 Linking (`telos_llvm`) & M4 Cleanup
- **Symbol Mangling & Linkage**:
  - `export_c == true`: exact C name `fn.name`, `ExternalLinkage`.
  - `export_c == false && visibility == Visibility::Public`: deterministic mangled name `__telos_m_<mod>_<fn_name>`, `ExternalLinkage` (so importing modules link against it cleanly without C namespace collisions).
  - `visibility == Visibility::Private`: `__telos_m_<mod>_<fn_name>`, `InternalLinkage`.
  - `GlobalDecl`: `__telos_g_<mod>_<global_name>`, `ExternalLinkage` if `Public`, `InternalLinkage` if `Private`.
- **Cross-Module Attribute Propagation**:
  - Importing modules emit external LLVM declarations carrying the verified attributes from the target module's signature + cached proof flags (`noalias nonnull` on `mut_ref`/`mut_slice`, `readonly nonnull` on non-interior-mutable `ref`, `nounwind`, `memory(none)`/`willreturn` when `Pure` + `loops_proved`).
- **Linking Targets**:
  - Executable: `cc <obj1.o> <obj2.o> ... -pthread -o <exe>` (zero custom runtime library).
  - Static archive: `ar rcs <libname.a> <obj1.o> <obj2.o> ...`.
  - Unified C11/C++20 header: topologically ordered type definitions + `export_c` prototypes across all modules (deduplicated typedefs/guards).
  - Multi-module ORC LLJIT (`telos ws test`): adds each module's compiled LLVM `ThreadSafeModule` (or cached `.o` buffer via `addObjectFile`) into a single `LLJIT` instance so cross-module tests execute at native speed with zero subprocess spawning.
- **M4 Backlog Paydown (Task 0)**:
  - Refactor `src/codegen/llvm_codegen.cpp` into `src/codegen/llvm_codegen_internal.hpp`, `src/codegen/llvm_abi.cpp`, `src/codegen/llvm_lower.cpp`, and `src/codegen/llvm_driver.cpp`.
  - Fix short-circuit `&&`/`||` in `lower_const_init_ssa`.
  - Seed `GlobalDecl` add/modify/remove nodes into `SDGSlicer` blast radius in `apply_and_verify_patch`.
  - Deduplicate Z3 eval/S-expr snippet helpers in `mutator.cpp`, clarify `on_verified_report` doc comment in `synth_profile.hpp`, clean up minor comment/test setup items in `graph_lower.cpp` and `test_telos_concurrency.cpp`.

---

## 4. Section 2 — Persistent `l3kvg` Workspace Engine (`telos_workspace`)

### 4.1 Repository Persistence Layout
- **Committed to Git (Formal Source of Truth)**:
  - `telos.workspace.json`:
    ```json
    {
      "schema_version": 1,
      "workspace_name": "my_workspace",
      "default_format": "sexpr",
      "modules": [
        { "name": "math_utils", "path": "modules/math_utils.telos" },
        { "name": "hash_table", "path": "modules/hash_table.telos" }
      ],
      "build": {
        "opt_level": "O2",
        "cpu": "generic",
        "artifact_kind": "exe"
      }
    }
    ```
  - Module files: deterministic canonical `.telos` (bijective S-expression) or `.telos.json` files—strictly one file per module, cleanly diffable and mergeable in Git.
  - `.gitignore`: includes `.telos_ws/`.
- **Local Derived Working Store (`.telos_ws/` — Git-Ignored)**:
  - `.telos_ws/l3kvg/`: `l3kvg::Engine` database directory (WAL + SSTables + adjacency store).
  - `.telos_ws/obj/<obj_cache_key>.o`: content-addressed relocatable ELF object cache.
  - `.telos_ws/headers/`: generated intermediate headers if requested.
  - Deleting `.telos_ws/` is always 100% safe: `telos ws sync` cleanly re-hydrates the entire `l3kvg` graph and caches from `telos.workspace.json` + `.telos` files.

### 4.2 `IWorkspaceStore` & `L3KVGWorkspaceStore` Schema
`telos_workspace` isolates `l3kvg::Engine` behind `IWorkspaceStore` (with `L3KVGWorkspaceStore` as the production implementation; `CMakeLists.txt` links prebuilt `${L3KVG_ROOT}/build/libl3kvg_engine.a` + its transitive static libs using the exact pattern proven in `project_insight/CMakeLists.txt`, leaving `l3kvg`, `project_insight`, and `project_dendron` untouched):

| Key / Graph Entity | Storage Mechanism | Value / Contents |
|---|---|---|
| `meta:workspace` | `l3kv::Engine` KV (Lite3) | `schema_version`, `telos_version`, `manifest_sha256`, monotonic `epoch`, topological module list |
| `mod:<module_name>` | `l3kv::Engine` KV (Lite3) | Canonical Lite3-encoded `TelosModule`, `rel_path`, `source_sha256`, **`interface_sha256`** |
| `sym:<module_name>::<id>` | `l3kv::Engine` KV (Lite3) | `kind` (`fn`/`struct`/`enum`/`global`/`extern`), `name`, `visibility`, `node_id`, `body_sha256` |
| `proof:<proof_key>` | `l3kv::Engine` KV (Lite3) | Cached modular `TelosVerificationReport` slice, `overflow_proved`, `loops_proved`, `vc_checks_passed`, `slice_bounds_proved` |
| `obj:<module_name>` | `l3kv::Engine` KV (Lite3) | Active `obj_cache_key` + relative path `.telos_ws/obj/<key>.o` + `opt_level` + `cpu` |
| Graph Nodes `n:<node_id>` | `l3kvg::Engine::put_node` | Whole-workspace `InsightGraph` nodes (`module_name`, `kind`, `symbol_id`, `json_path`) |
| Graph Edges | `l3kvg::Engine::add_edge` | Directed edges: `IMPORTS`, `DEFINES`, `CALLS`, `USES`, `PARAM_BINDING`, `RETURNS`, `DATA_FLOW`, `CONTROL_FLOW`, `ACQUIRES_LOCK`, `RELEASES_LOCK` |

### 4.3 Content-Addressed Hashing & Fail-Closed Cache Soundness
- **`interface_sha256(module)`**: SHA-256 over canonical Lite3 serialization of *only* the module's `Public` `StructDecl`s, `EnumDecl`s, `GlobalDecl`s (types + visibility, excluding private impl details), and `FuncDecl` signatures (`id`, `name`, `export_c`, `params`, `ret_type`, `effects`, `requires_exprs`, `ensures_exprs`, `taint_role`, `typestate_op`).
  - Editing a function's *body* without changing its module's `interface_sha256` keeps all downstream importing modules' modular Z3 proof caches and `.o` caches **warm (100% cache hit)**!
- **`proof_key(mod, fn, opts, imported_ifaces)`**:
  ```text
  SHA-256(
    "telos.proof.v1" || TELOS_VERSION || serialize(opts) ||
    canonical_lite3(fn) ||
    canonical_lite3(mod.structs, mod.enums, mod.globals, mod.externs) ||
    sorted_pairs(import.alias, imported_module.interface_sha256)
  )
  ```
  - **Fail-closed invariant**: Any change to `TELOS_VERSION`, any `TelosVerifyOptions` flag, the function body, local types/globals, or any imported module's `interface_sha256` produces a new key and runs fresh Z3 verification.
  - Note: Whole-workspace interprocedural passes (`ConcurrencyAnalyzer`, IFDS Taint, IDE Typestate, `GraphStatsAnalyzer`) always run over the stitched workspace `InsightGraph` (fast polynomial graph traversals), while expensive per-function SMT (`TelosVcProver` & `SMTPathVerifier`) is served from `proof:<key>` on cache hits!
- **`obj_cache_key(mod, opt_level, cpu, imported_ifaces, proof_flags)`**:
  ```text
  SHA-256(
    "telos.obj.v1" || TELOS_VERSION || opt_level || cpu ||
    canonical_lite3(mod) ||
    sorted_pairs(import.alias, imported_module.interface_sha256) ||
    sorted(overflow_proved_fn_ids, loops_proved_fn_ids)
  )
  ```

### 4.4 Transactional `WorkspacePatch` & Atomic Commit
```cpp
struct WorkspacePatch {
    std::unordered_map<std::string, TelosPatch> module_patches;       // Existing module edits
    std::vector<TelosModule> add_modules;                             // New modules (+ path)
    std::vector<std::string> remove_modules;                          // Modules to delete
    std::unordered_map<std::string, std::string> add_module_paths;    // Optional explicit rel_path
};
```
Execution flow (`TelosWorkspace::apply_and_verify_patch(patch, opts)`):
1. Snapshot current workspace modules in memory and apply `patch` speculatively.
2. Recompute topological order (failing closed on `CircularModuleImport`).
3. Compute exact **dirty module cone**: every directly edited module + every downstream module whose imported module's `interface_sha256` changed.
4. Run modular verification on the dirty cone (using `proof:<key>` cache for unchanged functions) + whole-workspace `InsightGraph` verification + `SDGSlicer` forward/backward blast radius (`WorkspaceBlastRadius`).
5. **If ANY diagnostic or check fails**: discard in-memory snapshot; zero disk writes, zero `l3kvg` mutations; return structured `RepairDiagnostic`s + `WorkspaceBlastRadius`.
6. **If 100% verified**:
   - Write each modified/added `.telos`/`.telos.json` file (and `telos.workspace.json` if modules were added/removed) via temp-file in the same directory + `fsync` + atomic `rename()`.
   - Remove deleted module files only after new files succeed.
   - Commit updated `mod:*`, `sym:*`, `proof:*`, graph nodes/edges, and incremented `meta:workspace` epoch to `l3kvg::Engine` and `flush()`.

---

## 5. Section 3 — Graph-Native Transactional Refactoring (`telos_refactor`)

`telos_refactor` (`include/telos/refactor.hpp`, `src/refactor/`) operates purely on an in-memory `WorkspaceSnapshot` + stitched `InsightGraph` and returns a `RefactorResult { bool ok; WorkspacePatch patch; std::vector<std::string> summary; std::optional<std::vector<ClusterRecommendation>> clusters; std::vector<dendron::synth::RepairDiagnostic> diagnostics; }`. Calling code passes `result.patch` straight into `TelosWorkspace::apply_and_verify_patch` (or returns a preview when `dry_run == true`).

| Operation | Parameters | Semantics & Fail-Closed Guards |
|---|---|---|
| **`rename_symbol`** | `module_name`, `symbol_id_or_name`, `new_id`, `new_name` | Rewrites `fn`/`global`/`struct`/`enum` in defining module + every importing module (`ImportDecl::symbols`, qualified `Call`/`Spawn`/`Var`/`TelosType`/`StructInit`/`EnumInit`/`Match`/`TestDecl`). Fails closed on name/ID collision in defining or any importing module, or if renaming an `export_c` symbol without explicit `allow_export_c_rename = true`. |
| **`move_symbol`** | `from_module`, `to_module`, `symbol_id_or_name` | Moves `fn`/`struct`/`enum`/`global` between modules. Inspects all referenced local/imported symbols in the moved declaration: adds needed `ImportDecl`s to `to_module` (promoting referenced `Private` declarations in `from_module` to `Public` if required), rewrites callers in `from_module` and all third-party modules to import/qualify from `to_module`, and fails closed if the move creates a `CircularModuleImport`. |
| **`extract_function`** | `module_name`, `fn_id`, `stmt_start`, `stmt_end`, `new_fn_id`, `new_fn_name` | Validates `[stmt_start, stmt_end)` within `fn.body`. Performs AST liveness & free-variable analysis: computes typed input parameters, checks live-out mutations (supports 0 live-out -> `void` call; 1 live-out local -> returned value assigned via `set`/`let`; rejects `>=2` live-out mutated locals or mid-slice `return` exits with `RefactorPreconditionFailed`), computes exact union of `EffectBits`, inserts new `Private` helper `FuncDecl`, replaces statement range with call, and lets the pre-commit barrier verify borrow/Z3/concurrency soundness. |
| **`inline_function`** | `module_name`, `target_fn_id`, optional `caller_fn_id` + `call_site_index`, `remove_if_unused` | Rejects `extern` functions, self/mutually recursive functions, and functions with multiple non-tail `return` statements (`RefactorPreconditionFailed`). Alpha-renames all callee parameters and locals (`__inl_<seq>_<name>`), evaluates each call argument once into fresh `Let` bindings (preserving call-by-value order and affine move semantics), splices the callee body, and optionally removes `target_fn_id` if zero call sites remain (and `!export_c`). |
| **`dead_code_elimination`** | optional `module_name` (empty = whole workspace) | Seeds liveness from `export_c == true`, `main`, and all `TestDecl::target_fn_id` across the workspace using `GraphStatsAnalyzer` + type-reference traversal. Emits a `WorkspacePatch` removing unreachable `Private` functions, unused `Private` globals/structs/enums, and dead `ImportDecl` symbols/entries. Verified atomically before commit. |
| **`modref_cluster`** | optional `min_cluster_size` (default `2`) | Non-mutating advisory pass. Runs unmodified `insight::ModRefClusterer::cluster_classes(workspace_graph)` over the stitched whole-workspace `InsightGraph` and maps resulting `NodeId`s back to `module_name`, `symbol_id`, and `kind`, returning ranked `ClusterRecommendation` JSON objects that an agent can directly apply with `move_symbol`. |

---

## 6. Section 4 — CLI `telos ws`, Warm 15-Tool MCP Server & Portable Antigravity Plugin

### 6.1 `telos ws` CLI Subcommand Group
- All 9 existing single-module subcommands (`schema`, `fmt`, `verify`, `patch`, `run`, `build`, `test`, `synth-tests`, `mutate`) remain 100% backward-compatible.
- New 10th top-level subcommand `telos ws <action>` (discovers `telos.workspace.json` from `--dir <path>` or walking up from CWD; standard exit codes `0` = ok, `2` = verification/test/refactor diagnostic, `1` = usage/I/O/store error):
  - `telos ws init [--dir <path>] [--name <name>] [--format sexpr|json]`
  - `telos ws sync [--dir <path>] [--rebuild]`
  - `telos ws status [--dir <path>]`
  - `telos ws verify [--dir <path>] [all existing strictness flags]`
  - `telos ws build [--dir <path>] [-O0|-O2|-O3] [--cpu <name>] [--emit-exe <path> | --emit-lib <path.a>] [--emit-header <path.h>]`
  - `telos ws test [--dir <path>] [--require-path-complete] [-O0|-O2|-O3] [--cpu <name>]`
  - `telos ws patch [--dir <path>] --patch <workspace_patch.json>`
  - `telos ws refactor [--dir <path>] <rename|move|extract|inline|dce|cluster> [op flags] [--dry-run]`

### 6.2 Warm `--stdio` MCP Server Extensions (+5 Tools → 15 Total)
The persistent `--stdio` MCP server maintains an in-process map `canonical_ws_root -> std::unique_ptr<TelosWorkspace>` so `l3kvg::Engine` stays warm in RAM across agent turns (and automatically runs lightweight `sync_if_changed()` on each call to catch any out-of-band Git edits):

| Tool | Inputs | Outputs |
|---|---|---|
| `telos_ws_status` | `workspace_dir`, optional `rebuild` | Topological module DAG, symbol inventory, dirty modules, `l3kvg` epoch, Z3 proof cache & `.o` cache counts |
| `telos_ws_verify` | `workspace_dir`, strictness flags (`strict_taint`, `strict_typestate`, `strict_concurrency`, `strict_dead_branches`, `strict_dead_code`, `require_path_complete`) | `ok`, per-module & workspace reports, cache hits/misses, structured `RepairDiagnostic`s |
| `telos_ws_patch` | `workspace_dir`, `patch` (`WorkspacePatch` JSON), strictness flags, optional `dry_run` | `ok`, `committed`, `dirty_modules`, `WorkspaceBlastRadius`, structured `RepairDiagnostic`s |
| `telos_ws_build` | `workspace_dir`, `opt_level`, `cpu`, optional `emit_exe`, `emit_lib`, `emit_header`, `run_tests`, `require_path_complete` | `ok`, compiled vs. cached module counts, artifact paths, test/coverage results, captured `stdout` |
| `telos_ws_refactor` | `workspace_dir`, `op` (`rename_symbol` \| `move_symbol` \| `extract_function` \| `inline_function` \| `dead_code_elimination` \| `modref_cluster`), op params, optional `dry_run` | `ok`, `committed`, `summary`, `WorkspaceBlastRadius`, `clusters` (for `modref_cluster`), `RepairDiagnostic`s |

### 6.3 Portable Antigravity Plugin (`project_telos/plugin/telos/`)
Follows the native Antigravity Customization System plugin specification (`plugin.json` at plugin root):
```text
plugin/
├── install.sh                    # Symlinks plugin/telos -> ~/.gemini/config/plugins/telos & symlinks build/telos -> ~/.local/bin/telos (never mutating git-tracked files)
└── telos/
    ├── plugin.json               # {"name": "telos", "author": "Project Telos", "repository": "https://github.com/jasoncoposky/project_telos"}
    ├── mcp_config.json           # Registers `telos` stdio MCP server (`"command": "telos", "args": ["mcp", "--stdio", "--allow-unkeyed"]`)
    ├── rules/
    │   └── AGENTS.md             # Mandatory Telos invariants (Git .telos source of truth, never hand-edit .telos_ws/, always verify via MCP/CLI)
    └── skills/
        ├── telos-spec-first/
        │   └── SKILL.md          # Contract-first multi-module design (types, visibility, imports, requires/ensures, invariants, effects)
        ├── telos-repair-loop/
        │   └── SKILL.md          # Structured repair loop for RepairDiagnostic JSONPaths, Z3 witnesses, borrow errors, taint/typestate, DeadlockCycle
        ├── telos-completeness-gate/
        │   └── SKILL.md          # Pre-ship verification gate: telos_ws_verify + path-complete tests + telos_synth_tests + telos_mutate_audit zero-SpecAmbiguity
        └── telos-workspace-refactor/
            └── SKILL.md          # Multi-module decomposition & hygiene: modref_cluster -> move_symbol / extract_function / inline_function / rename_symbol / DCE
```
*(In Milestone 5b, `skills/telos-cpp-migration/SKILL.md` drops cleanly into this exact same plugin!)*

---

## 7. Verification & Acceptance Criteria

1. **New Dedicated CTest Suites** (bringing total CTest suites from 11 to **13**):
   - **`test_telos_workspace`**:
     - `TelosIR` v0.5 JSON/Lite3/S-expr round-trips + v1–v4 byte-identical backward compatibility.
     - Cross-module `ImportDecl` resolution, `VisibilityViolation`, `UnknownImportModule`, `CircularModuleImport` rejection.
     - Modular Z3 contract proofs across modules (proving caller via callee `requires`/`ensures` + rejecting violated callee `requires` with Z3 counterexample witness).
     - Cross-module IFDS Taint violation, cross-module IDE Typestate leak, and cross-module Stage 3c `ConcurrencyAnalyzer` AB/BA `DeadlockCycle` over a shared `Public` `GlobalDecl` `mutex<T>`.
     - `L3KVGWorkspaceStore` persistence round-trip: close & reopen `l3kvg::Engine`, verify graph/symbol/proof caches persist; delete `.telos_ws/` completely and verify `sync()` rebuilds identically from Git `.telos` files.
     - Proof cache hit on body-only edit of an unrelated module + **fail-closed invalidation** on `interface_sha256` change or `TelosVerifyOptions` change.
     - Transactional `WorkspacePatch` atomic commit + zero-mutation rollback on failure (confirming both disk `.telos` files and `l3kvg` epoch remain untouched).
     - Incremental `.o` cache + multi-module native ELF executable (`-pthread`) + static library `.a` + unified C11/C++20 `.h` linked against a real C harness, plus multi-module ORC LLJIT `telos ws test`.
   - **`test_telos_refactor`**:
     - `rename_symbol` across 3 modules (`fn`, `struct`, `global`) + collision rejection + `export_c` guard.
     - `move_symbol` across modules with automatic `ImportDecl` rewriting + `CircularModuleImport` fail-closed rejection.
     - `extract_function` free-var/effect/return inference + multi-output & mid-slice-return fail-closed rejection + post-extract Z3/borrow verification.
     - `inline_function` alpha-renaming (shadowed local capture proof), call-by-value single evaluation, optional unused helper deletion, and recursion rejection.
     - `dead_code_elimination` workspace-wide pruning (`dry_run` vs. commit) preserving `export_c`, `main`, and `TestDecl` targets.
     - `modref_cluster` returning non-empty structured `ClusterRecommendation`s on a multi-concern module with disjoint global/function groups.
   - **`test_telos_e2e` (extended)**:
     - Full CLI `telos ws init` → `sync` → `verify` → `patch` → `refactor` → `test` → `build` (ELF + `.a` + `.h`) end-to-end test.
     - Persistent `--stdio` MCP multi-turn warm workspace loop exercising all 5 new `telos_ws_*` tools alongside existing tools.
     - Validation test verifying `plugin/telos/plugin.json`, `mcp_config.json`, `rules/AGENTS.md`, and all 4 `SKILL.md` frontmatter blocks.
2. **Strict Architecture & Cross-Repo Invariants**:
   - `13/13` CTest suites PASS with **0 warnings** under `-Wall -Wextra`.
   - **`ZERO_CLANG_IN_TELOS: PASS`** (`ldd build/telos` contains zero `clang`).
   - **`ZERO_LLVM_IN_TELOS_VERIFY: PASS`** (`nm -u build/libtelos_verify.a`, `libtelos_refactor.a`, `libtelos_workspace.a` contain zero `llvm` symbols).
   - **Zero `l3kvg` in `telos_ir`, `telos_verify`, `telos_refactor`, `telos_llvm`**.
   - **Zero modifications to `project_insight`, `project_dendron`, or `l3kvg`** (`project_insight` 478/478 tests unchanged and green).
