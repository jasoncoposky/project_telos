# Project Telos Milestone 5a (`v0.5.0`) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use `superpowers:subagent-driven-development` to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Deliver `project_telos` `v0.5.0` with multi-module `TelosIR` v0.5 (`ImportDecl`, `Visibility`, modular Z3 contracts, whole-workspace `InsightGraph` verification), persistent content-addressed `l3kvg` workspaces (`telos_workspace`), 6 graph-native transactional refactorings (`telos_refactor`), incremental per-module LLVM 18 `.o`/ELF/`.a`/`.h` linking, `telos ws` CLI + 5 warm MCP workspace tools (15 total), and the portable Antigravity Telos SDLC plugin (`plugin/telos/`).

**Architecture:** Strict layered static libraries prevent dependency bleed: `telos_ir` and `telos_verify` stay 100% zero-LLVM and zero-`l3kvg`; `telos_refactor` sits cleanly on `telos_verify` (pure AST + `InsightGraph` transforms emitting `WorkspacePatch`es); `telos_workspace` bridges Git `.telos` files, `telos_refactor`, `telos_verify`, and prebuilt `l3kvg_engine` (`.telos_ws/`); `telos_llvm` remains 100% zero-`l3kvg` and zero-Clang, exposing pure multi-module `.o`/ELF/`.a`/`.h`/LLJIT primitives wired to `telos_workspace`'s `.o` cache by the `telos` CLI/MCP layer.

**Architecture Diagram:**

```mermaid
flowchart TB
    AGENT["AI Agent / Human<br/>(plugin/telos/ Antigravity Plugin)"]
    CLI["telos CLI (9 + telos ws) &amp; Warm 15-Tool MCP Server"]
    WS["telos_workspace (Zero LLVM · Zero Clang)<br/>telos.workspace.json · L3KVGWorkspaceStore (.telos_ws/) · Z3 Proof &amp; .o Cache"]
    REF["telos_refactor (Zero LLVM · Zero L3KVG)<br/>rename · move · extract · inline · dce · modref_cluster"]
    VER["telos_verify (Zero LLVM · Zero L3KVG)<br/>Modular Z3 VCs · Workspace InsightGraph · Concurrency/Taint/Typestate/SDG"]
    IR["telos_ir (ir_version 1..5 · Zero LLVM · Zero L3KVG)<br/>ImportDecl · Visibility · ImportedSymbolTable · Type/Borrow Checkers"]
    LLVM["telos_llvm (LLVM 18.1 · Zero Clang · Zero L3KVG)<br/>llvm_abi · llvm_lower · llvm_driver · Multi-Module .o / ELF / .a / .h / LLJIT"]

    AGENT <--> CLI
    CLI --> WS
    CLI --> LLVM
    WS --> REF
    WS --> VER
    REF --> VER
    VER --> IR
    LLVM --> VER
```

**Tech Stack:** C++20 (`-Wall -Wextra`), CMake 3.25+, LLVM 18.1.3 (Core/Passes/Target/OrcJIT — zero Clang), Z3 (`libz3-dev`), `nlohmann_json`, `project_dendron` (`dendron_synth`, `dendron_smt_z3`, `dendron_lens_lite3`, `dendron_active_lite3`, `lite3-cpp`), `project_insight` (`INSIGHT_ANALYSIS_ONLY=ON`: `insight_graph` + `insight_analysis`), prebuilt `l3kvg_engine` (`../l3kvg/build`), POSIX `pthread`, system `cc` & `ar`.

## Global Constraints

- **Zero Clang inside `project_telos`**: NEVER call `find_package(Clang)`; `ldd build/telos | grep -i clang` MUST return empty.
- **Zero LLVM in `telos_ir`, `telos_verify`, `telos_refactor`, `telos_workspace`**: `nm -u build/libtelos_{ir,verify,refactor,workspace}.a | grep -i llvm` MUST return empty.
- **Zero `l3kvg` in `telos_ir`, `telos_verify`, `telos_refactor`, `telos_llvm`**: `nm -u build/libtelos_{ir,verify,refactor,llvm}.a | grep -i l3kvg` MUST return empty.
- **Zero modifications to sibling repos**: `project_insight`, `project_dendron`, and `l3kvg` MUST remain untouched (`git status` clean except pre-existing untracked files).
- **Zero custom Telos runtime library**: Emitted multi-module ELF executables and `.a` archives link ONLY standard `libc` + `-pthread`.
- **100% backward compatibility**: Existing `ir_version: 1 | 2 | 3 | 4` modules, 9 single-module CLI commands, 10 existing MCP tools, and the 3-Layer Clang-18 Hello World Bit-for-Bit Parity Gate MUST remain green.
- **Strict warning-free build**: Every target compiles with `-Wall -Wextra` and 0 warnings.

## File Map

| Task | Create | Modify | Test |
|---|---|---|---|
| **Task 0** | `src/codegen/llvm_codegen_internal.hpp`, `src/codegen/llvm_abi.cpp`, `src/codegen/llvm_lower.cpp`, `src/codegen/llvm_driver.cpp` | `CMakeLists.txt`, `src/verify/verifier.cpp`, `src/verify/mutator.cpp`, `src/verify/graph_lower.cpp`, `include/telos/synth_profile.hpp`, `tests/test_telos_concurrency.cpp`, `tests/test_telos_verify.cpp`, `tests/test_telos_threads.cpp` (delete `src/codegen/llvm_codegen.cpp` after split) | All 11 existing CTest suites |
| **Task 1** | `include/telos/module_index.hpp`, `src/ir/module_index.cpp` | `include/telos/ir.hpp`, `src/ir/ir.cpp`, `src/ir/codec_lite3.cpp`, `src/ir/codec_sexpr.cpp`, `include/telos/typecheck.hpp`, `src/ir/typecheck.cpp`, `include/telos/borrow_check.hpp`, `src/ir/borrow_check.cpp`, `CMakeLists.txt` | `tests/test_telos_ir.cpp`, `tests/test_telos_borrow.cpp` |
| **Task 2** | — | `include/telos/vc_prover.hpp`, `src/verify/vc_prover.cpp`, `include/telos/graph_lower.hpp`, `src/verify/graph_lower.cpp`, `include/telos/verifier.hpp`, `src/verify/verifier.cpp` | `tests/test_telos_verify.cpp`, `tests/test_telos_vc.cpp` |
| **Task 3** | `include/telos/refactor.hpp`, `src/refactor/refactor_symbols.cpp`, `src/refactor/refactor_functions.cpp`, `src/refactor/refactor_graph.cpp`, `tests/test_telos_refactor.cpp` | `CMakeLists.txt` | `test_telos_refactor` (new CTest #12) |
| **Task 4** | `include/telos/workspace.hpp`, `src/workspace/manifest.cpp`, `src/workspace/l3kvg_store.cpp`, `src/workspace/workspace.cpp`, `tests/test_telos_workspace.cpp` | `CMakeLists.txt` | `test_telos_workspace` (new CTest #13) |
| **Task 5** | — | `include/telos/llvm_codegen.hpp`, `src/codegen/llvm_codegen_internal.hpp`, `src/codegen/llvm_abi.cpp`, `src/codegen/llvm_lower.cpp`, `src/codegen/llvm_driver.cpp`, `src/codegen/c_header_emitter.cpp`, `tests/test_telos_llvm.cpp` | `test_telos_llvm` |
| **Task 6** | `src/cli/cli_workspace.cpp`, `plugin/install.sh`, `plugin/telos/plugin.json`, `plugin/telos/mcp_config.json`, `plugin/telos/rules/AGENTS.md`, `plugin/telos/skills/telos-{spec-first,repair-loop,completeness-gate,workspace-refactor}/SKILL.md` | `CMakeLists.txt`, `src/cli/main.cpp`, `src/cli/cli_common.hpp`, `src/cli/cli_commands.cpp`, `src/cli/mcp_server.cpp`, `src/ir/ir.cpp`, `src/ir/codec_sexpr.cpp`, `tests/test_telos_e2e.cpp`, `README.md` | `test_telos_e2e` + all 13 CTest suites |

---

### Task 0: M4 Review Housekeeping & `llvm_codegen.cpp` Modular Split

**Files:**
- Create: `src/codegen/llvm_codegen_internal.hpp`
- Create: `src/codegen/llvm_abi.cpp`
- Create: `src/codegen/llvm_lower.cpp`
- Create: `src/codegen/llvm_driver.cpp`
- Delete: `src/codegen/llvm_codegen.cpp` (replaced identically by the 3 focused TUs above)
- Modify: `CMakeLists.txt:120-127`
- Modify: `src/verify/verifier.cpp` (`apply_and_verify_patch` `GlobalDecl` blast-radius seeding)
- Modify: `src/verify/mutator.cpp` (unify Z3 eval helpers + canonical S-expr snippet helper)
- Modify: `include/telos/synth_profile.hpp` (clarify `on_verified_report` failure-path doc comment)
- Modify: `src/verify/graph_lower.cpp` (fix minor stale comment near line 1463)
- Modify: `tests/test_telos_concurrency.cpp` (remove unused `f2` setup near line 1332)
- Test: `tests/test_telos_verify.cpp`, `tests/test_telos_threads.cpp`, all 11 CTest suites

**Interfaces:**
- Consumes: Existing `telos_llvm` public header [llvm_codegen.hpp](file:///home/darkfell/dev/project_telos/include/telos/llvm_codegen.hpp) and `telos_verify` public headers.
- Produces: Clean 3-TU LLVM backend (`llvm_abi.cpp`, `llvm_lower.cpp`, `llvm_driver.cpp`) sharing `llvm_codegen_internal.hpp`; short-circuit constant `&&`/`||` in `lower_const_init_ssa`; `GlobalDecl` blast-radius coverage in `PatchBlastRadius`.

- [ ] **Step 1: Write failing tests for short-circuit const `&&`/`||` and `GlobalDecl` patch blast radius**

Add a test in `tests/test_telos_threads.cpp` with a `GlobalDecl` initialized using short-circuit `&&` / `||` where the RHS would divide by zero if eagerly evaluated (e.g., `(or (eq (i64 0) (i64 0)) (eq (div (i64 1) (i64 0)) (i64 0)))` inside a `mutex<bool>` or guarded `i64` expression — specifically test `GlobalDecl` of type `mutex<bool>` with `BinaryOp::And` `(false && (1 / 0 == 0))` and `BinaryOp::Or` `(true || (1 / 0 == 0))`), plus a test in `tests/test_telos_verify.cpp` verifying that patching a `GlobalDecl` populates `blast_radius.modified_symbols` and `blast_radius.affected_symbol_ids` with the function referencing that global:

```cpp
// In tests/test_telos_verify.cpp:
// 1. Base module with GlobalDecl g:counter (atomic<i64>, init 0) read by fn:reader
// 2. TelosPatch upserting g:counter with init 42
// 3. Assert outcome.ok && contains(outcome.blast_radius.modified_symbols, "g:counter")
//    && contains(outcome.blast_radius.affected_symbol_ids, "fn:reader")
```

```cpp
// In tests/test_telos_threads.cpp:
// 1. Module with GlobalDecl g:flag1 (mutex<bool>) initialized to:
//    BinaryOp::And(LitBool(false), BinaryOp::Eq(BinaryOp::Div(LitI64(1), LitI64(0)), LitI64(0)))
//    and GlobalDecl g:flag2 (mutex<bool>) initialized to:
//    BinaryOp::Or(LitBool(true), BinaryOp::Eq(BinaryOp::Div(LitI64(1), LitI64(0)), LitI64(0)))
// 2. Verify + run_jit -> returns 1 (flag1 == false && flag2 == true), no div-by-zero error in lower_const_init_ssa
```

- [ ] **Step 2: Run targeted tests to verify they fail**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_verify test_telos_threads -j"$(nproc)" && /home/darkfell/dev/project_telos/build/test_telos_verify && /home/darkfell/dev/project_telos/build/test_telos_threads`
Expected: FAIL on both new assertions (`g:counter` missing from blast radius; `lower_const_init_ssa` eagerly evaluates RHS div-by-zero).

- [ ] **Step 3: Split `src/codegen/llvm_codegen.cpp` cleanly into 3 focused TUs + fix short-circuit const `&&`/`||`**

Partition `src/codegen/llvm_codegen.cpp` by responsibility with zero behavioral regression:
1. `src/codegen/llvm_codegen_internal.hpp`: Internal namespace `telos::codegen_detail` declaring ABI layout structs (`AbiParamKind`, `AbiArgPlan`, `AbiRetPlan`, `StructLayoutInfo`), `TelosLlvmLoweringContext` class, and helper prototypes (`compute_abi_fn_plan`, `lower_verified_module`, `lower_const_init_ssa`, `run_opt_pipeline`, `initialize_native_target_once`, `is_supported_pthread_target`).
2. `src/codegen/llvm_abi.cpp`: Type lowering (`lower_type`, `lower_struct_type`, `lower_enum_type`, `lower_result_type`, `lower_slice_type`, `lower_mutex_type`, `is_interior_mutable_type`), x86-64 System V INTEGER/SSE eightbyte classifier, `compute_abi_fn_plan`, and constant initializer evaluator `lower_const_init_ssa` with short-circuit `And`/`Or`:

```cpp
if (e.binary_op == BinaryOp::And) {
    auto lhs = lower_const_init_ssa(ctx, *e.lhs, err);
    if (!lhs) return nullptr;
    auto* lhs_ci = llvm::dyn_cast<llvm::ConstantInt>(lhs);
    if (!lhs_ci) { err = "non-constant bool LHS in &&"; return nullptr; }
    if (lhs_ci->isZero()) return llvm::ConstantInt::getFalse(ctx.llvm_ctx);
    return lower_const_init_ssa(ctx, *e.rhs, err);
}
if (e.binary_op == BinaryOp::Or) {
    auto lhs = lower_const_init_ssa(ctx, *e.lhs, err);
    if (!lhs) return nullptr;
    auto* lhs_ci = llvm::dyn_cast<llvm::ConstantInt>(lhs);
    if (!lhs_ci) { err = "non-constant bool LHS in ||"; return nullptr; }
    if (!lhs_ci->isZero()) return llvm::ConstantInt::getTrue(ctx.llvm_ctx);
    return lower_const_init_ssa(ctx, *e.rhs, err);
}
```

3. `src/codegen/llvm_lower.cpp`: Function/statement/expression/concurrency/RAII lowering (`lower_function`, `lower_stmt`, `lower_expr`, `lower_place_ptr`, `emit_temp_drops`, `emit_scope_drops`, `lower_with_lock`, `lower_spawn`, `lower_join`, `lower_atomic_*`, `lower_verified_module`).
4. `src/codegen/llvm_driver.cpp`: Target init, LLVM 18 PassBuilder (`-O0`/`-O2`/`-O3`), `TelosLlvmBackend::{emit_ir, emit_object, link_executable, run_jit, run_tests_jit, synthesize_tests_jit, audit_mutations_jit}`.
5. Update `CMakeLists.txt` `telos_llvm` sources to list `llvm_abi.cpp`, `llvm_lower.cpp`, `llvm_driver.cpp`, `c_header_emitter.cpp` and remove `src/codegen/llvm_codegen.cpp`.

- [ ] **Step 4: Apply M4 verifier/mutator/docs housekeeping**

1. `src/verify/verifier.cpp` (`apply_and_verify_patch`): Compare `base.globals` vs `patched.globals` to populate `blast_radius.added_symbols`, `modified_symbols`, `removed_symbols`, and seed global `NodeId`s (from `symbol_id_to_node_id`) into `SDGSlicer` forward/backward slice seeds.
2. `src/verify/mutator.cpp`: Extract shared `format_sexpr_snippet(const Expr&)` and unify duplicate Z3 expression evaluation helpers.
3. `include/telos/synth_profile.hpp`: Document that `on_verified_report` is invoked on both pass and fail paths before early return so CLI/MCP error payloads always include partial reports.
4. Clean up stale comment in `src/verify/graph_lower.cpp` and unused `f2` setup in `tests/test_telos_concurrency.cpp`.

- [ ] **Step 5: Build & run all 11 CTest suites (including 3-Layer Clang-18 Parity Gate)**

Run: `cmake --build /home/darkfell/dev/project_telos/build -j"$(nproc)" && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure`
Expected: 11/11 PASS, 0 warnings under `-Wall -Wextra`, M1 3-Layer Clang-18 Parity Gate PASS.

- [ ] **Step 6: Commit**

```bash
git add -A && git commit -m "refactor(telos): split llvm_codegen into abi/lower/driver and complete M4 housekeeping"
```

---

### Task 1: Additive `TelosIR` v0.5 (`Visibility`, `ImportDecl`, `ImportedSymbolTable`) & Cross-Module Type/Borrow Checking (`telos_ir`)

**Files:**
- Create: `include/telos/module_index.hpp`
- Create: `src/ir/module_index.cpp`
- Modify: `include/telos/ir.hpp`
- Modify: `src/ir/ir.cpp`
- Modify: `src/ir/codec_lite3.cpp`
- Modify: `src/ir/codec_sexpr.cpp`
- Modify: `include/telos/typecheck.hpp`
- Modify: `src/ir/typecheck.cpp`
- Modify: `include/telos/borrow_check.hpp`
- Modify: `src/ir/borrow_check.cpp`
- Modify: `CMakeLists.txt` (`telos_ir` sources)
- Test: `tests/test_telos_ir.cpp`, `tests/test_telos_borrow.cpp`

**Interfaces:**
- Consumes: Existing `TelosModule` v1–v4 AST, codecs, `TelosTypeChecker`, `TelosBorrowChecker`.
- Produces:
  - `enum class Visibility : uint8_t { Private = 0, Public = 1 };`
  - `struct ImportDecl { std::string module_name; std::string alias; std::vector<std::string> symbols; };`
  - `StructDecl::visibility`, `EnumDecl::visibility`, `GlobalDecl::visibility`, `FuncDecl::visibility`, `TelosModule::imports`, `TelosPatch::{upsert_imports, remove_import_modules}`, `uses_v5_features(const TelosModule&)`.
  - `struct WorkspacePatch { std::unordered_map<std::string, TelosPatch> module_patches; std::vector<TelosModule> add_modules; std::vector<std::string> remove_modules; std::unordered_map<std::string, std::string> add_module_paths; };`
  - `struct ImportedModuleView` & `struct ImportedSymbolTable` in `include/telos/module_index.hpp`, plus `compute_interface_sha256(const TelosModule&)`, `compute_module_sha256(const TelosModule&)`, `resolve_topological_order(const std::vector<TelosModule>&)` (returning cycle path on `CircularModuleImport`), `build_imported_symbol_table(const TelosModule&, const std::unordered_map<std::string, const TelosModule*>&)`.
  - `TelosTypeChecker::check(const TelosModule& mod, const ImportedSymbolTable* imports = nullptr) const`
  - `TelosBorrowChecker::check(const TelosModule& mod, const ImportedSymbolTable* imports = nullptr) const`
  - `is_copy_type(const TelosType& t, const TelosModule& mod, const ImportedSymbolTable* imports = nullptr)`

- [ ] **Step 1: Write failing tests for v0.5 IR codecs, `ImportedSymbolTable`, cross-module type/visibility/cycle/borrow checks**

Add tests to `tests/test_telos_ir.cpp` and `tests/test_telos_borrow.cpp`:
1. `TelosIR` v0.5 JSON ↔ Lite3 ↔ S-expr lossless round-trip for `(import "math" (as "m") (symbols "fn:add_i32" "struct:Pair"))`, `(vis public)`/`(vis private)` on `struct`/`enum`/`global`/`fn`, qualified `"m::fn:add_i32"`, `"m::g:mtx"`, `"m::Pair"`.
2. Byte-identical v1–v4 regression check: existing v1–v4 S-expr/JSON output does NOT emit `(vis ...)` or `(import ...)` when `ir_version <= 4`.
3. `compute_interface_sha256`: changing a `Public` function's *body* keeps `interface_sha256` identical; changing its `requires`/`ensures`/`params`/`effects`/`visibility` changes `interface_sha256`.
4. `resolve_topological_order`: diamond DAG `app -> {a, b} -> core` succeeds in valid topological order; cycle `a -> b -> a` fails with `CircularModuleImport` listing `a -> b -> a`.
5. `TelosTypeChecker::check(mod, &imports)`:
   - Calling imported `Public` `fn`, constructing imported `Public` `struct`/`enum`, locking imported `Public` `GlobalDecl` `mutex<i64>` → PASS.
   - Importing `Private` symbol → `VisibilityViolation`.
   - `export_c: true` with `Visibility::Private` → `VisibilityViolation`.
   - `Public` function exposing a `Private` struct in its parameter/return type → `VisibilityViolation`.
   - `DuplicateImportAlias`, `UnknownImportModule`, `UnknownImportedSymbol` (with edit-distance suggestion).
   - Effect containment across modules (`Pure` caller calling imported `Io`/`Lock` callee → `EffectViolation`) and `Send`/`Sync` across `Spawn("m::fn:worker", mut_ref)` → `DataRaceHazard`.
6. `TelosBorrowChecker::check(mod, &imports)`:
   - Moving an imported `Public` `GlobalDecl` → `CannotMoveGlobal`.
   - Re-entrant nested `WithLock` on imported `Public` `GlobalDecl` mutex → `BorrowConflict`.
   - Moving an affine imported `struct` (containing `box<i32>` or `own<i32>`) twice → `UseAfterMove`.

- [ ] **Step 2: Run `test_telos_ir` and `test_telos_borrow` to verify failure**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_ir test_telos_borrow -j"$(nproc)"`
Expected: FAIL to compile (`Visibility`, `ImportDecl`, `ImportedSymbolTable` undefined).

- [ ] **Step 3: Implement `TelosIR` v0.5 AST, codecs, and `module_index.{hpp,cpp}`**

1. Add `Visibility`, `ImportDecl`, `visibility` fields, `TelosModule::imports`, `TelosPatch::{upsert_imports, remove_import_modules}`, `visibility_to_string`/`string_to_visibility`, `uses_v5_features`, and `split_qualified_name(std::string_view)` (`"alias::rest"` -> `{alias, rest}`) in `include/telos/ir.hpp` and `src/ir/ir.cpp`.
2. Update JSON/Lite3 codecs in `src/ir/codec_lite3.cpp` and S-expr codec in `src/ir/codec_sexpr.cpp` (rejecting nested `a::b::c`, enforcing `ir_version <= 5`, omitting default `vis`/`imports` for `ir_version <= 4`).
3. Create `include/telos/module_index.hpp` and `src/ir/module_index.cpp`:
   - `ImportedModuleView` holding non-owning/owned public `StructDecl`, `EnumDecl`, `GlobalDecl`, `FuncDecl` signature views + `module_name` + `interface_sha256`.
   - `ImportedSymbolTable` with lookup helpers (`find_struct`, `find_enum`, `find_global`, `find_func`, `resolve_qualified_type`).
   - `compute_interface_sha256(const TelosModule&)` using SHA-256 over canonical Lite3 encoding of a stripped interface-only projection (only `Public` structs/enums/globals-without-init/fn-signatures-without-body).
   - `resolve_topological_order(const std::vector<TelosModule>&)` using iterative 3-color Kahn/DFS cycle reporting.
   - `build_imported_symbol_table(...)` validating `UnknownImportModule`, `DuplicateImportAlias`, `UnknownImportedSymbol`, `VisibilityViolation` (when `symbols` explicitly lists a `Private` decl).

- [ ] **Step 4: Extend `TelosTypeChecker` and `TelosBorrowChecker` for cross-module imports**

1. `src/ir/typecheck.cpp`:
   - Add `const ImportedSymbolTable* imports = nullptr` default parameter on `TelosTypeChecker::check`.
   - Enforce `export_c == true => visibility == Public` (explicit `Private` on `export_c` emits `VisibilityViolation`).
   - Enforce `Public` functions/globals cannot mention `Private` local structs/enums in their public signature (`VisibilityViolation`).
   - Resolve qualified `"alias::..."` types (`Struct`/`Enum`), functions (`Call`/`Spawn`/`TestDecl`), and globals (`Expr::Var` / `WithLock` / `Atomic*`) against `imports`, checking `Visibility`, `effects`, `taint_role`, `typestate_op`, and `Send`/`Sync`.
   - Extend iterative 3-color type cycle DFS to traverse imported struct/enum fields safely.
2. `src/ir/borrow_check.cpp`:
   - Add `const ImportedSymbolTable* imports = nullptr` to `is_copy_type` and `TelosBorrowChecker::check`.
   - Recognize imported `GlobalDecl`s as immovable globals (`CannotMoveGlobal`) and track their qualified root lock IDs in nested `WithLock` scopes (`BorrowConflict`).
   - Resolve imported struct/enum copy-ness recursively via `imports`.

- [ ] **Step 5: Build & run `test_telos_ir` and `test_telos_borrow` + full CTest**

Run: `cmake --build /home/darkfell/dev/project_telos/build -j"$(nproc)" && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure`
Expected: 11/11 PASS, 0 warnings, zero LLVM/L3KVG in `libtelos_ir.a`.

- [ ] **Step 6: Commit**

```bash
git add CMakeLists.txt include/telos/ src/ir/ tests/test_telos_ir.cpp tests/test_telos_borrow.cpp
git commit -m "feat(telos): additive TelosIR v0.5 imports, visibility, ImportedSymbolTable & cross-module type/borrow checking"
```

---

### Task 2: Modular Cross-Module Z3 Verification & Whole-Workspace `InsightGraph` Stitching (`telos_verify`)

**Files:**
- Modify: `include/telos/vc_prover.hpp`
- Modify: `src/verify/vc_prover.cpp`
- Modify: `include/telos/graph_lower.hpp`
- Modify: `src/verify/graph_lower.cpp`
- Modify: `include/telos/verifier.hpp`
- Modify: `src/verify/verifier.cpp`
- Test: `tests/test_telos_vc.cpp`, `tests/test_telos_verify.cpp`

**Interfaces:**
- Consumes: Task 1's `ImportedSymbolTable`, `resolve_topological_order`, `compute_interface_sha256`, cross-module `TelosTypeChecker`/`TelosBorrowChecker`.
- Produces:
  - `struct FnProofCacheEntry { bool proved = false; size_t vc_checks_passed = 0; size_t loops_proved = 0; size_t slice_bounds_proved = 0; bool overflow_proved = false; bool loop_proved = false; };`
  - `struct IVcProofCache { virtual std::optional<FnProofCacheEntry> lookup(std::string_view key) const = 0; virtual void store(std::string_view key, const FnProofCacheEntry& entry) = 0; };`
  - `compute_fn_proof_key(const TelosModule&, const FuncDecl&, const TelosVerifyOptions&, const ImportedSymbolTable*)`
  - `TelosVcProver::verify_module(const TelosModule& mod, const VcProofOptions& opts = {}, const ImportedSymbolTable* imports = nullptr, IVcProofCache* cache = nullptr, size_t* cache_hits_out = nullptr, size_t* cache_misses_out = nullptr)`
  - `lower_to_insight_graph(const TelosModule& mod, uint32_t module_index = 0, const ImportedSymbolTable* imports = nullptr)`
  - `lower_workspace_to_insight_graph(const std::vector<TelosModule>& ordered_modules, const std::unordered_map<std::string, ImportedSymbolTable>& import_tables)`
  - `class VerifiedWorkspace` (private constructor + `friend class TelosVerifier`, holding ordered `VerifiedTelosModule`s, stitched workspace `InsightGraph`, `TelosVerificationReport`, cache hit/miss stats, and `ImportedSymbolTable`s)
  - `TelosVerifier::verify_with_imports(...)` and `TelosVerifier::verify_workspace(const std::vector<TelosModule>& modules, TelosVerifyOptions opts = {}, IVcProofCache* proof_cache = nullptr)`

- [ ] **Step 1: Write failing tests for modular cross-module Z3 proofs, proof cache hits/misses, and cross-module graph analyses**

Add tests in `tests/test_telos_vc.cpp` and `tests/test_telos_verify.cpp`:
1. **Modular Z3 contract proof**: Module `math` exports `fn:abs_pos` with `(requires (gt (var x) (i32 0))) (ensures (gt (var result) (i32 0)))`. Module `app` imports `math` and calls `"math::fn:abs_pos"`:
   - Calling with `x > 0` proves `ensures (gt (var result) (i32 0))` purely from `math`'s contract without `math`'s body.
   - Calling with unconstrained `x` fails with `PreconditionViolation` + concrete Z3 counterexample witness (`x <= 0`).
2. **In-memory `IVcProofCache` hook test**: First `verify_workspace` records `cache_misses > 0, cache_hits == 0`; second identical call records `cache_hits > 0, cache_misses == 0`; flipping `opts.strict_overflow_checks` changes `proof_key` and forces cache miss!
3. **Cross-module IFDS Taint**: Module `net` exports `fn:read_untrusted` (`TaintRole::Source`); module `db` imports `net` and passes return value directly to `extern:exec_sql` (`TaintRole::Sink`) → rejected with `TaintViolation`!
4. **Cross-module IDE Typestate**: Module `io` exports `fn:open_file` (`TypestateOp::Open`); module `app` calls `"io::fn:open_file"` and forgets to close → rejected with `TypestateViolation`!
5. **Cross-module Stage 3c `ConcurrencyAnalyzer` Deadlock**: Module `locks` exports `Public` `g:mtx_a` and `g:mtx_b` (`mutex<i64>`). Module `worker_ab` locks `locks::g_mtx_a` then `locks::g_mtx_b`; module `worker_ba` locks `locks::g_mtx_b` then `locks::g_mtx_a` → `TelosVerifier::verify_workspace` rejects with `ConcurrencyViolation` (`DeadlockCycle`)!

- [ ] **Step 2: Run `test_telos_vc` and `test_telos_verify` to verify failure**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_vc test_telos_verify -j"$(nproc)"`
Expected: FAIL to compile (`IVcProofCache`, `verify_workspace`, `VerifiedWorkspace` undefined).

- [ ] **Step 3: Extend `TelosVcProver` with imported contracts & `IVcProofCache`**

In `include/telos/vc_prover.hpp` and `src/verify/vc_prover.cpp`:
1. Register imported `StructDecl` and `EnumDecl` Z3 sorts under qualified `"alias::TypeName"` keys before verifying functions.
2. When lowering `ExprKind::Call` whose `callee_id` is qualified `"alias::fn:..."`: look up signature in `imports`, verify each `callee.requires_exprs` (substituting callee params + qualifying any struct/enum/global names inside `callee`'s contract with `"alias::"`), havoc any `MutRef`/`MutSlice` args, and assume `callee.ensures_exprs` on a fresh symbolic return variable!
3. Implement `compute_fn_proof_key(...)` using SHA-256 (`"telos.proof.v1" || TELOS_VERSION || opts || canonical_lite3(fn) || local decls || sorted(import.alias, iface_sha256)`).
4. Before solving each function's VCs, consult `cache->lookup(key)`: if hit and `entry.proved`, record cached counts + `overflow_proved`/`loop_proved` flags and increment `*cache_hits_out`; on miss, solve normally and call `cache->store(key, entry)` ONLY when `fn_checks_failed == 0`.

- [ ] **Step 4: Implement module-namespaced `GraphLowerer` & `TelosVerifier::verify_workspace`**

1. `src/verify/graph_lower.cpp`:
   - Namespace local `NodeId` allocation by `module_index` (`(uint64_t{module_index} << 32) | next_local_id++`).
   - Implement `lower_workspace_to_insight_graph`: lower each module into a shared `InsightGraph` (with qualified symbol keys `"<mod>::<id>"`), then stitch cross-module `CALLS`, `PARAM_BINDING`, `RETURNS`, `USES`, and `POINTS_TO` edges for imported functions and globals (including cross-module `ref<mutex<T>>` lock alias resolution).
2. `include/telos/verifier.hpp` & `src/verify/verifier.cpp`:
   - Add `TelosVerifier::verify_with_imports(mod, imports, opts, proof_cache)`.
   - Add `VerifiedWorkspace` (private constructor, `friend class TelosVerifier`) and `TelosVerifier::verify_workspace(modules, opts, proof_cache)`:
     - Runs `resolve_topological_order` (fails closed with `CircularModuleImport`).
     - Builds `ImportedSymbolTable` per module.
     - Runs per-module `TelosTypeChecker`, `TelosBorrowChecker`, and modular `TelosVcProver` (with `proof_cache`).
     - Stitches whole-workspace `InsightGraph` and runs unmodified `insight_analysis` passes: IFDS Uninit, IFDS Taint (`strict_taint`), IDE Typestate (`strict_typestate`), Stage 3c `ConcurrencyAnalyzer` (`strict_concurrency`), Z3 `SMTPathVerifier` (`strict_dead_branches`), and `GraphStatsAnalyzer` (`strict_dead_code`, seeding `export_c`, `main`, and all `TestDecl` targets across all modules).
     - Runs `TelosTestEngine` $T \models S$ and path coverage across workspace tests.

- [ ] **Step 5: Build & run all CTest suites + verify zero LLVM / zero L3KVG in `libtelos_verify.a`**

Run: `cmake --build /home/darkfell/dev/project_telos/build -j"$(nproc)" && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure && ! nm -u /home/darkfell/dev/project_telos/build/libtelos_verify.a | grep -iE 'llvm|l3kvg'`
Expected: 11/11 PASS, 0 warnings, zero LLVM/L3KVG symbols in `libtelos_verify.a`.

- [ ] **Step 6: Commit**

```bash
git add include/telos/ src/verify/ tests/test_telos_vc.cpp tests/test_telos_verify.cpp
git commit -m "feat(telos): modular cross-module Z3 proofs, proof cache hook & whole-workspace InsightGraph verification"
```

---

### Task 3: Graph-Native Transactional Refactoring Library (`telos_refactor` — Zero LLVM, Zero `l3kvg`)

**Files:**
- Create: `include/telos/refactor.hpp`
- Create: `src/refactor/refactor_symbols.cpp`
- Create: `src/refactor/refactor_functions.cpp`
- Create: `src/refactor/refactor_graph.cpp`
- Create: `tests/test_telos_refactor.cpp`
- Modify: `CMakeLists.txt` (add `telos_refactor` static lib + `test_telos_refactor` CTest #12)

**Interfaces:**
- Consumes: `TelosModule`, `TelosPatch`, `WorkspacePatch` (defined in `include/telos/module_index.hpp` in Task 1 so `telos_refactor` and `telos_workspace` share one canonical type), `TelosVerifier::verify_workspace`, `insight::ModRefClusterer`, `insight::GraphStatsAnalyzer`.
- Produces:
  - `struct ClusterRecommendation { std::string suggested_name; std::vector<std::string> member_globals_or_types; std::vector<std::string> member_functions; };`
  - `struct RefactorResult { bool ok = false; WorkspacePatch patch; std::vector<std::string> summary; std::vector<ClusterRecommendation> clusters; std::vector<dendron::synth::RepairDiagnostic> diagnostics; };`
  - `class TelosRefactorEngine`:
    - `rename_symbol(const std::vector<TelosModule>& mods, const RenameSymbolRequest& req)`
    - `move_symbol(const std::vector<TelosModule>& mods, const MoveSymbolRequest& req)`
    - `extract_function(const std::vector<TelosModule>& mods, const ExtractFunctionRequest& req)`
    - `inline_function(const std::vector<TelosModule>& mods, const InlineFunctionRequest& req)`
    - `dead_code_elimination(const std::vector<TelosModule>& mods, const DeadCodeElimRequest& req)`
    - `modref_cluster(const VerifiedWorkspace& ws, size_t min_cluster_size = 2)`

- [ ] **Step 1: Write failing test suite `tests/test_telos_refactor.cpp`**

Cover every operation's happy path + fail-closed guards + post-refactor `TelosVerifier::verify_workspace` proof:
1. `rename_symbol`: rename `fn:helper`, `struct:Point`, and `g:counter` across 3 modules → all `ImportDecl::symbols`, qualified calls, type annotations, `StructInit`/`Match`, and `TestDecl` updated; `verify_workspace` passes. Reject duplicate collision; reject renaming `export_c` unless `allow_export_c_rename == true`.
2. `move_symbol`: move `fn:compute` + `struct:Config` from `mod_a` to `mod_b` with downstream `mod_c` calling it → auto-adds `ImportDecl`, rewrites callers, `verify_workspace` passes. Reject a move that creates a `CircularModuleImport`.
3. `extract_function`: extract `body[1..3]` into `fn:step` with 2 free inputs + 1 live-out local → generates typed helper with exact union of `EffectBits` and replaces slice with call; `verify_workspace` passes. Reject slice with `>= 2` mutated live-out locals or mid-slice `return` with `RefactorPreconditionFailed`.
4. `inline_function`: inline helper whose local `tmp` shadows caller's local `tmp` → alpha-renames to `__inl_0_tmp`, evaluates args once, deletes unused helper when `remove_if_unused = true`; `verify_workspace` passes. Reject direct/mutual recursion and `extern` functions.
5. `dead_code_elimination`: prunes unreachable `Private` functions, unused `Private` structs/enums/globals, and dead `ImportDecl` entries while preserving `export_c`, `main`, and `TestDecl` targets; `verify_workspace` passes.
6. `modref_cluster`: given a module with two disjoint `(global_a, fn_a1, fn_a2)` and `(global_b, fn_b1, fn_b2)` clusters, returns structured `ClusterRecommendation` entries naming both groups!

- [ ] **Step 2: Register `telos_refactor` and `test_telos_refactor` in `CMakeLists.txt` and verify failure**

Run: `cmake -S /home/darkfell/dev/project_telos -B /home/darkfell/dev/project_telos/build && cmake --build /home/darkfell/dev/project_telos/build --target test_telos_refactor`
Expected: FAIL (`include/telos/refactor.hpp` not implemented yet).

- [ ] **Step 3: Implement `refactor_symbols.cpp` (`rename_symbol`, `move_symbol`)**

Implement exhaustive recursive AST rewriters over `Expr`, `Stmt`, `TelosType`, `FuncDecl`, `GlobalDecl`, `StructDecl`, `EnumDecl`, `TestDecl`, and `ImportDecl` (handling both unqualified local refs and qualified `"alias::..."` refs across all modules in the workspace). Validate collisions, `export_c` guard, visibility promotion on cross-module move, and topological acyclicity before returning `WorkspacePatch`.

- [ ] **Step 4: Implement `refactor_functions.cpp` (`extract_function`, `inline_function`)**

1. `extract_function`: run `TelosTypeChecker` / local type environment walk up to `stmt_start`, compute `free_in` (variables read in `[stmt_start, stmt_end)` bound before `stmt_start`), `mutated_in` (variables assigned/mutated in slice that are read after `stmt_end`), reject `mutated_in.size() > 1` or any `StmtKind::Return` inside `[stmt_start, stmt_end)`, compute union of `EffectBits` across slice expressions/calls, construct `Private` `FuncDecl`, and emit a `TelosPatch` upserting both the new helper and modified caller.
2. `inline_function`: check non-extern & non-recursive (DFS over call graph) & single-exit/tail-return structure; alpha-rename callee params & locals (`__inl_<seq>_<name>`); hoist call arguments into fresh `Let` statements before splicing; substitute into caller; optionally remove unused private callee.

- [ ] **Step 5: Implement `refactor_graph.cpp` (`dead_code_elimination`, `modref_cluster`)**

1. `dead_code_elimination`: build workspace reachability graph seeded from all `export_c`, `main`, and `TestDecl::target_fn_id` symbols across all modules (traversing `Call`, `Spawn`, `Global` refs, and `TelosType` struct/enum reachability); emit `WorkspacePatch` removing unreachable private declarations and dead `ImportDecl`s.
2. `modref_cluster`: invoke `insight::ModRefClusterer::cluster_classes(ws.graph())`, reverse-map each returned `NodeId` via `ws.node_id_to_symbol_info()`, filter by `min_cluster_size`, and emit deterministic sorted `ClusterRecommendation`s.

- [ ] **Step 6: Build & run `test_telos_refactor` + verify zero LLVM/L3KVG + commit**

Run: `cmake --build /home/darkfell/dev/project_telos/build -j"$(nproc)" && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure && ! nm -u /home/darkfell/dev/project_telos/build/libtelos_refactor.a | grep -iE 'llvm|l3kvg'`
Expected: 12/12 PASS, 0 warnings, zero LLVM/L3KVG in `libtelos_refactor.a`.

```bash
git add CMakeLists.txt include/telos/refactor.hpp include/telos/module_index.hpp src/refactor/ tests/test_telos_refactor.cpp
git commit -m "feat(telos): add zero-LLVM telos_refactor library (rename, move, extract, inline, DCE, modref_cluster)"
```

---

### Task 4: Persistent `l3kvg` Workspace Engine (`telos_workspace` — Zero LLVM, Zero Clang)

**Files:**
- Create: `include/telos/workspace.hpp`
- Create: `src/workspace/manifest.cpp`
- Create: `src/workspace/l3kvg_store.cpp`
- Create: `src/workspace/workspace.cpp`
- Create: `tests/test_telos_workspace.cpp`
- Modify: `CMakeLists.txt` (add `L3KVG_ROOT` detection mirroring `project_insight/CMakeLists.txt`, `telos_workspace` static library, `test_telos_workspace` CTest #13)

**Interfaces:**
- Consumes: `telos_refactor`, `telos_verify`, prebuilt `l3kvg::Engine` (`${L3KVG_ROOT}/build/libl3kvg_engine.a` + `libl3kv_engine.a` + `dendron_lens_lite3` + `dendron_active_lite3` + `lite3-cpp` + `xxhash` + `zstd` + `zmq`).
- Produces:
  - `struct WorkspaceManifest` (`schema_version = 1`, `workspace_name`, `default_format`, `modules[] {name, path}`, `build {opt_level, cpu, artifact_kind}`) + `load_workspace_manifest` / `save_workspace_manifest_atomic` / `find_workspace_root`.
  - `class IWorkspaceStore` + `class L3KVGWorkspaceStore` storing `meta:workspace`, `mod:<name>`, `sym:<mod>::<id>`, `proof:<key>`, `obj:<mod>`, and whole-workspace `InsightGraph` nodes/edges in `.telos_ws/l3kvg/`.
  - `struct WorkspaceBlastRadius`, `struct WorkspaceStatus`, `struct WorkspaceVerifyOutcome`, `struct WorkspacePatchOutcome`, `struct WorkspaceRefactorOutcome`.
  - `class TelosWorkspace`:
    - `static init(const std::filesystem::path& dir, std::string name, std::string format = "sexpr")`
    - `static open(const std::filesystem::path& dir)`
    - `sync(bool force_rebuild = false)`
    - `status() const`
    - `verify(TelosVerifyOptions opts = {})`
    - `apply_and_verify_patch(const WorkspacePatch& patch, TelosVerifyOptions opts = {}, bool dry_run = false)`
    - `run_refactor(const RefactorRequest& req, TelosVerifyOptions opts = {}, bool dry_run = false)`
    - `lookup_cached_obj(const std::string& mod_name, const std::string& obj_key) const` & `record_cached_obj(...)`

- [ ] **Step 1: Write failing test suite `tests/test_telos_workspace.cpp`**

Test all critical persistence, caching, transactional, and cross-module invariants:
1. `TelosWorkspace::init` creates `telos.workspace.json`, adds `.telos_ws/` to `.gitignore`, and initializes `.telos_ws/l3kvg/`.
2. Multi-module `apply_and_verify_patch` adds `core.telos` + `app.telos` (importing `core`) atomically → files written in canonical S-expr format, `l3kvg` `epoch` increments, `status()` reports topological order `[core, app]`.
3. **Persistence across close & reopen**: destroy `TelosWorkspace`, reopen same directory → `verify()` achieves 100% Z3 proof cache hits (`cache_hits > 0, cache_misses == 0`) directly from persisted `l3kvg`!
4. **Cold-start Git rebuild**: `std::filesystem::remove_all(ws_dir / ".telos_ws")` → `TelosWorkspace::open(ws_dir)` + `sync()` cleanly rebuilds `.telos_ws/l3kvg/` from Git `.telos` files with identical `interface_sha256` and verified status.
5. **Body-only edit vs. interface edit invalidation**:
   - Editing `core`'s function *body* (without changing its `Public` signature/contracts) keeps `core`'s `interface_sha256` identical → `app`'s functions remain Z3 proof cache hits!
   - Tightening `core`'s `Public` `requires` changes `core`'s `interface_sha256` → invalidates `app`'s Z3 proof cache (fail-closed!) and catches newly broken call in `app` with rollback!
6. **Zero-damage transactional rollback**: Submit a failing `WorkspacePatch` (type error, Z3 contract violation, or cross-module AB/BA `DeadlockCycle`) → returns `ok == false` + `RepairDiagnostic`s + `WorkspaceBlastRadius`, AND confirms on-disk `.telos` files and `l3kvg` epoch are byte-for-byte unchanged!
7. **Transactional `run_refactor`**: Execute `rename_symbol`, `move_symbol`, `extract_function`, `inline_function`, `dead_code_elimination`, and `modref_cluster` through `TelosWorkspace::run_refactor` (both `dry_run = true` and committed).

- [ ] **Step 2: Configure `L3KVG_ROOT` & `telos_workspace` in `CMakeLists.txt` and verify failure**

Mirror `project_insight/CMakeLists.txt:138-229` cleanly for `telos_workspace` ONLY (so `telos_ir`, `telos_verify`, `telos_refactor`, `telos_llvm` never see `L3KVG_ROOT` headers or libs). Link `telos_workspace` against `telos_refactor`, `telos_verify`, `dendron_lens_lite3`, `dendron_active_lite3`, `lite3-cpp`, prebuilt `libl3kvg_engine.a`, `libl3kv_engine.a`, `libconveyor.a`, `libxxhash.a`, `libzstd.a`, `liblite3client.a`, `zmq`, `Threads::Threads`.

Run: `cmake -S /home/darkfell/dev/project_telos -B /home/darkfell/dev/project_telos/build && cmake --build /home/darkfell/dev/project_telos/build --target test_telos_workspace`
Expected: CMake finds `Native L3KVG found at .../l3kvg`; compilation fails because `workspace.hpp` is not implemented yet.

- [ ] **Step 3: Implement `manifest.cpp` and `l3kvg_store.cpp`**

1. `src/workspace/manifest.cpp`: JSON serialization/validation for `telos.workspace.json`, upward `find_workspace_root()`, `.gitignore` idempotent `.telos_ws/` entry helper, and atomic file writer (`write_file_atomic`: write to `.tmp.<pid>.<seq>`, `fsync`, `rename`).
2. `src/workspace/l3kvg_store.cpp`: Implement `L3KVGWorkspaceStore` wrapping `std::unique_ptr<l3kvg::Engine>`:
   - KV reads/writes via `engine_->get_store()->get(...)` / `put(...)` (or `put_system_key` / `scan_kv_prefix`) storing Lite3-serialized `meta:workspace`, `mod:<name>`, `sym:<mod>::<id>`, `proof:<key>`, `obj:<mod>`.
   - Graph persistence via `engine_->put_node(...)` and `engine_->add_edge(...)` + `engine_->flush()`.
   - Implements `IVcProofCache` adapter directly over `proof:<key>` entries in `l3kvg`!

- [ ] **Step 4: Implement `src/workspace/workspace.cpp` (`TelosWorkspace`)**

Implement `init`, `open`, `sync`, `status`, `verify`, `apply_and_verify_patch`, `run_refactor`, `compute_obj_cache_key`, `lookup_cached_obj`, `record_cached_obj`:
- `sync()` hashes each on-disk `.telos`/`.telos.json` file, compares with `mod:<name>`'s `source_sha256` in `l3kvg`, re-parses only modified modules (or all modules when `force_rebuild` or `.telos_ws/` is freshly created), and updates `l3kvg`.
- `apply_and_verify_patch()` applies edits in memory → checks acyclicity → computes dirty module cone via `interface_sha256` diff → runs `TelosVerifier::verify_workspace(..., &l3kvg_proof_cache)` → computes cross-module `SDGSlicer` `WorkspaceBlastRadius` → on `ok && !dry_run`, atomically writes updated `.telos`/manifest files and flushes updated blobs/graph/caches to `l3kvg`.

- [ ] **Step 5: Build & run all 13 CTest suites + verify zero Clang/LLVM boundaries + commit**

Run: `cmake --build /home/darkfell/dev/project_telos/build -j"$(nproc)" && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure && ! nm -u /home/darkfell/dev/project_telos/build/libtelos_workspace.a | grep -i llvm && ! nm -u /home/darkfell/dev/project_telos/build/libtelos_llvm.a | grep -i l3kvg`
Expected: 13/13 PASS, 0 warnings, strict isolation checks PASS.

```bash
git add CMakeLists.txt include/telos/workspace.hpp src/workspace/ tests/test_telos_workspace.cpp
git commit -m "feat(telos): add persistent l3kvg telos_workspace engine with Z3 proof cache & transactional WorkspacePatch"
```

---

### Task 5: Incremental Multi-Module LLVM 18 Lowering, Native Linking & Multi-Module ORC LLJIT (`telos_llvm`)

**Files:**
- Modify: `include/telos/llvm_codegen.hpp`
- Modify: `src/codegen/llvm_codegen_internal.hpp`
- Modify: `src/codegen/llvm_abi.cpp`
- Modify: `src/codegen/llvm_lower.cpp`
- Modify: `src/codegen/llvm_driver.cpp`
- Modify: `src/codegen/c_header_emitter.cpp`
- Test: `tests/test_telos_llvm.cpp` (keeps `test_telos_workspace` 100% zero-LLVM!)

**Interfaces:**
- Consumes: Task 1's `ImportedSymbolTable`, Task 2's `VerifiedWorkspace` & `VerifiedTelosModule`, plain object paths (so `telos_llvm` stays **100% zero-`l3kvg`**!).
- Produces:
  - `struct ImportedModuleProofHints { std::unordered_set<std::string> overflow_proved_fn_ids; std::unordered_set<std::string> loops_proved_fn_ids; };`
  - `TelosLlvmBackend::emit_module_object(const VerifiedTelosModule& verified, const ImportedSymbolTable* imports, const std::unordered_map<std::string, ImportedModuleProofHints>* import_hints, const std::string& obj_path, const CodegenOptions& opts = {})`
  - `TelosLlvmBackend::link_objects_to_executable(const std::vector<std::string>& obj_paths, const std::string& exe_path)`
  - `TelosLlvmBackend::link_objects_to_static_lib(const std::vector<std::string>& obj_paths, const std::string& lib_path)`
  - `TelosLlvmBackend::emit_workspace_c_header(const VerifiedWorkspace& ws)`
  - `TelosLlvmBackend::run_workspace_tests_jit(const VerifiedWorkspace& ws, const CodegenOptions& opts = {})`
  - `TelosLlvmBackend::run_workspace_jit(const VerifiedWorkspace& ws, std::string_view entry_module, std::string_view entry_fn = "main", const CodegenOptions& opts = {})`

- [ ] **Step 1: Write failing multi-module LLVM/linking/LLJIT tests**

Add tests in `tests/test_telos_llvm.cpp` (keeping `test_telos_workspace` strictly zero-LLVM; the `telos_workspace` + `telos_llvm` incremental `.o` cache hit test lives in `tests/test_telos_e2e.cpp` in Task 6):
1. **Multi-module native ELF executable (`-pthread`)**:
   - Module `shared_state` defines `Public` `GlobalDecl g:total (mutex<i64>, 0)` + `Public` `fn:add_locked`.
   - Module `workers` imports `shared_state` and exports `fn:worker_loop`.
   - Module `main_app` imports `shared_state` & `workers`, spawns 4 threads calling `workers::fn:worker_loop`, joins all 4, verifies `total == 100000`, prints `"OK 100000"` via `puts`, returns `0`.
   - Emit per-module `.o` files (reusing cached `.o` when unmodified!), link via `link_objects_to_executable`, execute binary → stdout `"OK 100000\n"`, exit `0`!
2. **Static library `.a` + unified C11/C++20 `.h` C-harness parity**:
   - Compile 2-module library (`geometry` + `metrics`) to `libgeom.a` + `geom.h`, compile a real C11 and C++20 harness with `cc`/`c++` linking `libgeom.a -pthread`, execute and assert exact return values.
3. **Multi-module ORC LLJIT `run_workspace_tests_jit`**:
   - Run `TestDecl`s in `app` targeting functions that call into `math` (and `TestDecl`s across both modules) in one LLJIT instance → 100% PASS.
4. **Per-module `.o` emission & relinking**:
   - Emit separate `.o` files for `shared_state`, `workers`, and `main_app` via `emit_module_object`, then relink without re-emitting `shared_state.o` after editing only `main_app`!

- [ ] **Step 2: Run targeted test to verify failure**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_llvm -j"$(nproc)"`
Expected: FAIL to compile (new multi-module `TelosLlvmBackend` entrypoints undefined).

- [ ] **Step 3: Implement deterministic cross-module mangling, external decls & attribute propagation (`llvm_abi.cpp`, `llvm_lower.cpp`)**

1. Add `mangle_internal_fn(module_name, fn_name)` -> `"__telos_m_" + sanitize(module_name) + "_" + fn_name` and `mangle_global(module_name, global_name)` -> `"__telos_g_" + sanitize(module_name) + "_" + global_name`.
   - `export_c == true`: exact C name `fn.name`, `ExternalLinkage`.
   - `export_c == false && visibility == Public`: mangled name, `ExternalLinkage`.
   - `visibility == Private` (in `ir_version >= 5`): mangled name, `InternalLinkage`. (For `ir_version <= 4` single-module builds, preserve exact existing linkage so the M1 Clang-18 Hello World bit-for-bit parity gate stays 100% identical!)
2. For each `ImportDecl` in `imports`:
   - Lower imported `StructDecl` and `EnumDecl` LLVM types under `"alias::TypeName"`.
   - Emit `llvm::GlobalVariable` external declarations (`ExternalLinkage`, no initializer) for imported `GlobalDecl`s using `mangle_global(imported.module_name, g.name)`.
   - Emit `llvm::Function` external declarations (`ExternalLinkage`) for imported `FuncDecl`s using exact C name (if `export_c`) or `mangle_internal_fn(imported.module_name, fn.name)`, attaching proven attributes (`noalias nonnull`, `readonly nonnull` when non-interior-mutable, `nounwind`, `memory(none)`/`willreturn` when `Pure` & in `import_hints->loops_proved_fn_ids`).
3. Update `lower_expr` (`Call`, `Spawn`, `Var`, `StructInit`, `EnumInit`, `FieldGet`) and `lower_place_ptr` (`WithLock`, `Atomic*`) to resolve qualified `"alias::..."` references seamlessly against the declared external LLVM functions/globals/types.

- [ ] **Step 4: Implement multi-module linker, unified header emitter & multi-module LLJIT (`llvm_driver.cpp`, `c_header_emitter.cpp`)**

1. `link_objects_to_executable(obj_paths, exe_path)`: fork/exec `cc <obj1> <obj2> ... -pthread -o <exe_path>` (safe `execvp` argv vector, zero shell injection!).
2. `link_objects_to_static_lib(obj_paths, lib_path)`: remove stale `lib_path` if present, fork/exec `ar rcs <lib_path> <obj1> <obj2> ...`.
3. `emit_workspace_c_header(ws)`: emit single include guard, topologically ordered deduplicated `struct`/`enum`/`slice`/`mut_slice` typedefs, and all `export_c` prototypes across every module in `ws` (C11 + C++20 `extern "C"` safe).
4. `run_workspace_tests_jit(ws, opts)` & `run_workspace_jit(ws, ...)`: create one `llvm::orc::LLJIT`, lower each module in topological order and add its `ThreadSafeModule` to the same `MainJITDylib`, then compile/run all workspace test thunks or `entry_fn` natively in-process!

- [ ] **Step 5: Build & run all 13 CTest suites + verify M1 Parity Gate + zero L3KVG in `libtelos_llvm.a` + commit**

Run: `cmake --build /home/darkfell/dev/project_telos/build -j"$(nproc)" && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure && ! nm -u /home/darkfell/dev/project_telos/build/libtelos_llvm.a | grep -i l3kvg`
Expected: 13/13 PASS, 0 warnings, M1 3-Layer Parity Gate PASS, zero `l3kvg` in `libtelos_llvm.a`.

```bash
git add include/telos/llvm_codegen.hpp src/codegen/ tests/test_telos_llvm.cpp tests/test_telos_workspace.cpp
git commit -m "feat(telos): incremental multi-module LLVM 18 .o emission, ELF/.a/.h linking & multi-module ORC LLJIT"
```

---

### Task 6: CLI `telos ws`, Warm 15-Tool `--stdio` MCP Server, Portable Antigravity Plugin (`plugin/telos/`) & `v0.5.0` Docs

**Files:**
- Create: `src/cli/cli_workspace.cpp`
- Create: `plugin/install.sh`
- Create: `plugin/telos/plugin.json`
- Create: `plugin/telos/mcp_config.json`
- Create: `plugin/telos/rules/AGENTS.md`
- Create: `plugin/telos/skills/telos-spec-first/SKILL.md`
- Create: `plugin/telos/skills/telos-repair-loop/SKILL.md`
- Create: `plugin/telos/skills/telos-completeness-gate/SKILL.md`
- Create: `plugin/telos/skills/telos-workspace-refactor/SKILL.md`
- Modify: `CMakeLists.txt` (bump version to `0.5.0`, add `src/cli/cli_workspace.cpp`, link `telos_workspace` to `telos` and `test_telos_e2e`)
- Modify: `src/cli/main.cpp`, `src/cli/cli_common.hpp`, `src/cli/cli_commands.cpp`, `src/cli/mcp_server.cpp`
- Modify: `src/ir/ir.cpp`, `src/ir/codec_sexpr.cpp` (update `telos://schema` and `telos://sexpr-grammar` for v0.5)
- Modify: `tests/test_telos_e2e.cpp`
- Modify: `README.md`

**Interfaces:**
- Consumes: `TelosWorkspace` (Task 4), `TelosRefactorEngine` (Task 3), multi-module `TelosLlvmBackend` (Task 5).
- Produces:
  - CLI: `telos ws <init|sync|status|verify|build|test|patch|refactor>`
  - MCP (15 tools total): `telos_ws_status`, `telos_ws_verify`, `telos_ws_patch`, `telos_ws_build`, `telos_ws_refactor` with warm in-process `TelosWorkspace` cache keyed by canonical workspace path.
  - Portable Antigravity plugin `plugin/telos/` + non-mutating `plugin/install.sh`.

- [ ] **Step 1: Write failing E2E tests in `tests/test_telos_e2e.cpp`**

Add comprehensive E2E tests:
1. **CLI `telos ws` full lifecycle**: `telos ws init` → `telos ws patch` (adds `math` + `app` modules) → `telos ws status` → `telos ws verify` → `telos ws refactor rename` → `telos ws refactor cluster` → `telos ws test` → `telos ws build --emit-exe` + `--emit-lib` + `--emit-header` → run built ELF executable and verify output + exit `0`; delete `.telos_ws/` → `telos ws sync` → `telos ws verify` still passes!
2. **Persistent `--stdio` MCP 15-tool warm workspace loop**: Spawn `telos mcp --stdio --allow-unkeyed`:
   - `tools/list` returns all 15 tools (10 existing + 5 `telos_ws_*`).
   - Run `telos_ws_status` → `telos_ws_patch` (failing patch -> rollback verified) → `telos_ws_patch` (valid patch -> commit) → `telos_ws_verify` (confirm warm proof cache hit on second call!) → `telos_ws_refactor` (`extract_function` + `modref_cluster`) → `telos_ws_build` (`run_tests: true` + `emit_exe`) with zero stdout corruption!
3. **Antigravity plugin integrity test**: Validate `plugin/telos/plugin.json` and `plugin/telos/mcp_config.json` parse as valid JSON with required keys (`name`, `mcpServers.telos.command`), `plugin/telos/rules/AGENTS.md` exists and is non-empty, and all 4 `plugin/telos/skills/*/SKILL.md` files have valid YAML frontmatter (`name:` + `description:`).

- [ ] **Step 2: Run `test_telos_e2e` to verify failure**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_e2e -j"$(nproc)" && /home/darkfell/dev/project_telos/build/test_telos_e2e`
Expected: FAIL (`ws` subcommand unknown, 10 tools instead of 15, `plugin/telos/` missing).

- [ ] **Step 3: Implement `src/cli/cli_workspace.cpp` & wire `telos ws` into `main.cpp`/`cli_commands.cpp`**

Implement `cmd_workspace(int argc, char** argv)` handling all 8 actions (`init`, `sync`, `status`, `verify`, `build`, `test`, `patch`, `refactor`) with consistent JSON output and exit codes (`0`/`1`/`2`), plus a shared `build_workspace_with_cache(TelosWorkspace& ws, const WorkspaceBuildRequest& req)` helper that checks `ws.lookup_cached_obj(...)`, invokes `TelosLlvmBackend::emit_module_object(...)` ONLY for cache misses, records `.o` entries in `l3kvg`, and calls `link_objects_to_executable` / `link_objects_to_static_lib` / `emit_workspace_c_header` / `run_workspace_tests_jit`.

- [ ] **Step 4: Extend `src/cli/mcp_server.cpp` with warm workspace cache & 5 `telos_ws_*` tools**

1. Add `std::unordered_map<std::string, std::unique_ptr<TelosWorkspace>> open_workspaces_` on the MCP server session, opening & auto-syncing workspaces on demand by canonical path.
2. Register `telos_ws_status`, `telos_ws_verify`, `telos_ws_patch`, `telos_ws_build`, and `telos_ws_refactor` in `tools/list` and `tools/call` (using POSIX stdout capture around `telos_ws_build` `run_tests` so protocol framing on `stdout` is never corrupted).
3. Update `telos://schema` (`src/ir/ir.cpp`) and `telos://sexpr-grammar` (`src/ir/codec_sexpr.cpp`) to document `ir_version: 5`, `ImportDecl`, `Visibility`, and qualified `"alias::..."` syntax.

- [ ] **Step 5: Author portable Antigravity plugin (`plugin/telos/`) & `plugin/install.sh`**

Create:
- `plugin/telos/plugin.json`
- `plugin/telos/mcp_config.json` (`"command": "telos", "args": ["mcp", "--stdio", "--allow-unkeyed"]`)
- `plugin/telos/rules/AGENTS.md` (concise mandatory invariants: Git `.telos` source of truth, never edit `.telos_ws/`, always verify via `telos_ws_patch`/`telos_ws_refactor`)
- `plugin/telos/skills/telos-spec-first/SKILL.md`
- `plugin/telos/skills/telos-repair-loop/SKILL.md`
- `plugin/telos/skills/telos-completeness-gate/SKILL.md`
- `plugin/telos/skills/telos-workspace-refactor/SKILL.md`
- `plugin/install.sh` (`chmod +x`; symlinks `plugin/telos` → `~/.gemini/config/plugins/telos` and symlinks `build/telos` → `~/.local/bin/telos` without modifying any Git-tracked file).

- [ ] **Step 6: Update `README.md` to `v0.5.0` & run full cross-repo verification + commit**

Update [README.md](file:///home/darkfell/dev/project_telos/README.md): version `v0.5.0`, architecture diagram showing `telos_workspace` + `telos_refactor`, 13 CTest suites table, `telos ws` CLI quickstart, 15 MCP tools table, Antigravity plugin install guide, and Roadmap marking **Milestone 5a (`v0.5.0`) — Delivered** and **Milestone 5b — Next**.

Run full verification suite:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j"$(nproc)" \
  && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure \
  && (! ldd /home/darkfell/dev/project_telos/build/telos | grep -i clang && echo "ZERO_CLANG_IN_TELOS: PASS") \
  && (! nm -u /home/darkfell/dev/project_telos/build/libtelos_verify.a /home/darkfell/dev/project_telos/build/libtelos_refactor.a /home/darkfell/dev/project_telos/build/libtelos_workspace.a | grep -i llvm && echo "ZERO_LLVM_IN_NON_LLVM_LIBS: PASS") \
  && (! nm -u /home/darkfell/dev/project_telos/build/libtelos_ir.a /home/darkfell/dev/project_telos/build/libtelos_verify.a /home/darkfell/dev/project_telos/build/libtelos_refactor.a /home/darkfell/dev/project_telos/build/libtelos_llvm.a | grep -i l3kvg && echo "ZERO_L3KVG_OUTSIDE_WORKSPACE: PASS") \
  && /home/darkfell/dev/project_insight/build/insight_tests
```
Expected: 13/13 `project_telos` CTest PASS (0 warnings), all 3 boundary checks PASS, `project_insight` 478/478 tests PASS, sibling repos untouched.

```bash
git add CMakeLists.txt src/ plugin/ tests/test_telos_e2e.cpp README.md
git commit -m "feat(telos): add telos ws CLI, 5 warm MCP workspace tools, portable Antigravity plugin & v0.5.0 docs"
```
