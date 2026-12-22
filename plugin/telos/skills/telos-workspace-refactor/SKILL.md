---
name: telos-workspace-refactor
description: Graph-native multi-module decomposition and hygiene using modref_cluster, move_symbol, extract_function, inline_function, rename_symbol, and dead_code_elimination.
---

# Telos Workspace Refactoring

Use this skill to decompose monolithic modules, rename or relocate symbols safely across module boundaries, extract/inline helpers, and prune dead code using `telos_ws_refactor` (or `telos ws refactor`).

Every mutating refactor computes an exact `WorkspacePatch` from the stitched `InsightGraph` and runs the full pre-commit verification barrier before committing—rolling back with zero disk or `l3kvg` mutations if any proof, borrow, taint, typestate, or concurrency check fails.

## Recommended Workflow

### 1. Discover Natural Module Boundaries (`modref_cluster`)
- Call `telos_ws_refactor` with `op: "modref_cluster"`, `min_cluster_size: 2`.
- This non-mutating advisory pass runs `insight::ModRefClusterer` over the stitched workspace `InsightGraph` and returns ranked `clusters` (`suggested_name`, `member_globals_or_types`, `member_functions`) grouped by shared state and call coupling.

### 2. Relocate Cohesive Clusters (`move_symbol`)
- Create a destination module (if needed) via `telos_ws_patch` (`add_modules`).
- Preview each move with `op: "move_symbol"`, `from_module`, `to_module`, `symbol_id_or_name`, `dry_run: true` to inspect `WorkspaceBlastRadius`.
- Commit with `dry_run: false`: `move_symbol` automatically promotes referenced private helpers if needed, adds `ImportDecl`s, rewrites all qualified call/type references across every importing module, and fails closed if the move would introduce a `CircularModuleImport`.

### 3. Factor & Simplify Functions (`extract_function` / `inline_function`)
- **`extract_function`**: Provide `module_name`, `fn_id`, `[stmt_start, stmt_end)`, `new_fn_id`, `new_fn_name`. Automatically infers typed input parameters, single live-out return value, and exact `EffectBits` union; fails closed on `>= 2` live-out mutations or mid-slice `return`.
- **`inline_function`**: Provide `module_name`, `target_fn_id`, optional `caller_fn_id` and `call_site_index`, and `remove_if_unused: true`. Performs capture-avoiding alpha-renaming (`__inl_<seq>_<name>`), preserves single-evaluation call-by-value semantics, and rejects `extern`/recursive/multi-return callees.

### 4. Workspace-Wide Rename & Hygiene (`rename_symbol` / `dead_code_elimination`)
- **`rename_symbol`**: Atomically rewrites the defining module and every importing module (`ImportDecl::symbols` + all qualified `alias::...` references). Guards `export_c` ABI stability unless `allow_export_c_rename: true` is passed explicitly.
- **`dead_code_elimination`**: Run workspace-wide (`module_name` omitted) or per-module to prune unreachable `Private` functions/globals/structs/enums and stale `ImportDecl` entries while preserving `export_c`, `main`, and `TestDecl` targets.

### 5. Re-Verify & Build
Finish with `telos_ws_verify` and `telos_ws_build` (`run_tests: true`) to confirm the refactored workspace is 100% verified and green.
