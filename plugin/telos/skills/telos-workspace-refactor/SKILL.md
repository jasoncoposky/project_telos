---
name: telos-workspace-refactor
description: Safe multi-module decomposition and refactoring workflow in pure-Telos workspaces using telos_ws_status, telos_convert_format, telos_ws_verify, telos_run_tests, and telos_ws_build.
---

# Telos Workspace Refactoring

Use this skill to decompose large modules (keeping each `self/modules/*.telos` module compact and well under 85 KB), relocate symbols across module boundaries, extract/inline helpers, and keep the workspace import DAG acyclic and 100% verified.

## Recommended Workflow

### 1. Inspect Workspace Topology
- Call `telos_ws_status` on the workspace directory to inspect existing modules and cache status.
- Map the module dependency DAG so shared structs and leaf helpers live in lower modules and orchestration lives in higher modules.

### 2. Split & Relocate Cohesive Modules
- Create the new module file in `modules/<name>.telos` and register it in `telos.workspace.json` in topological order.
- Move cohesive structs and functions into the new module, promoting cross-module helpers to `(vis public)` and adding `(import "<new_mod>" (as "<alias>"))` in callers.
- Use `telos_convert_format` (`to: "sexpr"` or `"json"`) whenever canonicalizing formatting between S-expression and JSON IR.

### 3. Verify, Test & Rebuild Incrementally
1. Call `telos_ws_verify` to confirm zero import cycles, zero unresolved symbols, zero borrow/CT errors, and 100% Z3 proof pass.
2. Call `telos_run_tests` to confirm all native `(test ...)` blocks still pass.
3. Call `telos_ws_build` (and `telos_ws_lock` if a lockfile is tracked) to confirm native artifacts and C ABI headers rebuild cleanly.
