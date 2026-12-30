---
name: telos-completeness-gate
description: Pre-ship verification gate ensuring whole-workspace Z3 formal verification, native (test ...) execution, contract explanation with concrete witnesses, and incremental native build pass.
---

# Telos Completeness Gate

Run this gate before declaring any feature, bugfix, or migration complete in a Telos workspace.

## Step 1: Whole-Workspace Formal Verification
Call `telos_ws_verify` (or `telos ws verify --dir <ws> --no-cache` for final cold sign-off):
- Confirm `ok: true`, `vc_checks_failed: 0`, and `diagnostics: []` (covering type/effect checks, borrow/Send/Sync/linear-handle safety, constant-time checks, and Z3 SMT proof obligations).

## Step 2: Native Test Execution
Call `telos_run_tests` with `dir: "<ws>"` (or `telos ws test --dir <ws> --no-cache`):
- Confirm all `(test ...)` blocks compile, execute cleanly, and pass with zero failures.

## Step 3: Contract Explanation & Witness Review
For critical public functions, call `telos_explain_contracts` with `dir: "<ws>"`, `module: "<mod>"`, `fn: "<fn>"`:
- Review the plain-English contract summary, Z3-synthesized `valid_examples`, near-miss `rejected_examples`, and contract strength classification.
- Strengthen weak or overly permissive `requires` / `ensures` contracts before shipping.

## Step 4: Native Artifact, Lockfile & Cache Sanity Check
1. Call `telos_ws_build` with your target artifact flags (`emit_lib`, `emit_obj`, `emit_header`, `emit_exe`, `opt_level: "O2"` or `"O3"`):
   - Confirm `ok: true`, artifacts exist, and subsequent builds reuse the `.telos_ws/obj/` cache cleanly.
2. Optionally call `telos_ws_lock` (`check: true`) to confirm `telos.lock.json` matches the workspace modules.
3. Confirm `git status` shows only clean `.telos` / `.telos.json` / `telos.workspace.json` changes and zero tracked files under `.telos_ws/`.
