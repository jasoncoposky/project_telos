---
name: telos-completeness-gate
description: Pre-ship verification gate ensuring whole-workspace verification, Z3 path-complete test coverage, test synthesis, zero-SpecAmbiguity mutation auditing, and incremental native build + test pass.
---

# Telos Completeness Gate

Run this gate before declaring any feature, bugfix, or migration complete in a Telos workspace.

## Step 1: Whole-Workspace Formal Verification
Call `telos_ws_verify` with all strictness flags at their default `true` values (and `require_path_complete: true` for tested modules):
- Confirm `ok: true`, `taint_violations: 0`, `typestate_violations: 0`, `concurrency_violations: 0`, `dead_branches: 0`, `uninit_warnings: 0`, and `vc_checks_failed: 0`.

## Step 2: Path-Complete Test Execution & Synthesis
1. Call `telos_ws_build` with `run_tests: true` and `require_path_complete: true`.
2. If any feasible CFG path is uncovered (`test_result.coverage.uncovered_paths` non-empty):
   - Use `telos_synth_tests` on the module/function (or inspect `test_result.coverage.uncovered_paths[*].witness_json`) to synthesize the missing branch-covering `(test ...)` declarations.
   - Commit the new tests via `telos_ws_patch` and re-run `telos_ws_build` (`run_tests: true`, `require_path_complete: true`) until `test_result.coverage.coverage_pct == 100` and `test_result.failed_tests == 0`.

## Step 3: Zero-SpecAmbiguity Mutation Audit
For critical functions and public APIs:
1. Run `telos_mutate_audit` with `fail_on_ambiguity: true` (or `telos mutate --fail-on-ambiguity`).
2. If `survived_ambiguities > 0`:
   - Each `SpecAmbiguity` entry reports a non-equivalent AST mutant that passed both contracts AND tests, together with concrete `distinguishing_args`, `orig_output`, and `mutant_output`.
   - Strengthen `ensures` (preferred—turns future regressions into Z3 `KilledByContract` proofs) and/or add a targeted `(test ...)` at `distinguishing_args`.
   - Re-run until `survived_ambiguities == 0`.

## Step 4: Native Artifact & Cache Sanity Check
Call `telos_ws_build` with your target artifact flags (`emit_exe`, `emit_lib`, `emit_header`, `opt_level: "O2"` or `"O3"`):
- Confirm `ok: true`, artifacts exist, and subsequent builds reuse the `.telos_ws/obj/` cache cleanly.
- Confirm `git status` shows only clean `.telos` / `.telos.json` / `telos.workspace.json` changes and zero tracked files under `.telos_ws/`.
