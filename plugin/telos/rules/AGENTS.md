# Telos Workspace Agent Rules

These invariants are mandatory whenever working in a Project Telos repository (`telos.workspace.json` + `.telos` / `.telos.json` modules).

## 1. Source of Truth & Persistence Boundary
- **Git-tracked source of truth**: `telos.workspace.json` and the canonical `.telos` (bijective S-expression) or `.telos.json` module files are the sole formal source of truth.
- **NEVER hand-edit `.telos_ws/`**: `.telos_ws/` is a Git-ignored derived working store (`l3kvg` graph/proof cache + `.o` object cache). Never read, write, patch, or commit files inside `.telos_ws/`. If `.telos_ws/` is ever stale or deleted, run `telos ws sync` (or `telos_ws_status` with `rebuild: true`) to re-hydrate it losslessly from Git.

## 2. Transactional Mutations Only
- **Always mutate through `telos_ws_patch` or `telos_ws_refactor`** (or `telos ws patch` / `telos ws refactor`). Every mutation passes the whole-workspace pre-commit barrier (type/effect check, borrow/Send/Sync check, IFDS uninit & taint, IDE typestate, Stage 3c `ConcurrencyAnalyzer`, and Z3 SMT contracts/loops/bounds) before touching disk or `l3kvg`, rolling back atomically on any failure.
- Prefer `dry_run: true` first when inspecting large blast radii (`WorkspaceBlastRadius`) or refactoring across modules.

## 3. Trust Formal Verification & Diagnostics
- **Never weaken or silence strictness flags** (`strict_taint`, `strict_typestate`, `strict_concurrency`, `strict_dead_branches`, `strict_dead_code`, `strict_tautological_ensures`) to bypass a real defect.
- **Treat Z3 counterexample witnesses, borrow conflicts, taint/typestate leaks, and `DeadlockCycle` diagnostics as ground truth**: fix the contract, lock order, ownership lifetime, or implementation at the reported `json_path`.
- Before claiming work is complete, run `telos_ws_verify`, `telos_ws_build` (`run_tests: true`, `require_path_complete: true`), and `telos_mutate_audit` (`fail_on_ambiguity: true`) on modified critical functions.
