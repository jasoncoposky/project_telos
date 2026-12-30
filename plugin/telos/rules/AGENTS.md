# Telos Workspace Agent Rules

These invariants are mandatory whenever working in a Project Telos repository (`telos.workspace.json` + `.telos` / `.telos.json` modules).

## 1. Source of Truth & Persistence Boundary
- **Git-tracked source of truth**: `telos.workspace.json` and the canonical `.telos` (bijective S-expression) or `.telos.json` module files (IR v10) are the sole formal source of truth.
- **NEVER hand-edit `.telos_ws/`**: `.telos_ws/` is a Git-ignored derived working store (MorpheKV-format CRC32 WAL proof cache + content-addressed `.o` object cache). Never read, write, patch, or commit files inside `.telos_ws/`. If `.telos_ws/` is ever stale or deleted, run `telos ws sync` (or MCP `telos_ws_sync` with `rebuild: true`) to re-hydrate it losslessly from Git.

## 2. Verification-Gated Edits & Available Pure-Telos MCP Tools
- Pure-Telos (`telos mcp --stdio`) exposes 11 verified tools:
  - Inspection & formatting: `telos_get_schema`, `telos_convert_format`, `telos_ws_status`, `telos_explain_contracts`
  - Verification & testing: `telos_verify`, `telos_ws_verify`, `telos_run_tests`
  - Build & lifecycle: `telos_build_native`, `telos_ws_build`, `telos_ws_sync`, `telos_ws_lock`
- Edit `.telos` / `.telos.json` modules carefully and immediately gate every change through `telos_ws_verify` (or `telos ws verify --dir <ws>`), which enforces type/effect checking, affine borrow/Send/Sync/linear-handle checking, constant-time checking, and Z3 SMT proof obligations (overflow, div-by-zero, shift bounds, slice bounds, contracts, loop invariants/termination, call-graph SCC recursion termination).

## 3. Trust Formal Verification & Diagnostics
- **Never weaken or bypass verification** (keep constant-time checking enabled and do not use tautological postconditions or vacuous preconditions).
- **Treat Z3 counterexample witnesses, borrow conflicts, linear leaks, and constant-time violations as ground truth**: fix the contract, lock order, ownership lifetime, or implementation at the reported module/line/col.
- Before claiming work is complete, run `telos_ws_verify` (with `no_cache: true` for final sign-off), `telos_run_tests`, and `telos_ws_build` on modified workspaces.
