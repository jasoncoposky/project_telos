---
name: telos-repair-loop
description: Structured repair workflow for Telos RepairDiagnostic JSONPaths, Z3 counterexample witnesses, borrow/Send/Sync errors, IFDS taint, IDE typestate, and Stage 3c DeadlockCycle diagnostics.
---

# Telos Structured Repair Loop

Use this skill whenever `telos_ws_verify`, `telos_ws_patch`, `telos_ws_refactor`, or `telos_verify` returns `ok: false` with `RepairDiagnostic` entries.

## Core Loop
1. **Read every diagnostic structurally** — inspect `code`, `json_path`, `message`, `expected`, `actual`, `candidates`, and `witness_json`.
2. **Fix the root cause** (never disable strictness flags to hide a defect).
3. **Re-apply via `telos_ws_patch`** and confirm `ok: true` with `diagnostics: []`.

## Diagnostic Triage Guide

| Diagnostic Code | Root Cause | Actionable Fix |
|---|---|---|
| `UnknownSymbol` / `UnknownImportedSymbol` / `UnknownImportModule` | Misspelled ID, missing `(import ...)`, or missing `"alias::"` prefix | Check `candidates`; add `(import "mod" (as "a"))` or qualify as `"a::fn:..."` / `"a::Struct"`. |
| `VisibilityViolation` | Cross-module reference to a `Private` symbol | Promote the symbol to `(vis public)` in the defining module if it belongs in the public API, or expose a `Public` wrapper. |
| `CircularModuleImport` | Import cycle between modules | Inspect the cycle path in `message`; extract shared types/helpers into a lower leaf module using `telos_ws_refactor` (`move_symbol`). |
| `SignedOverflow` / `DivByZero` / `ShiftOutOfRange` / `FloatCastOutOfRange` / `SliceOutOfBounds` | Z3 found a concrete violating input in `witness_json` | Read `witness_json`: either strengthen `requires` (caller contract), tighten loop `invariant`, add an explicit range guard `if`, or widen to `i64`/`u64`. |
| `PreconditionNotMet` / `PostconditionNotMet` / `LoopInvariantInit` / `LoopInvariantPreserved` / `LoopTermination` / `MissingLoopInvariant` / `MissingLoopDecreases` | Z3 disproved contract, call precondition, or loop induction | Plug `witness_json` values into the body/loop step; strengthen the loop invariant to carry facts needed by `ensures`, add missing `invariant`/`decreases`, or fix the off-by-one bug. |
| `TautologicalPostcondition` | Postcondition holds trivially regardless of implementation | Replace with a behavioral postcondition relating `result` to inputs/state. |
| `UseAfterMove` / `UseAfterMoveInLoop` / `BorrowConflict` / `MoveOutOfBorrow` / `EscapingBorrow` / `UnjoinedThread` / `SpawnedBorrowConflict` / `CannotMoveGlobal` | Lexical affine ownership or scoped-thread violation | Shorten borrow scopes, pass `ref<T>`/`slice<T>` instead of moving, `join` every `thread_handle` before scope exit, or synchronize shared state with `mutex<T>`/`atomic<T>`. |
| `TaintViolation` | Unsanitized flow from `(taint source)` to `(taint sink)` | Pass the value through a `(taint sanitizer)` function before reaching the sink. |
| `TypestateViolation` (`RESOURCE_LEAK`, `USE_AFTER_CLOSE`, `DOUBLE_CLOSE`) | Handle lifecycle broken on at least one CFG path | Ensure every path (including early returns and `if`/`match` arms) transitions `open -> use* -> close` exactly once. |
| `ConcurrencyViolation` (`DeadlockCycle`, `DoubleLock`, `DataRaceHazard`) | Lock-order inversion (AB/BA), re-entrant lock, or unsynchronized mutable alias across `spawn` | Enforce a single canonical lock acquisition order across all modules, avoid calling a helper that re-locks the same mutex inside `with_lock`, and never pass `mut_ref`/`mut_slice` across `spawn`. |
| `DeadBranch` / `DeadCode` | Unreachable branch or dead private code | Remove the redundant condition/code or run `telos_ws_refactor` (`dead_code_elimination`). |
