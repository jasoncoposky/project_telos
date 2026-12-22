---
name: telos-spec-first
description: Contract-first multi-module design in TelosIR v0.5 before writing function bodies — defining algebraic types, visibility, imports, effects, requires/ensures, loop invariants, and tests.
---

# Telos Spec-First Design

Use this skill whenever creating a new Telos module or adding/changing public APIs in a multi-module Telos workspace (`ir_version: 5`).

## 1. Inspect the Workspace DAG First
1. Call `telos_ws_status` to inspect existing modules, `topological_order`, and `symbols`.
2. Fetch `telos://schema` or `telos://sexpr-grammar` if you need exact v0.5 syntax (`(import ...)`, `(vis public|private)`, qualified `"alias::symbol"` references).
3. Plan module dependencies as a strict **DAG** (no circular imports). Lower-level data structures and pure math live in leaf modules; orchestration/IO/concurrency live in higher modules.

## 2. Design Public Interfaces Before Implementation
For each module, design the `Public` interface first (remember: `interface_sha256` hashes only `Public` declarations and function signatures/contracts—stable interfaces keep downstream Z3 proof caches and `.o` caches 100% warm!):
- **Types (`struct`, `enum`, `result<T,E>`, `slice<T>`, `mut_slice<T>`, `box<T>`, `buf<T>`)**:
  - Mark shared types `(vis public)`; keep internal helper structs/enums `(vis private)`.
  - Use `result<T, E>` for fallible operations instead of sentinel error codes.
- **Concurrency & State (`global`)**:
  - Wrap shared mutable state in `(mutex T)` or `(atomic T)`.
  - Document a single global **lock acquisition order** whenever multiple mutexes exist (to guarantee zero `DeadlockCycle` diagnostics).
- **Visibility & Imports**:
  - Default everything to `(vis private)`. Export only the minimal surface with `(vis public)` (and `(export_c true)` only for C ABI entrypoints or `main`).
  - Use explicit aliases `(import "dep_mod" (as "d"))` and selective `(symbols ...)` imports when practical.
- **Effects (`(effects ...)`)**:
  - Keep core logic `(effects pure)` so LLVM 18 emits `memory(none) willreturn nounwind`.
  - Explicitly declare `read_mem`, `write_mem`, `alloc`, `lock`, `io`, `ffi`, `thread` only where needed.
- **Formal Contracts (`requires` / `ensures`)**:
  - Bound signed inputs to prevent overflow (`SignedOverflow`) and exclude zero divisors (`DivByZero`).
  - Express slice/buffer length invariants so Z3 proves every `slice_index` / `slice_set` in bounds (`inbounds` GEP with zero runtime bounds checks).
  - Write non-tautological `ensures` postconditions that specify observable return behavior (avoid `true` or `result == result`).
- **Inductive Loops**:
  - Every `while` loop must include an inductive `(invariant ...)` and a strictly decreasing non-negative `(decreases ...)` measure.
- **Tests (`test`)**:
  - Add concrete `(test "test:..." (target "fn:...") (args ...) (expect ...))` cases covering every feasible CFG branch.

## 3. Commit Atomically
Apply the new module(s) or declarations via `telos_ws_patch` (use `dry_run: true` first to inspect `WorkspaceBlastRadius`), then verify with `telos_ws_verify`.
