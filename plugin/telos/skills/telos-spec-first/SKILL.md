---
name: telos-spec-first
description: Contract-first multi-module design in Telos IR v10 before writing function bodies — defining structs, visibility, imports, effects, requires/ensures, loop invariants, and native tests.
---

# Telos Spec-First Design

Use this skill whenever creating a new Telos module or adding/changing public APIs in a multi-module Telos workspace (`ir_version 10`).

## 1. Inspect the Workspace DAG First
1. Call `telos_ws_status` to inspect existing modules, cache state, and lockfile status.
2. Call `telos_get_schema` (`format: "sexpr"` or `"json"`) if you need exact IR v10 syntax (`(import ...)`, `(vis public|private)`, qualified `"alias::symbol"` references).
3. Plan module dependencies as a strict **DAG** (no circular imports). Lower-level data structures and pure math live in leaf modules; orchestration/IO/concurrency live in higher modules.

## 2. Design Public Interfaces Before Implementation
- **Types (`struct`, `result`, `slice`, `mut_slice`, `vec`, `stack_buf`, `ref`, `mut_ref`, `handle`, `linear_handle`, `atomic`, `mutex`, `arc`, `condvar`, `thread_handle`, `arena`)**:
  - Mark shared types `(vis public)`; keep internal helper structs `(vis private)`.
  - Use `(result OkT ErrT)` for fallible operations and `(linear true)` / `(linear_handle ...)` for must-consume resources.
- **Concurrency & State (`global`)**:
  - Wrap shared mutable state in `(mutex T)` or `(atomic T)`.
  - Enforce a single global **lock acquisition order** whenever multiple mutexes exist.
- **Visibility & Imports**:
  - Default everything to `(vis private)`. Export only the minimal surface with `(vis public)` (and `(export_c true)` only for C ABI entrypoints or `main`).
  - Use explicit aliases `(import "dep_mod" (as "d"))`.
- **Effects (`(effects ...)`)**:
  - Keep core logic `(effects)` (pure) so LLVM 18 emits `memory(none) willreturn nounwind` when no drop side effects exist.
  - Explicitly declare `read_mem`, `write_mem`, `alloc`, `lock`, `io`, `ffi`, `thread` only where needed.
- **Formal Contracts (`requires` / `ensures` / `decreases`)**:
  - Bound signed inputs to prevent overflow (`signed_overflow`), exclude zero divisors and `INT_MIN / -1` (`div_by_zero`), and bound shift counts (`0 <= shift < width`).
  - Express slice/buffer length invariants so Z3 proves every `slice_index` / `slice_set` in bounds.
  - Write satisfiable `requires` and non-tautological `ensures` postconditions; provide `(decreases ...)` for every recursive function (including mutual recursion SCCs) and every `while` loop.
- **Tests (`test`)**:
  - Add concrete `(test "test:..." (target "fn:...") (args ...) (expect ...))` cases covering key branches and edge cases.

## 3. Verify & Explain
Run `telos_ws_verify`, `telos_run_tests`, and `telos_explain_contracts` (to inspect Z3 valid/rejected witnesses) after editing the module(s).
