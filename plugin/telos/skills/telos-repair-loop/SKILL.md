---
name: telos-repair-loop
description: Structured repair workflow for pure-Telos diagnostics across parse, type/effect, affine borrow/Send/Sync/linear-handle, constant-time, Z3 SMT counterexample witnesses, and LLVM codegen stages.
---

# Telos Structured Repair Loop

Use this skill whenever `telos_ws_verify`, `telos_verify`, `telos_run_tests`, or `telos_ws_build` returns `ok: false` with diagnostics.

## Core Loop
1. **Read every diagnostic structurally** — inspect `stage`, `code`, `module`, `line`, `col`, `message`, and any Z3 counterexample witness values.
2. **Fix the root cause** (never weaken contracts or disable constant-time checking to hide a defect).
3. **Re-run `telos_ws_verify`** (and `telos_run_tests`) and confirm `ok: true` with `diagnostics: []`.

## Diagnostic Triage Guide

| Stage / Code | Root Cause | Actionable Fix |
|---|---|---|
| `parse` / `parse_err` | Syntax or IR v10 schema error | Fetch `telos_get_schema` (`format: "sexpr"` or `"json"`) and fix the declaration at `line:col`. |
| `parse` / `import_cycle` | Circular `(import ...)` cycle between modules | Extract shared types/helpers into a lower leaf module so the workspace import graph is a strict DAG. |
| `type` / `undef_sym`, `visibility`, `type_mismatch`, `effect`, `missing_ret` | Missing symbol/import, cross-module access to `private` item, type/effect mismatch, or missing return | Add `(import "mod" (as "a"))`, qualify as `"a::fn:..."` / `"a::Struct"`, promote to `(vis public)` if public API, or declare the required effect. |
| `borrow` / `use_after_move`, `use_after_move_loop`, `borrow_conflict`, `move_out_borrow`, `escaping_borrow`, `linear_leak` | Affine ownership, aliasing, re-entrant `with_lock`, unjoined `thread_handle`, or unconsumed linear handle | Shorten borrow scopes, pass `ref`/`slice` instead of moving, `join` every `thread_handle`, consume linear handles on every path, and avoid re-locking the same mutex. |
| `ct` / `ct_violation` | Secret-dependent branch, index, slice length, or non-CT operation | Use branchless arithmetic/masks (`select` / bitwise ops) and ensure slice lengths and indices do not depend on `(secret true)` values. |
| `vc` / `signed_overflow`, `div_by_zero`, `slice_oob` | Z3 found a concrete violating input (overflow, `INT_MIN / -1`, out-of-range shift, or out-of-bounds index) | Strengthen `requires`, tighten loop `invariant`, add an explicit range guard `if`, or widen to `i64`/`u64`. |
| `vc` / `contract`, `loop_inv`, `loop_term`, `vc_timeout` | Z3 disproved `requires`/`ensures`, vacuous precondition, tautological `ensures`, `fn_addr` on a `requires` function, loop invariant, or recursion/loop `decreases` | Plug the Z3 counterexample into the body/loop step; add missing `(invariant ...)` / `(decreases ...)`, make `fn_addr` targets total, or simplify the VC. |
