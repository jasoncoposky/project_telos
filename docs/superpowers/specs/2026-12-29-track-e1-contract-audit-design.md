# Track E1 Design Spec: Pure-Telos Contract Audit Parity & Prisma Studio Workspace Audit Dashboard

**Date:** 2026-12-29  
**Repositories:** `project_telos`, `project_prisma`  
**Status:** Approved Design — Ready for Spec Review

---

## 1. Problem Statement & Ground Truth

Prisma Studio (`project_prisma`) already provides an interactive per-function Contract Audit inspector (`src/components/inspector-panel.js`, `server/studio-bridge.mjs`) supporting `STRONG`/`PARTIAL` badges, concrete witness tables, `SpecAmbiguity` comparison cards (`Current returns` vs. `Mutant returns`), and atomic one-click **`Pin Current Behavior`** (`POST /api/pin-test`).

After migrating the stack to the pure-Telos self-hosted compiler (`project_telos/build/telos`), running `npm test` in `project_prisma` passes 26/28 tests with 2 failures in `tests/contract-audit.test.js` exposing two concrete backend gaps, plus one UX gap:

1. **Concrete Witness Output Evaluation Gap:** `telos_sh_explain_z3.telos` synthesizes valid Z3 witness inputs, and `telos_sh_explain.telos` hardcodes `"evaluated_jit":false,"observed_output":""`, leaving Studio unable to display exact return values for scalar pure functions.
2. **Structured Mutation Audit & Test-Kill Gap:** `telos_sh_explain_mut.telos` currently emits plain text strings in `ambiguity_questions`, never checks existing `(test ...)` definitions to compute `killed_by_test`, does not filter equivalent mutants, and does not synthesize structured `SpecAmbiguity` JSON (`mutant_id`, `operator_name`, `question_text`, `current_output`, `mutant_output`, `original_sexpr`, `mutated_sexpr`, `suggested_test_sexpr`).
3. **Workspace-Wide Audit Visibility Gap:** Prisma Studio only audits one selected function or single module on demand; there is no workspace-level Contract Strength & Mutation Kill-Rate dashboard to triage weak/partial functions across an entire workspace.

---

## 2. Goals & Non-Goals

### Goals
- Add a pure-Telos, Z3-verified, fuel-bounded scalar AST evaluator (`self/modules/telos_sh_eval.telos`) with zero subprocess or FFI overhead.
- Upgrade `telos explain` / `telos ws explain [--with-mutations]` to evaluate concrete valid witnesses (`evaluated_jit: true`, `observed_output`), kill mutants against workspace `(test ...)` suites (`killed_by_test`), filter equivalent mutants, and emit structured `SpecAmbiguity` objects with one-click `suggested_test_sexpr`.
- Restore **28/28** passing tests in `project_prisma` (including both currently failing tests in `tests/contract-audit.test.js`) against the pure-Telos compiler binary.
- Add a **`POST /api/explain/workspace`** bridge endpoint and a right-rail **`Audit`** dashboard tab in Prisma Studio showing workspace health KPIs, stacked kill-rate telemetry, filterable/sorted function rows, one-click Jump & Inspect, and live KPI recalculation after pinning a behavior.
- Maintain Stage-2 == Stage-3 bit-for-bit self-hosting fixed point, keep every `project_telos/self/modules/*.telos` strictly `< 85,000` bytes, and refresh `bootstrap/telos_stage0.ll.xz` + `.sha256`.

### Non-Goals
- Executing arbitrary FFI, pointer/slice-mutating, or I/O-performing functions inside the evaluator (these fail closed to `evaluated_jit: false` / `"verified (non-scalar)"`).
- Bidirectional surface syntax (`Milestone E2`) and pure-Telos LSP (`Milestone E3`).
- Automatic synthesis/insertion of `(ensures ...)` clauses (out of scope for E1; pinning uses verified `(test ...)` blocks).

---

## 3. Architecture Overview

```
┌─────────────────────────────────────────────────────────────────────────┐
│ project_telos (Pure-Telos Compiler)                                     │
│                                                                         │
│  telos_sh_eval.telos ──► Bounded scalar AST interpreter (fuel=10,000)   │
│         ▲                                                               │
│         ├── telos_sh_explain_z3.telos  (concrete witness evaluation)    │
│         ├── telos_sh_explain_mut.telos (Z3 + test kill + diff oracle)   │
│         └── telos_sh_explain.telos     (JSON + Markdown contract)       │
└───────────────────────────────────┬─────────────────────────────────────┘
                                    │ `telos ws explain --dir ... --json`
                                    ▼
┌─────────────────────────────────────────────────────────────────────────┐
│ project_prisma (Studio Bridge + Web UI)                                 │
│                                                                         │
│  server/studio-bridge.mjs                                               │
│    ├── POST /api/explain           (per-module / per-fn, LRU cached)    │
│    ├── POST /api/explain/workspace (workspace-wide + KPI summary)       │
│    └── POST /api/pin-test          (atomic insert + Z3 verify + flush)  │
│                                                                         │
│  demo/studio.html + src/live/studio.js + src/live/studio.css            │
│    ├── Right-rail "Audit" tab      (KPI strip, kill bar, triage list)   │
│    ├── One-click Jump & Inspect    (canvas drill + Inspector Audit tab) │
│    └── Live KPI sync on Pin        (in-place recompute + L1 pill sync)  │
└─────────────────────────────────────────────────────────────────────────┘
```

---

## 4. Pure-Telos Backend Design (`project_telos`)

### 4.1 `self/modules/telos_sh_eval.telos` (New Module)

A self-contained, Z3-verified AST evaluator over `ir::WorkspaceIr`.

- **Value Representation:**
  ```lisp
  (struct "EvalVal" (vis public)
    (field ok i32)         ;; 1 = success, 0 = unsupported / fault / fuel exhausted
    (field ty_kind i32)    ;; ir::ty_bool | ty_u8 | ty_u16 | ty_i32 | ty_i64 | ty_u32 | ty_u64 | ty_void
    (field val i64))       ;; canonical two's-complement bit pattern (zero-extended for u8/u16/u32, 0/1 for bool)
  ```
- **Supported Types:** `bool`, `u8`, `u16`, `i32`, `i64`, `u32`, `u64`.
- **Supported Expressions:**
  - Literals: `ex_bool`, `ex_i32`, `ex_i64`, `ex_u8`, `ex_u16`, `ex_u32`, `ex_u64`
  - Variables: `ex_var` (lexical lookup from innermost scope outward)
  - Unary: `un_neg` (reject signed min-int negation overflow), `un_not`, `un_bit_not`
  - Binary: `add`, `sub`, `mul`, `div` (fail closed on zero or `INT_MIN / -1`), `mod` (fail closed on zero or `INT_MIN % -1`), `eq`, `neq`, `lt`, `lte`, `gt`, `gte`, `and` (short-circuit), `or` (short-circuit), `bit_and`, `bit_or`, `bit_xor`, `shl` / `shr` (fail closed if shift `< 0` or `>= bit_width`)
  - Casts: `ex_cast` between supported scalar types with exact width truncation/sign-extension/zero-extension
  - Calls: `ex_call` to non-extern intra-workspace pure scalar functions (`callee_is_extern == 0`, `callee_mod >= 0`, `callee_idx >= 0`), bounded to recursion depth `<= 16`
- **Supported Statements:** `st_let`, `st_set`, `st_if` (then/else), `st_while`, `st_ret`, `st_expr`, `st_assert` (fail closed if condition evaluates to false).
- **Eligibility & Fuel Limits:**
  - `fn_is_eval_eligible(ws, fn_idx) -> bool`: verifies function has no `ffi`/`io`/`alloc`/`write_mem`/`read_mem` effects (or only pure/empty effects), all params are supported scalar types, and `ret_tid` is a supported scalar type.
  - Shared mutable `EvalBudget { steps_rem: i64, depth_rem: i64 }` initialized to `steps_rem = 10000`, `depth_rem = 16`. Every statement and expression step decrements `steps_rem`; reaching `<= 0` sets `ok = 0` immediately.
- **Public API:**
  - `eval_fn_scalar(ws, mod_idx, fn_idx, args: ref vec EvalVal) -> EvalVal`
  - `eval_const_expr(ws, expr_id) -> EvalVal` (used to evaluate `(test ...)` argument & expected literal expressions)
  - `parse_val_from_text(ty_kind, text_slice) -> EvalVal` (parses Z3 model decimal / `true` / `false` strings into `EvalVal`)
  - `format_eval_val(v, out_buf)` (human-readable decimal / `true` / `false` for `observed_output`)
  - `format_eval_val_sexpr(v, out_buf)` (canonical Telos literal e.g. `(i64 5)`, `(bool true)`, `(u32 0)` for `suggested_test_sexpr`)

### 4.2 Concrete Witness Evaluation (`telos_sh_explain_z3.telos` + `telos_sh_explain.telos`)

- Extend `ez3::WitnessEx`:
  ```lisp
  (struct "WitnessEx" (vis public)
    (field kind (struct "buf::StrSpan"))
    (field summary (struct "buf::StrSpan"))
    (field args_off i32)
    (field args_len i32)
    (field evaluated_jit i32)
    (field observed_output (struct "buf::StrSpan"))
    (field violated (struct "buf::StrSpan")))
  ```
- In `audit_fn_z3`, after populating each valid witness's `WitnessArg` slice, if `eval::fn:fn_is_eval_eligible(ws, fn_idx)`:
  - Convert each parameter's `WitnessArg.val` using `eval::fn:parse_val_from_text`.
  - Call `eval::fn:eval_fn_scalar(ws, mod_idx, fn_idx, args)`.
  - If `res.ok == 1`, intern `format_eval_val(res)` into `audit.pool` as `observed_output` and set `evaluated_jit = 1`.
- In `telos_sh_explain.telos`:
  - Emit `"evaluated_jit":true|false` and `"observed_output":"..."` in `emit_one_example_json`.
  - Update Markdown table to include an `Observed Output` column when any example has `evaluated_jit != 0`.

### 4.3 Structured `SpecAmbiguity` Mutation Audit (`telos_sh_explain_mut.telos` + `telos_sh_explain.telos`)

- Upgrade `MutAudit` and introduce `MutQuestion`:
  ```lisp
  (struct "MutQuestion" (vis public)
    (field mutant_id (struct "buf::StrSpan"))
    (field operator_name (struct "buf::StrSpan"))
    (field line i32)
    (field question_text (struct "buf::StrSpan"))
    (field current_output (struct "buf::StrSpan"))
    (field mutant_output (struct "buf::StrSpan"))
    (field original_sexpr (struct "buf::StrSpan"))
    (field mutated_sexpr (struct "buf::StrSpan"))
    (field suggested_test_sexpr (struct "buf::StrSpan")))
  ```
- **Per-Mutant Pipeline in `audit_fn_mutations(ws, mod_idx, fn_idx, audit, max_mutants, timeout_ms)`:**
  1. **Baseline Gate:** Verify unmutated function via `vc::fn:verify_fn_isolated`. If baseline fails, skip mutation audit (never report false 100% kill rate).
  2. **Candidate Generation:** Collect up to `max_mutants` (clamped `1..64`) semantic mutations (binop arithmetic/comparison/logical swaps, bool literal flips, integer constant `+1` and `-1` perturbations).
  3. **Z3 Contract Check (`killed_by_contract`):** Swap `ws.exprs[eid]` with the mutated expression and run `vc::fn:verify_fn_isolated`. If Z3 rejects the mutant (`ok_m == 0`), restore `ws.exprs[eid]`, increment `killed_contract`, and continue.
  4. **Existing `(test ...)` Suite Check (`killed_by_test`):** While `ws.exprs[eid]` is still mutated (if `fn_is_eval_eligible`), iterate `ws.tests` for entries where `resolved_mod_idx == mod_idx && resolved_fn_idx == fn_idx && has_expect != 0`:
     - Evaluate test `args` and `expect_expr` via `telos_sh_eval`.
     - If the mutated function's output differs from `expect_val` (or faults) while the original matches `expect_val`, restore `ws.exprs[eid]`, increment `killed_test`, and continue.
  5. **Distinguishing Input Synthesis & Equivalent Mutant Filtering:**
     - If `fn_is_eval_eligible`, search for a valid input vector `x` (satisfying `(requires)`) where `eval(orig, x) != eval(mutant, x)`:
       - **Phase A (Witnesses):** Check every valid witness in `audit.valid` (already Z3-guaranteed to satisfy `(requires)`).
       - **Phase B (Targeted Probes):** Extract integer constants from the function's `(requires)` and body, generate candidate scalar tuples around `-1, 0, 1, c-1, c, c+1`, check `(requires)` via `eval_expr_with_args`, and compare `eval(orig, x)` vs `eval(mutant, x)`.
       - **Phase C (Z3 Subexpression Difference Probe):** If Phases A & B find no divergence on a scalar function, query Z3 with the function's `(requires)` plus `(not (= orig_expr_smt mut_expr_smt))` (when both expressions are translatable in SMT) to synthesize a distinguishing model, then verify `eval(orig, model) != eval(mutant, model)`.
       - If no distinguishing input exists across Phases A–C for an eligible scalar function, treat the mutant as **equivalent** (do not emit a false-positive ambiguity question and decrement `total` so kill statistics reflect non-equivalent mutants).
     - For non-scalar functions where `telos_sh_eval` cannot execute the body, emit a structured fallback `MutQuestion` (`current_output: "non-scalar"`, `mutant_output: "survived Z3"`, `suggested_test_sexpr: ""`) so non-scalar gaps remain visible without broken test templates.
  6. **Structured Question & `suggested_test_sexpr` Synthesis:**
     - `mutant_id`: `"mut_<fn_idx>_<cand_idx>"` (deterministic, unique per function).
     - `operator_name`: e.g. `"lt -> lte"`, `"const +1"`, `"add -> sub"`.
     - `original_sexpr` / `mutated_sexpr`: rendered via `er::fn:render_expr_sexpr` before and during mutation.
     - `question_text`: `"When <p0> = <v0>, ...: current code returns <cur>, but mutant (<op>) returns <mut> — which behavior is intended?"`.
     - `suggested_test_sexpr`: `(test "test:pin_<fn_name>_m<cand_idx>" (target "<fn_id>") (args <typed_arg_sexprs>) (expect <typed_ret_sexpr>))`.
- **Strength Classification Update (`telos_sh_explain.telos`):**
  - When `ma.audited != 0`:
    - If `ma.questions.len > 0` → emit `"strength":"partial"` (with reason `"<N> surviving SpecAmbiguity mutant(s) not yet pinned by contracts or tests"`).
    - If `ma.questions.len == 0` and baseline strength is `strong` or `partial` (i.e. function has non-vacuous, non-tautological `ensures`) → emit `"strength":"strong"` (with reason `"All non-equivalent mutants killed by contracts/tests"`).
    - If baseline strength is `vacuous`, `tautological`, or `unconstrained` → preserve that severity unless `questions.len == 0` with `ensures` present.
- **JSON Output Schema for `ambiguity_questions`:**
  ```json
  {
    "mutant_id": "mut_0_1",
    "operator_name": "lt -> lte",
    "line": 11,
    "question_text": "When x = 0: current code returns 0, but mutant (lt -> lte) returns 1 — which behavior is intended?",
    "current_output": "0",
    "mutant_output": "1",
    "original_sexpr": "(lt (var x) (i64 0))",
    "mutated_sexpr": "(lte (var x) (i64 0))",
    "suggested_test_sexpr": "(test \"test:pin_clamp_pos_m1\" (target \"fn:clamp_pos\") (args (i64 0)) (expect (i64 0)))"
  }
  ```

---

## 5. Prisma Studio Bridge & Workspace Audit Dashboard Design (`project_prisma`)

### 5.1 Bridge Endpoint: `POST /api/explain/workspace` (`server/studio-bridge.mjs`)

- **Request Body:**
  ```json
  {
    "workspaceDir": "/abs/path/inside/root",
    "module": "",
    "includePrivate": false,
    "withMutations": false,
    "maxMutants": 8,
    "forceRefresh": false
  }
  ```
- **Security & Caching:**
  - Enforces `resolveSafePath(realRoot, workspaceDir)` (returns `403` on escape, `400` on missing dir, `404` if `telos.workspace.json` missing).
  - Reuses existing `explainCache` LRU (keyed by `{ workspaceDir, module, includePrivate, withMutations, maxMutants, mode: 'workspace' }`), automatically cleared by `/api/workspace/save`, `/api/workspace/verify`, and `/api/pin-test`.
- **Response Body:**
  ```json
  {
    "ok": true,
    "cached": false,
    "workspace_or_module": "...",
    "functions": [ /* exact telos ws explain --json function objects */ ],
    "summary": {
      "total_functions": 42,
      "counts": {
        "strong": 28,
        "partial": 6,
        "unconstrained": 8,
        "vacuous": 0,
        "tautological": 0
      },
      "mutations_audited": true,
      "total_mutants": 120,
      "killed_by_contract": 94,
      "killed_by_test": 18,
      "surviving_ambiguities": 8,
      "kill_rate_pct": 93.3
    }
  }
  ```
- Extract a pure, unit-testable helper `summarizeWorkspaceAudit(functions)` exported from `server/studio-bridge.mjs` (or `src/model/audit-summary.js`) so both backend and frontend share the exact same KPI aggregation math (needed for live recomputation after `Pin Current Behavior`).

### 5.2 Right-Rail **Audit** Tab & Header Shortcut (`demo/studio.html`, `src/live/studio.js`, `src/live/studio.css`)

- **Header Toolbar:** Add an **`Audit`** button next to `Verify Z3` (enabled when a local workspace is open; disabled with explanatory tooltip in standalone mode). Clicking it activates the right-rail `Audit` tab and triggers a fast scan if no results are loaded yet.
- **Right-Rail Tab Bar:** Extend the existing 2-tab bar (`Inspector`, `Z3 & Live CDC`) with a third tab:
  - `Audit` (`#tabAuditBtn` / `#panelAudit`), showing a live count badge (`#auditBadgeCount`) of open `PARTIAL` + `VACUOUS` + `TAUTOLOGICAL` functions.
- **Dashboard Layout inside `#panelAudit`:**
  1. **Action Bar:** `Scan Workspace` (fast, `withMutations: false`) + `Audit Mutants` (`withMutations: true`, shows spinner while running) + `Include private` checkbox.
  2. **KPI Strip (2×2 compact grid):**
     - `Strong` (`N` / `X%`, emerald)
     - `Partial / Open` (`N` functions · `M` ambiguities, amber)
     - `Unconstrained` (`N`, slate/red if vacuous/tautological > 0)
     - `Kill Rate` (`XX.X%` or `—` before mutation scan) + 3-segment stacked progress bar (emerald = contract, cyan = test, amber = surviving).
  3. **Filter & Search Row:** Filter chips (`All`, `Needs Audit`, `Strong`, `Unconstrained`) + module dropdown + live function-name search input.
  4. **Triage List:** Sorted deterministically by priority (`vacuous` → `tautological` → `partial` descending by `ambiguity_questions.length` → `unconstrained` → `strong`), then alphabetically by `module_name` + `fn_name`.
     - Each row shows: function name, module badge, strength pill, and mutation kill ratio (`e.g. 6/8` or `2 open`).
     - **Click behavior:** Calls `jumpToAuditedFunction(modName, fnId)`:
       - Drills `<prisma-canvas>` to `mod:<modName>`, selects `mod:<modName>::<fnId>` (or navigates to L1 and focuses the card), populates `state.contractAuditByNode`, switches the right rail to **Inspector** with `activeFunctionTab = 'audit'`, and scrolls the Contract Audit card into view.
- **Live Sync After `Pin Current Behavior`:**
  - Whenever `POST /api/pin-test` succeeds and `studio.js` refreshes the function's `explain --with-mutations` record, update the matching entry in `state.workspaceAuditFunctions`, recompute the KPI summary via `summarizeWorkspaceAudit`, re-render `#panelAudit` and `#auditBadgeCount`, and refresh L1 canvas strength pills in place.

---

## 6. Error Handling & Resilience

- **Pin-Test Atomic Rollback:** Preserved unchanged in `POST /api/pin-test` (writes temp/backup, runs `telos ws verify --dir`, restores original `.telos` file verbatim on any failure, never corrupts comments).
- **Non-Scalar Functions:** `telos_sh_eval` fails closed (`ok = 0`); `explain` emits `evaluated_jit: false` and `observed_output: ""`, which `inspector-panel.js` already renders as `verified (non-scalar)`.
- **Timeouts & Large Workspaces:** `POST /api/explain/workspace` uses `180000ms` timeout (matching `/api/explain`), never blocks canvas interaction, and surfaces structured error banners with a retry button.
- **Module Size Cap (`project_telos`):** Putting the AST evaluator in its own `telos_sh_eval.telos` keeps `telos_sh_explain_z3.telos` (~63 KB), `telos_sh_explain_mut.telos` (~16 KB → ~35 KB), and `telos_sh_explain.telos` (~48 KB) well below the strict `85,000`-byte per-module limit.

---

## 7. Verification & Acceptance Criteria

1. **`project_telos` Verification:**
   - `telos_sh_eval.telos` + updated `telos_sh_explain*.telos` pass full Z3 verification (`0` diagnostics) and strict `< 85,000` B/module check.
   - New self-host tests in `tests/test_telos_self_host.sh`:
     - Concrete evaluation of scalar functions (`evaluated_jit: true`, exact `observed_output`) including loops and helper calls.
     - Under-specified function (`clamp_pos`) mutation audit detects structured `SpecAmbiguity` with `mutant_id`, `current_output != mutant_output`, `original_sexpr`, `mutated_sexpr`, and valid `suggested_test_sexpr`.
     - Adding the `suggested_test_sexpr` causes re-audit to report `killed_by_test >= 1`, `ambiguity_questions: []`, and `strength: "strong"`.
     - Equivalent mutant (e.g. dead/redundant mutation) is filtered without false ambiguity.
   - Full `ctest` in `project_telos` passes (`telos_self_host_fixed_point` Stage-2 == Stage-3 bit-for-bit match) + refreshed `bootstrap/telos_stage0.ll.xz` and `.sha256`, installed to `build/telos` and `~/.local/bin/telos`.
2. **`project_prisma` Verification:**
   - `npm test` passes **all tests (28/28 existing + new E1 tests)**, specifically fixing both failures in `tests/contract-audit.test.js` AND adding tests for `POST /api/explain/workspace`, `summarizeWorkspaceAudit`, cache invalidation, and Workspace Audit panel rendering.
   - Restart live `studio-bridge` daemon (`:4174`) on the updated code and verify the Workspace Audit tab + per-function Contract Audit + `Pin Current Behavior` flow live.
