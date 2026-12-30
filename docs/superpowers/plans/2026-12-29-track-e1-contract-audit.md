# Track E1 Contract Audit Parity & Prisma Studio Workspace Audit Dashboard — Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Bring pure-Telos `telos explain` / `telos ws explain --with-mutations` to full concrete-evaluation and structured `SpecAmbiguity` parity with Prisma Studio (restoring 28/28 `project_prisma` tests), and add a right-rail Workspace Contract Audit Dashboard with live mutation kill-rate KPIs and one-click jump-and-pin in Prisma Studio.

**Architecture:** A new pure-Telos, Z3-verified, fuel-bounded scalar AST evaluator (`self/modules/telos_sh_eval.telos`) evaluates Z3-synthesized witnesses (`evaluated_jit: true`, `observed_output`) and executes `(test ...)` blocks against semantic mutants (`killed_by_test`) inside `telos_sh_explain_mut.telos`, paired with a witness/probe/Z3 distinguishing-input oracle that filters equivalent mutants and emits structured `SpecAmbiguity` JSON with one-click `suggested_test_sexpr`. In `project_prisma`, a shared `audit-summary.js` module powers both `POST /api/explain/workspace` in `server/studio-bridge.mjs` and a new right-rail `Audit` tab in `demo/studio.html` / `src/live/studio.js` that updates live when behaviors are pinned.

**Architecture Diagram:**

```mermaid
graph TD
    subgraph "project_telos (Pure-Telos Compiler)"
        EVAL["telos_sh_eval.telos\n(Fuel-Bounded Scalar AST Interpreter)"]
        EZ3["telos_sh_explain_z3.telos\n(Witness Synthesis + Eval)"]
        EMUT["telos_sh_explain_mut.telos\n(Z3 + Test Kill + Diff Oracle)"]
        EXP["telos_sh_explain.telos\n(JSON & Markdown Emitter)"]
        EVAL --> EZ3
        EVAL --> EMUT
        EZ3 --> EMUT
        EZ3 --> EXP
        EMUT --> EXP
    end

    subgraph "project_prisma (Studio Bridge & UI)"
        SUM["src/model/audit-summary.js\n(KPI & Severity Triage)"]
        BRIDGE["server/studio-bridge.mjs\n(/api/explain, /api/explain/workspace, /api/pin-test)"]
        WIO["src/model/workspace-io.js\n(explainWorkspaceSummary)"]
        UI["demo/studio.html + src/live/studio.js\n(Right-Rail Audit Tab + Live Sync)"]
        EXP -->|"telos ws explain --json"| BRIDGE
        SUM --> BRIDGE
        BRIDGE --> WIO
        WIO --> UI
        SUM --> UI
    end
```

**Tech Stack:** Telos IR v10 (self-hosted, Z3 4.8.12 + LLVM 18), Node.js 20+ ESM (`node:test`, zero runtime npm dependencies), Vanilla Web Components / HTML / CSS.

## Global Constraints

- Every module in `project_telos/self/modules/*.telos` MUST remain strictly `< 85,000` bytes.
- Every new/modified Telos module MUST pass `telos ws verify --dir /home/darkfell/dev/project_telos/self` with `0` diagnostics.
- `project_telos` MUST pass Stage-2 == Stage-3 bit-for-bit fixed-point verification (`ctest -R telos_self_host_fixed_point`) and refresh `bootstrap/telos_stage0.ll.xz` + `.sha256` before installing to `build/telos` and `~/.local/bin/telos`.
- `project_prisma` MUST remain zero-dependency Node 20+ ESM (`npm test` via `node --test tests/*.test.js`).
- Do NOT break or kill healthy sibling daemons (`morphe_cdc_relay :8090/:5558`, `lithos_server :8080`); restart only `studio-bridge :4174` cleanly after Task 6.

---

### Task 1: Pure-Telos Fuel-Bounded Scalar AST Evaluator (`telos_sh_eval.telos`)

**Files:**
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_eval.telos`
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json:158-165`
- Test: Inline `(test ...)` block + `telos ws verify --dir /home/darkfell/dev/project_telos/self`

**Interfaces:**
- Consumes: `telos_sh_buf` (`StrSpan`, `buf_push_i64_dec`, `buf_push_u64_dec`), `telos_sh_ir` (`WorkspaceIr`, `IrType`, `IrExpr`, `IrStmt`, `IrFn`, `IrParam`, `ws_idx_at`, `ws_span_eq`, `ty_*`, `ex_*`, `op_*`, `st_*`, `eff_*`)
- Produces:
  - `(struct "EvalVal" (vis public) (field ok i32) (field ty_kind i32) (field val i64))`
  - `fn:is_eval_scalar_kind(k i32) -> bool`
  - `fn:fn_is_eval_eligible(ws (ref (struct "ir::WorkspaceIr")), fn_idx i32) -> bool`
  - `fn:eval_fn_scalar(ws (ref (struct "ir::WorkspaceIr")), mod_idx i32, fn_idx i32, args (ref (vec (struct "EvalVal")))) -> (struct "EvalVal")`
  - `fn:eval_const_expr(ws (ref (struct "ir::WorkspaceIr")), eid i32) -> (struct "EvalVal")`
  - `fn:eval_expr_with_params(ws (ref (struct "ir::WorkspaceIr")), fn_idx i32, eid i32, args (ref (vec (struct "EvalVal")))) -> (struct "EvalVal")`
  - `fn:parse_val_from_text(ty_kind i32, text (slice u8)) -> (struct "EvalVal")`
  - `fn:format_eval_val(v (struct "EvalVal"), out (mut_ref (vec u8))) -> void`
  - `fn:format_eval_val_sexpr(v (struct "EvalVal"), out (mut_ref (vec u8))) -> void`

- [ ] **Step 1: Register `telos_sh_eval` in [telos.workspace.json](file:///home/darkfell/dev/project_telos/self/telos.workspace.json#L158-L165)**

```diff
     {
       "name": "telos_sh_explain_render",
       "path": "modules/telos_sh_explain_render.telos"
     },
+    {
+      "name": "telos_sh_eval",
+      "path": "modules/telos_sh_eval.telos"
+    },
     {
       "name": "telos_sh_explain_z3",
       "path": "modules/telos_sh_explain_z3.telos"
     },
```

- [ ] **Step 2: Create [telos_sh_eval.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_eval.telos) with complete Z3-verified implementation**

Implement the following cleanly structured sections inside `telos_sh_eval.telos` (keeping total size ~22–28 KB, well below 85 KB):
1. `EvalVal { ok: i32, ty_kind: i32, val: i64 }`, `EvalVar { name: buf::StrSpan, ty_kind: i32, val: i64 }`, `EvalFrame { ret_flag: i32, fault: i32, steps_rem: i64, ret_val: EvalVal, vars: vec EvalVar }`.
2. `fn:is_eval_scalar_kind(k i32) -> bool`: true for `ty_bool`, `ty_u8`, `ty_u16`, `ty_i32`, `ty_i64`, `ty_u32`, `ty_u64`.
3. `fn:mask_val(k i32, raw i64) -> i64`: exact width normalization (`ty_bool` → `raw != 0 ? 1 : 0`; `ty_u8` → `raw & 255`; `ty_u16` → `raw & 65535`; `ty_u32` → `raw & 4294967295`; `ty_i32` → sign-extended 32-bit via `(cast i64 (cast i32 raw))`; `ty_i64` / `ty_u64` → `raw`).
4. `fn:fn_is_eval_eligible(ws, fn_idx) -> bool`: rejects out-of-bounds `fn_idx`, rejects any function whose effect mask has any bit outside `0` (i.e. `neq (field f effects) (i32 0)` — pure functions only!), rejects non-scalar `ret_tid`, and rejects any param whose type kind fails `is_eval_scalar_kind`.
5. `fn:eval_unop(op i32, v EvalVal) -> EvalVal`:
   - `op_not`: `bool` negation
   - `op_neg`: rejects `i64` min (`-9223372036854775807 - 1`) and `i32` min (`-2147483648`), negates and masks
   - `op_bit_not`: bitwise NOT (`^ -1`) and masks
6. `fn:eval_binop(op i32, a EvalVal, b EvalVal) -> EvalVal`:
   - Signed vs unsigned dispatch for `op_div`, `op_mod`, `op_lt`, `op_lte`, `op_gt`, `op_gte`, `op_shr` (`ty_u8`, `ty_u16`, `ty_u32`, `ty_u64` use unsigned `u64` casts; `ty_i32`, `ty_i64` use signed `i64`).
   - Fail closed (`ok = 0`) on `div`/`mod` by 0, `INT64_MIN / -1`, `INT32_MIN / -1`, or shift amount `< 0` or `>= width`.
   - Exact wrapping/masking via `mask_val` for `add`, `sub`, `mul`, `bit_and`, `bit_or`, `bit_xor`, `shl`, `shr`.
7. `fn:eval_expr_rec(ws, eid, vars, steps_rem, depth_rem, call_depth) -> EvalVal`:
   - Decrements `steps_rem`; fails closed if `steps_rem <= 0` or `depth_rem <= 0`.
   - Handles `ex_bool`, `ex_i32`, `ex_i64`, `ex_u8`, `ex_u16`, `ex_u32`, `ex_u64`, `ex_var` (reverse scan of `vars`), `ex_unop`, `ex_binop` (with short-circuit `op_and` / `op_or`), `ex_cast` (using `target_tid` kind + `mask_val`), and `ex_call` (when `callee_is_extern == 0`, `call_depth > 0`, `fn_is_eval_eligible(ws, callee_idx)`).
8. `fn:eval_block_rec(ws, off, len, frame, depth_rem, call_depth) -> void`:
   - Saves `vars_mark = vec_len(frame.vars)` on entry and truncates `frame.vars` back to `vars_mark` on exit (lexical block scoping!).
   - Handles `st_let` (evaluates `s.a`, pushes `EvalVar`), `st_set` (evaluates `s.a`, updates innermost matching `EvalVar` by `s.name_span`), `st_if` (evaluates `s.a`, recurses `list_off/list_len` or `else_off/else_len`), `st_while` (bounded loop `while (and (gt steps_rem 0) (and (eq ret_flag 0) (eq fault 0)))` with `(decreases (var steps_rem))`!), `st_ret` (evaluates `s.a`, sets `ret_val` + `ret_flag = 1`), `st_expr` (evaluates `s.a`).
   - Any unsupported statement kind sets `frame.fault = 1` (fail closed).
9. `fn:eval_fn_scalar`, `fn:eval_const_expr`, `fn:eval_expr_with_params`, `fn:parse_val_from_text`, `fn:format_eval_val`, `fn:format_eval_val_sexpr`:
   - `parse_val_from_text`: handles `"true"`, `"false"`, optional leading `'-'`, decimal digits, unsigned 64-bit values up to `UINT64_MAX`, fails closed on invalid characters or empty input.
   - `format_eval_val`: prints `"true"`/`"false"` for `ty_bool`, unsigned decimal for `ty_u8`/`ty_u16`/`ty_u32`/`ty_u64` (via `buf::fn:buf_push_u64_dec` or unsigned loop), signed decimal for `ty_i32`/`ty_i64` (handling `INT64_MIN` safely!).
   - `format_eval_val_sexpr`: emits `(bool true)`, `(i64 -100)`, `(u32 42)`, etc.

- [ ] **Step 3: Verify `telos_sh_eval.telos` compiles and passes Z3**

Run:
```bash
/home/darkfell/dev/project_telos/build/telos ws verify --dir /home/darkfell/dev/project_telos/self --module telos_sh_eval
wc -c /home/darkfell/dev/project_telos/self/modules/telos_sh_eval.telos
```
Expected: `0` diagnostics, size strictly `< 85000` bytes.

- [ ] **Step 4: Commit Task 1**

```bash
cd /home/darkfell/dev/project_telos
git add self/telos.workspace.json self/modules/telos_sh_eval.telos
git commit -m "feat(telos): add Z3-verified fuel-bounded scalar AST evaluator (telos_sh_eval)"
```

---

### Task 2: Concrete Witness Output Evaluation in `explain` (`telos_sh_explain_z3.telos` & `telos_sh_explain.telos`)

**Files:**
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_explain_z3.telos:1-35, 550-600`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_explain.telos:94-126, 390-410`

**Interfaces:**
- Consumes: `telos_sh_eval` (`EvalVal`, `fn_is_eval_eligible`, `parse_val_from_text`, `eval_fn_scalar`, `format_eval_val`)
- Produces: Populated `WitnessEx.evaluated_jit` (`0` or `1`) and `WitnessEx.observed_output` (`StrSpan`) emitted in both JSON (`"evaluated_jit":true,"observed_output":"..."`) and Markdown tables.

- [ ] **Step 1: Extend `WitnessEx` and evaluate valid witnesses in [telos_sh_explain_z3.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_explain_z3.telos#L17-L23)**

Add `(import "telos_sh_eval" (as "eval"))` and update `WitnessEx`:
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
Add helper `fn:eval_witness_for_fn(ws, audit, mod_idx, fn_idx, aoff, alen)` that:
- Returns immediately if `(not (eval::fn:fn_is_eval_eligible ws fn_idx))` or `alen != f.params_len`.
- Maps each param `pi` to its matching `WitnessArg` (by param index/name), parses via `eval::fn:parse_val_from_text`, calls `eval::fn:eval_fn_scalar`, and if `res.ok == 1` formats `res` via `eval::fn:format_eval_val` and returns `(1, interned_span)`.
- Call `eval_witness_for_fn` when pushing valid examples (when `is_rej == 0`); set `evaluated_jit = 0` and `span_empty` for rejected examples.

- [ ] **Step 2: Emit `evaluated_jit` and `observed_output` in [telos_sh_explain.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_explain.telos#L94-L126)**

```diff
-      (expr (call "fn:ps" (var out) (str_z "],\"evaluated_jit\":false,\"observed_output\":\"\",\"violated_clause\":")))
+      (expr (call "fn:ps" (var out) (str_z "],\"evaluated_jit\":")))
+      (expr (call "json::fn:json_push_bool" (var out) (neq (field (var ex) evaluated_jit) (i32 0))))
+      (expr (call "fn:ps" (var out) (str_z ",\"observed_output\":")))
+      (expr (call "fn:audit_push_json_sp" (var audit) (field (var ex) observed_output) (var out)))
+      (expr (call "fn:ps" (var out) (str_z ",\"violated_clause\":")))
```
In Markdown witness table (around line 393), include `| Observed Output |` column rendering `observed_output` (or `—` when `evaluated_jit == 0`).

- [ ] **Step 3: Build Stage-1 self-host compiler and verify concrete output on `lithos_lease`**

Run:
```bash
cd /home/darkfell/dev/project_telos
./build/telos ws verify --dir self --module telos_sh_explain_z3
./build/telos ws verify --dir self --module telos_sh_explain
./build/telos ws build --dir self --bin /tmp/telos_e1_t2 -O2
/tmp/telos_e1_t2 ws explain --dir /home/darkfell/dev/project_lithos/telos --module lithos_lease --include-private --json | grep -o '"evaluated_jit":true,"observed_output":"[^"]*"' | head -n 5
```
Expected: At least one `"evaluated_jit":true,"observed_output":"..."` match for `lithos_lease_masks_conflict`.

- [ ] **Step 4: Commit Task 2**

```bash
cd /home/darkfell/dev/project_telos
git add self/modules/telos_sh_explain_z3.telos self/modules/telos_sh_explain.telos
git commit -m "feat(explain): evaluate Z3 valid witnesses via telos_sh_eval for concrete observed_output"
```

---

### Task 3: Structured `SpecAmbiguity` Mutation Audit, `(test ...)` Killing & Equivalent-Mutant Filtering (`telos_sh_explain_mut.telos` & `telos_sh_explain.telos`)

**Files:**
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_explain_mut.telos:1-227`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_explain.telos:55-76, 161-295, 422-446, 580-660`

**Interfaces:**
- Consumes: `telos_sh_eval`, `telos_sh_explain_z3` (`FnZ3Audit`, `WitnessEx`, `WitnessArg`), `telos_sh_explain_render` (`render_expr_sexpr`), `telos_sh_vc` (`verify_fn_isolated`)
- Produces:
  - `(struct "MutQuestion" (vis public) ...)` with `mutant_id`, `operator_name`, `line`, `question_text`, `current_output`, `mutant_output`, `original_sexpr`, `mutated_sexpr`, `suggested_test_sexpr`
  - `MutAudit { audited, total, killed_contract, killed_test, pool, questions: vec MutQuestion }`
  - `fn:audit_fn_mutations(ws, mod_idx, fn_idx, audit, max_mutants, timeout_ms) -> MutAudit`
  - Structured JSON array `ambiguity_questions` + effective `strength` promotion (`partial` when surviving ambiguities > 0, `strong` when 0 surviving ambiguities with non-vacuous `ensures`).

- [ ] **Step 1: Upgrade `MutAudit` and candidate generation in [telos_sh_explain_mut.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_explain_mut.telos)**

1. Add imports `(import "telos_sh_eval" (as "eval"))`, `(import "telos_sh_explain_render" (as "er"))`, `(import "telos_sh_explain_z3" (as "ez3"))`, `(import "telos_sh_vc_smt" (as "smt"))`, `(import "telos_sh_vc_expr" (as "vce"))`.
2. Define `MutQuestion` (all 9 fields from Spec Section 4.3) and update `MutAudit.questions` to `(vec (struct "MutQuestion"))`.
3. In `collect_expr_muts`, in addition to existing `const +1` (`dk = 13`), also emit `const -1` (`dk = 14`, description `"const -1"`) when `i64_val > -2147483647` so lower-boundary perturbations are tested too.
4. Add helper `fn:check_tests_kill_mutant(ws, mod_idx, fn_idx, orig_eid, orig_expr, mut_expr) -> bool`:
   - Iterates `ws.tests`; for each test matching `resolved_mod_idx == mod_idx && resolved_fn_idx == fn_idx && has_expect != 0`:
     - Evaluates each test arg via `eval::fn:eval_const_expr` and expected output via `eval::fn:eval_const_expr`.
     - Evaluates mutated function (`ws.exprs[orig_eid] = mut_expr`) via `eval::fn:eval_fn_scalar`.
     - If mutated result fails (`ok == 0`) or differs from expected (`val != expect.val`), verifies original function passes (`ws.exprs[orig_eid] = orig_expr`, matches `expect.val`). If original passes and mutant fails, restores `mut_expr` (or caller restores `orig_expr`) and returns `true`.
5. Add helper `fn:find_distinguishing_input(ws, mod_idx, fn_idx, audit, orig_eid, orig_expr, mut_expr, out_args, out_cur, out_mut) -> i32`:
   - **Phase A (Witnesses):** Iterate `audit.valid`, parse each witness's `WitnessArg[]`, evaluate original vs mutated; if both succeed and `cur.val != mut.val`, return `1` (found!).
   - **Phase B (Boundary Probes):** Collect up to 8 integer constants from the function's `(requires)` and body (`-1, 0, 1, c-1, c, c+1`, plus `0/1` for `bool`), build candidate tuples (for 1-param: all probes; for 2–3 params: cross/diagonal against witness #0), check every `(requires)` expr via `eval::fn:eval_expr_with_params`, and compare `eval(orig, args)` vs `eval(mut, args)`. Return `1` on first divergence.
   - **Phase C (Z3 Equivalence / Difference Probe):** If Phases A & B found no divergence on a scalar pure function, build a compact SMT query asserting the function's parameter sorts + `(requires)` + `(not (= orig_expr_smt mut_expr_smt))` (when both subexpressions translate cleanly with no unsupported local bindings) via `smt`/`vce` + `z3_ffi`, parse model into `EvalVal[]`, and verify `eval(orig) != eval(mut)`. If SAT and diverging, return `1`. If UNSAT or still identical across all probes, return `0` (equivalent mutant → filter out!).
6. For each non-equivalent surviving mutant:
   - Render `original_sexpr` (before swap) and `mutated_sexpr` (while swapped) via `er::fn:render_expr_sexpr`.
   - Build `mutant_id = "mut_<fn_idx>_<cand_idx>"`, `operator_name` via `push_desc`, `question_text` with concrete param bindings + `current_output` vs `mutant_output`, and `suggested_test_sexpr = (test "test:pin_<fn_name>_m<cand_idx>" (target "<fn_id>") (args <typed_args>) (expect <typed_cur_out>))`.
   - For non-scalar functions (`not fn_is_eval_eligible`), emit structured fallback `MutQuestion` with `current_output = "non-scalar"`, `mutant_output = "survived Z3"`, `suggested_test_sexpr = ""`.

- [ ] **Step 2: Update JSON/Markdown emission & strength promotion in [telos_sh_explain.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_explain.telos)**

1. Update `emit_mut_questions_json` to emit the structured JSON array of `MutQuestion` objects (`mutant_id`, `operator_name`, `line`, `question_text`, `current_output`, `mutant_output`, `original_sexpr`, `mutated_sexpr`, `suggested_test_sexpr`).
2. Update `emit_one_fn` effective strength computation when `ma.audited != 0`:
   - If `vec_len(ma.questions) > 0`: effective strength = `1` (`partial`), reason = `"<N> surviving SpecAmbiguity mutant(s) not yet pinned by contracts or tests"`.
   - Else if baseline `audit.strength` is `0` (`strong`) or `1` (`partial`): effective strength = `0` (`strong`), reason = `"All non-equivalent mutants killed by contracts/tests"`.
3. Update `explain_to_buf_ex` call site to pass `(borrow audit)` into `emut::fn:audit_fn_mutations`.
4. Update Markdown mutation section to print each `MutQuestion.question_text` cleanly.

- [ ] **Step 3: Build Stage-1 binary and smoke-test `project_prisma/tests/contract-audit.test.js`**

Run:
```bash
cd /home/darkfell/dev/project_telos
./build/telos ws verify --dir self --module telos_sh_explain_mut
./build/telos ws verify --dir self --module telos_sh_explain
./build/telos ws build --dir self --bin /tmp/telos_e1_t3 -O2
TELOS_BIN=/tmp/telos_e1_t3 node --test /home/darkfell/dev/project_prisma/tests/contract-audit.test.js
```
Expected: **ALL 3 tests** in `contract-audit.test.js` PASS (both previously failing tests now green!).

- [ ] **Step 4: Commit Task 3**

```bash
cd /home/darkfell/dev/project_telos
git add self/modules/telos_sh_explain_mut.telos self/modules/telos_sh_explain.telos
git commit -m "feat(explain): structured SpecAmbiguity cards, test-based mutant killing, and equivalent-mutant filtering"
```

---

### Task 4: `project_telos` E1 Regression Tests, Stage-2 == Stage-3 Fixed Point & Bootstrap Refresh

**Files:**
- Modify: `/home/darkfell/dev/project_telos/tests/test_telos_self_host.sh`
- Refresh: `/home/darkfell/dev/project_telos/bootstrap/telos_stage0.ll.xz` & `.sha256`
- Install: `/home/darkfell/dev/project_telos/build/telos` & `/home/darkfell/.local/bin/telos`

**Interfaces:**
- Consumes: Tasks 1–3 (`telos_sh_eval`, `telos_sh_explain_z3`, `telos_sh_explain_mut`, `telos_sh_explain`)
- Produces: Verified self-hosted `build/telos` + `~/.local/bin/telos` binary and updated Stage-0 bootstrap artifact.

- [ ] **Step 1: Add Track E1 regression suite to [test_telos_self_host.sh](file:///home/darkfell/dev/project_telos/tests/test_telos_self_host.sh)**

Append a focused test section verifying:
1. Pure scalar function with loop & helper call produces `"evaluated_jit":true` and exact `"observed_output"` in `telos ws explain --json`.
2. Under-specified `clamp_pos` with `--with-mutations --json` reports `strength == "partial"`, structured `ambiguity_questions[0]` with `mutant_id`, `operator_name`, `current_output != mutant_output`, `original_sexpr`, `mutated_sexpr`, and valid `suggested_test_sexpr`.
3. Appending `suggested_test_sexpr` to the module and re-running `--with-mutations --json` yields `killed_by_test >= 1`, `ambiguity_questions == []`, and `strength == "strong"`.
4. Module size guard asserting every `self/modules/*.telos` is `< 85,000` bytes.

- [ ] **Step 2: Run full `project_telos` CTest fixed-point suite & refresh bootstrap**

Run:
```bash
cd /home/darkfell/dev/project_telos
# Verify module size cap
for f in self/modules/*.telos; do sz=$(wc -c < "$f"); test "$sz" -lt 85000 || { echo "TOO BIG: $f ($sz)"; exit 1; }; done
# Build Stage-1 -> Stage-2 -> Stage-3 fixed-point via CTest
ctest --test-dir build --output-on-failure
```
Refresh `bootstrap/telos_stage0.ll.xz` + `.sha256` from the freshly verified compiler, install the Stage-3 binary to `/home/darkfell/dev/project_telos/build/telos` and `/home/darkfell/.local/bin/telos`, and verify:
```bash
(cd /home/darkfell/dev/project_telos/bootstrap && sha256sum -c telos_stage0.ll.xz.sha256)
cd /home/darkfell/dev/project_prisma && npm test
```
Expected: `2/2` `project_telos` CTests PASS, `sha256sum -c` OK, and **28/28** `project_prisma` tests PASS!

- [ ] **Step 3: Commit & push `project_telos`**

```bash
cd /home/darkfell/dev/project_telos
git add tests/test_telos_self_host.sh bootstrap/telos_stage0.ll.xz bootstrap/telos_stage0.ll.xz.sha256
git commit -m "test(telos): add Track E1 contract audit regressions and refresh Stage-0 bootstrap"
git push origin main
```

---

### Task 5: Shared Workspace Audit Summary & `POST /api/explain/workspace` Bridge Endpoint (`project_prisma`)

**Files:**
- Create: `/home/darkfell/dev/project_prisma/src/model/audit-summary.js`
- Modify: `/home/darkfell/dev/project_prisma/server/studio-bridge.mjs:15-20, 885-960`
- Modify: `/home/darkfell/dev/project_prisma/src/model/workspace-io.js:235-285`
- Modify: `/home/darkfell/dev/project_prisma/tests/contract-audit.test.js`

**Interfaces:**
- Consumes: Pure-Telos `telos ws explain --dir ... --json`
- Produces:
  - `summarizeWorkspaceAudit(functions)` → `{ total_functions, counts: { strong, partial, unconstrained, vacuous, tautological }, mutations_audited, total_mutants, killed_by_contract, killed_by_test, surviving_ambiguities, kill_rate_pct }`
  - `sortWorkspaceAuditFunctions(functions)` → severity-sorted copy (`vacuous` → `tautological` → `partial` desc ambiguities → `unconstrained` → `strong`)
  - `POST /api/explain/workspace` in `server/studio-bridge.mjs`
  - `session.explainWorkspaceSummary(opts)` in `src/model/workspace-io.js`

- [ ] **Step 1: Write failing tests in [contract-audit.test.js](file:///home/darkfell/dev/project_prisma/tests/contract-audit.test.js)**

Add two test cases:
1. Unit test for `summarizeWorkspaceAudit` and `sortWorkspaceAuditFunctions` (verifies exact counts, `kill_rate_pct` rounding to 1 decimal, `null` when `total_mutants === 0`, and deterministic priority ordering).
2. Integration test for `POST /api/explain/workspace` on a temp workspace + `project_lithos/telos` (verifies path traversal 403, summary counts, LRU cache hit on second call, cache invalidation after `POST /api/pin-test`, and `withMutations: true` kill rate computation).

- [ ] **Step 2: Run test to verify failure**

Run: `cd /home/darkfell/dev/project_prisma && node --test tests/contract-audit.test.js`
Expected: FAIL (cannot find module `audit-summary.js` / 404 on `/api/explain/workspace`).

- [ ] **Step 3: Implement `src/model/audit-summary.js`, `POST /api/explain/workspace`, and `explainWorkspaceSummary`**

Create `/home/darkfell/dev/project_prisma/src/model/audit-summary.js`:
```js
const SEVERITY_RANK = {
  vacuous: 0,
  tautological: 1,
  partial: 2,
  unconstrained: 3,
  strong: 4,
};

export function normalizeStrength(raw) {
  const s = String(raw || 'unconstrained').toLowerCase().trim();
  return Object.prototype.hasOwnProperty.call(SEVERITY_RANK, s) ? s : 'unconstrained';
}

export function summarizeWorkspaceAudit(functions = []) {
  const list = Array.isArray(functions) ? functions : [];
  const counts = { strong: 0, partial: 0, unconstrained: 0, vacuous: 0, tautological: 0 };
  let mutationsAudited = false;
  let totalMutants = 0;
  let killedByContract = 0;
  let killedByTest = 0;
  let survivingAmbiguities = 0;

  for (const fn of list) {
    if (!fn || typeof fn !== 'object') continue;
    counts[normalizeStrength(fn.strength)] += 1;
    if (fn.mutations_audited) {
      mutationsAudited = true;
      totalMutants += Number(fn.total_mutants) || 0;
      killedByContract += Number(fn.killed_by_contract) || 0;
      killedByTest += Number(fn.killed_by_test) || 0;
      survivingAmbiguities += Array.isArray(fn.ambiguity_questions) ? fn.ambiguity_questions.length : 0;
    }
  }

  const killed = killedByContract + killedByTest;
  const killRatePct = totalMutants > 0 ? Math.round((killed / totalMutants) * 1000) / 10 : null;

  return {
    total_functions: list.length,
    counts,
    mutations_audited: mutationsAudited,
    total_mutants: totalMutants,
    killed_by_contract: killedByContract,
    killed_by_test: killedByTest,
    surviving_ambiguities: survivingAmbiguities,
    kill_rate_pct: killRatePct,
  };
}

export function sortWorkspaceAuditFunctions(functions = []) {
  return [...(Array.isArray(functions) ? functions : [])].sort((a, b) => {
    const sa = SEVERITY_RANK[normalizeStrength(a?.strength)];
    const sb = SEVERITY_RANK[normalizeStrength(b?.strength)];
    if (sa !== sb) return sa - sb;
    const aa = Array.isArray(a?.ambiguity_questions) ? a.ambiguity_questions.length : 0;
    const ab = Array.isArray(b?.ambiguity_questions) ? b.ambiguity_questions.length : 0;
    if (ab !== aa) return ab - aa;
    const modCmp = String(a?.module_name || '').localeCompare(String(b?.module_name || ''));
    if (modCmp !== 0) return modCmp;
    return String(a?.fn_name || '').localeCompare(String(b?.fn_name || ''));
  });
}
```
Wire `POST /api/explain/workspace` in `server/studio-bridge.mjs` reusing `resolveSafePath`, `explainCache` (keyed with `mode: 'workspace'`), and `summarizeWorkspaceAudit(parsed.functions)`. Add `explainWorkspaceSummary` in `src/model/workspace-io.js` calling `POST /api/explain/workspace`.

- [ ] **Step 4: Run tests to verify pass**

Run: `cd /home/darkfell/dev/project_prisma && npm test`
Expected: All tests PASS (30/30).

- [ ] **Step 5: Commit Task 5**

```bash
cd /home/darkfell/dev/project_prisma
git add src/model/audit-summary.js server/studio-bridge.mjs src/model/workspace-io.js tests/contract-audit.test.js
git commit -m "feat(prisma): add shared audit summary model and POST /api/explain/workspace endpoint"
```

---

### Task 6: Prisma Studio Right-Rail **Audit** Dashboard Tab, Live Pin Sync & Daemon Restart (`project_prisma`)

**Files:**
- Create: `/home/darkfell/dev/project_prisma/src/components/workspace-audit-panel.js`
- Modify: `/home/darkfell/dev/project_prisma/demo/studio.html:36-43, 184-200`
- Modify: `/home/darkfell/dev/project_prisma/src/live/studio.js`
- Modify: `/home/darkfell/dev/project_prisma/src/live/studio.css`
- Modify: `/home/darkfell/dev/project_prisma/tests/contract-audit.test.js`

**Interfaces:**
- Consumes: `src/model/audit-summary.js` (`summarizeWorkspaceAudit`, `sortWorkspaceAuditFunctions`), `session.explainWorkspaceSummary`
- Produces:
  - `renderWorkspaceAuditPanelHtml(auditState)` — pure, unit-testable HTML renderer for KPI strip, stacked kill-rate bar, filter/search row, and severity-sorted function triage list.
  - Right-rail `#tabAuditBtn` / `#panelAudit`, header `#auditWsBtn`, one-click `jumpToAuditedFunction(modName, fnId)`, and live KPI recomputation inside `fetchSingleFnExplain` / `handlePinBehavior`.

- [ ] **Step 1: Write failing UI renderer test in [contract-audit.test.js](file:///home/darkfell/dev/project_prisma/tests/contract-audit.test.js)**

Add test verifying `renderWorkspaceAuditPanelHtml` renders:
- 4 KPI tiles (`Strong`, `Partial / Open`, `Unconstrained`, `Kill Rate`),
- Stacked kill bar segments (`data-kill-bar="1"`),
- Severity-sorted rows (with `partial` before `strong`),
- Filter chips (`needs-audit`, `strong`, `unconstrained`, `all`) and search filtering,
- Standalone disabled state when `bridgeAvailable === false`.

- [ ] **Step 2: Run test to verify failure**

Run: `cd /home/darkfell/dev/project_prisma && node --test tests/contract-audit.test.js`
Expected: FAIL (cannot find `workspace-audit-panel.js`).

- [ ] **Step 3: Implement `workspace-audit-panel.js` and wire into `demo/studio.html`, `src/live/studio.js`, `src/live/studio.css`**

1. Create `/home/darkfell/dev/project_prisma/src/components/workspace-audit-panel.js` exporting `renderWorkspaceAuditPanelHtml({ bridgeAvailable, loading, mutating, error, functions, filter, moduleFilter, query, includePrivate })`.
2. In `demo/studio.html`:
   - Add `<button class="btn" id="auditWsBtn" type="button" title="Audit workspace contracts">Audit</button>` in `.ws-actions`.
   - Add `<button class="right-tab" id="tabAuditBtn" type="button" role="tab" aria-selected="false" aria-controls="panelAudit">Audit <span class="tab-badge" id="auditBadgeCount">0</span></button>` in `.right-tabs`.
   - Add `<div class="right-panel" id="panelAudit" role="tabpanel" aria-labelledby="tabAuditBtn" hidden><div class="rail-scroll audit-scroll" id="studioAuditHost"></div></div>`.
3. In `src/live/studio.js`:
   - Extend `setRightTab(tab)` to handle `'inspector' | 'audit' | 'live'`.
   - Add `state.workspaceAudit = { loading, mutating, error, functions, filter: 'all', moduleFilter: '', query: '', includePrivate: false }`.
   - Implement `runWorkspaceAudit({ withMutations = false, forceRefresh = false })` calling `session.explainWorkspaceSummary(...)`, merging all returned functions into `state.contractAudits` + `canvas.mergeContractAudits(...)`, and updating `#auditBadgeCount`.
   - Implement `jumpToAuditedFunction(modName, fnId)`: drills canvas to `mod:${modName}`, selects `mod:${modName}::${fnId}`, switches right rail to `'inspector'` with `state.activeFunctionTab = 'audit'`, and renders Inspector.
   - Update `fetchSingleFnExplain` (which `handlePinBehavior` calls automatically after pinning) to also replace the matching entry in `state.workspaceAudit.functions` and re-render `#studioAuditHost` + `#auditBadgeCount` in place!
4. Add cohesive dark-theme CSS rules in `src/live/studio.css` for `.wa-kpi-grid`, `.wa-kill-bar`, `.wa-filter-row`, `.wa-fn-row`, matching existing `.ca-*` tokens.

- [ ] **Step 4: Run full `project_prisma` test suite & restart live `:4174` Studio Bridge daemon**

Run:
```bash
cd /home/darkfell/dev/project_prisma && npm test
```
Expected: All tests PASS (31/31).

Restart `studio-bridge` (`:4174`) cleanly on the updated code and verify via `curl`:
```bash
curl -s http://127.0.0.1:4174/api/health
curl -s -X POST http://127.0.0.1:4174/api/explain/workspace \
  -H 'content-type: application/json' \
  -d '{"workspaceDir":"/home/darkfell/dev/project_lithos/telos","module":"lithos_lease","includePrivate":true,"withMutations":true}' | head -c 400
```
Expected: `200` JSON with `ok: true`, populated `summary`, `evaluated_jit: true`, and `kill_rate_pct`.

- [ ] **Step 5: Commit & push `project_prisma`**

```bash
cd /home/darkfell/dev/project_prisma
git add src/components/workspace-audit-panel.js demo/studio.html src/live/studio.js src/live/studio.css tests/contract-audit.test.js
git commit -m "feat(prisma): add right-rail Workspace Contract Audit dashboard with live pin sync"
git push origin main
```
