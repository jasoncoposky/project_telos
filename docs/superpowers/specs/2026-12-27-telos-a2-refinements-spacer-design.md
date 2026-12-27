# Milestone A2 Design Specification: Struct Refinement Types (`ir_version 12`) & Hybrid Houdini + Z3 Spacer Invariant Synthesis

**Date:** 2026-12-27
**Parent Repo:** `project_telos` (v1.0.0 GA)

---

## 1. Goal
Eliminate the two largest sources of manual specification boilerplate in Telos:
1. **Flux-Style Struct Refinement Types (`ir_version 12`):** Declare data invariants once on `(struct ... (invariant ...))`; `TelosVcProver` proves them at every `struct_init` / `field_set` and assumes them automatically on every parameter, `ref`/`mut_ref`, `vec` element, and callee return of that struct type.
2. **Hybrid Houdini + Z3 Spacer CHC Loop-Invariant Synthesis:** Automatically synthesize missing or weak `while` loop invariants during `verify` using fast Houdini template mining + Z3's built-in `z3::fixedpoint` Spacer CHC engine (re-verified bit-precisely by `TelosVcProver`), plus `telos synth-invariants [--write]` / MCP `telos_synth_invariants` to materialize them into canonical `.telos` source files.

---

## 2. Struct Refinement Types (`ir_version 12`)

### 2.1 IR & Bijective Codecs
- Bump `kMaxIrVersion = 12` in `include/telos/ir.hpp` (100% backwards-compatible with `ir_version 1..11`).
- Add `std::vector<Expr> invariants;` to `StructDecl` (`operator==` default preserved).
- **S-expr syntax (`src/ir/codec_sexpr.cpp`):**
  ```lisp
  (struct "StrSpan" (vis public)
    (field off i32)
    (field len i32)
    (invariant (gte (var off) (i32 0)) (gte (var len) (i32 0))))
  ```
  - Multiple `(invariant ...)` clauses allowed inside `(struct ...)`, encoded deterministically after `(field ...)` entries when non-empty.
- **JSON & Lite3 (`src/ir/codec_lite3.cpp`):** Optional `"invariants": [Expr, ...]` array field on struct definitions (omitted when empty for `ir_version <= 11` wire compatibility).
- **Monomorphizer (`src/ir/monomorphize.cpp`):** Substitutes `type_params` in `StructDecl::invariants` identically to `fields` when instantiating generic structs.
- **Type Checker (`src/ir/typecheck.cpp`):** Validates each invariant expression with all struct fields bound in lexical scope (`bool` type required; side-effect-free `Pure`/`read_mem` only — rejects `write_mem`/`alloc`/`io`/`ffi`/`lock`/`thread`). Also requires `ir_version >= 12` when any `StructDecl` carries `invariants`.

### 2.2 Verification & Propagation (`src/verify/vc_prover.cpp`)
- **Non-Vacuity (`StructInvariantVacuous`):** For every struct with non-empty `invariants`, check `SAT(conj(invariants))` over symbolic struct fields; reject UNSAT invariants fail-closed.
- **Proof Obligations (`StructInvariantViolation` + Z3 counterexample):**
  - At `(struct_init "S" e1 ... ek)`: substitute field variables with `e1..ek` and prove `conj(S.invariants)`.
  - At `(field_set var fname val)`: prove `conj(S.invariants)` on the updated struct state `(old fields with fname := val)`.
- **Automatic Assumptions (Zero Boilerplate):**
  - Function parameters of type `S`, `ref<S>`, `mut_ref<S>`, `own<S>` (and nested refined struct fields up to bounded depth 4) automatically assume `S.invariants` at function entry.
  - Values returned by calls returning `S` or read from `vec_borrow`/`vec_get` of `vec<S>` automatically assume `S.invariants`.
- **Explainer Integration (`src/verify/contract_explainer.cpp`):** Surfaces referenced struct invariants in `FunctionContractExplanation::requires_english` / `security_notes` (and Markdown/JSON reports) so humans see the complete effective preconditions.

---

## 3. Hybrid Houdini + Z3 Spacer CHC Loop-Invariant Synthesis

### 3.1 Zero-LLVM Synthesis Engine (`include/telos/invariant_synth.hpp`, `src/verify/invariant_synth.cpp`)
- **Activation:** Controlled by `VerifyOptions::auto_synth_invariants = true` (default `true`; opt-out via `--no-synth-invariants` CLI flag and `auto_synth_invariants: false` in MCP). Runs automatically in `TelosVcProver` whenever a `while` loop has empty `invariants` OR its existing invariants fail base/inductive/downstream body or postcondition checks.
- **Tier 1 — Fast Houdini Template Mining:**
  - Collects modified loop variables, loop guard comparisons, initial values, and in-scope `slice_len`/`vec_len`/`buf_len` expressions.
  - Generates candidate atomic predicates (`v >= 0`, `v >= init_v`, `v <= limit`, `v < limit`, `lo <= hi`, `acc >= 0`, unmodified slice/vec length preservation).
  - Iteratively prunes candidates failing entry base case (`Pre => C`), then loops pruning candidates failing inductive preservation (`(∧C ∧ Guard) => C'`) until fixed point.
- **Tier 2 — Z3 Spacer CHC Engine (`z3::fixedpoint`, `engine = spacer`):**
  - Triggered if Tier 1's surviving conjunction cannot discharge loop body safety VCs (bounds/div0/overflow) or post-loop `ensures`.
  - Encodes the loop's integer state vector `S` as a 3-rule CHC system (`Init(S) => Inv(S)`, `Inv(S) ∧ Guard(S) ∧ Trans(S,S') => Inv(S')`, `Inv(S) ∧ Bad(S) => false`) in `z3::fixedpoint` with `params.set("engine", "spacer")` and bounded timeout (default `2000ms`).
  - Translates Spacer's `fp.get_answer()` `z3::expr` back into canonical Telos IR `Expr` (`and`/`or`/`not`/`<=`/`<`/`>=`/`>`/`=`/`+`/`-`/`*`).
- **Fail-Closed Soundness Gate:** Every synthesized candidate (from Houdini OR Spacer) is **re-verified through `TelosVcProver`'s standard bit-precise bitvector checks** before acceptance. Spacer is an untrusted oracle; `TelosVcProver` remains the sole soundness barrier.
- **Reporting:** Populates `VcReport::synthesized_invariants` (`fn_id`, `loop_json_path`, `engine`, `invariants_sexpr`).

### 3.2 Materialization CLI & 19th MCP Tool
- `telos synth-invariants --input <file> [--write] [--json]`
- `telos ws synth-invariants [--dir <ws>] [--module <mod>] [--write] [--json]`
- MCP tool #19: `telos_synth_invariants` (`workspace_dir`/`module` or `input`/`source`, `write: bool`, returning synthesized invariants and updated source/verification status).
- With `--write`, splices synthesized `(invariant ...)` clauses into the corresponding `Stmt::While` AST nodes, re-verifies the whole module/workspace fail-closed, and atomically writes canonical S-expr back to disk (zero mutations on failure).
