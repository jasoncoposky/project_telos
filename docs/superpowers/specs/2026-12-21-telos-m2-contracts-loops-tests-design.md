# Project Telos — Milestone 2 (`v0.2`) Design Specification
## Modular Z3 Bitvector Contract Proofs, Verified `while` Loops, Test-to-Contract Soundness ($T \models S$) & Path-Completeness Synthesis

**Date**: 2026-12-21  
**Status**: Proposed (Ready for Review)  
**Repository**: `project_telos` (zero Clang dependency; consumes `project_insight` `INSIGHT_ANALYSIS_ONLY=ON`, `project_dendron`, Z3, and LLVM 18.1.3)

---

## 1. Goal & Scope

Milestone 1 proved the end-to-end zero-Clang compilation spine (`TelosIR` v0.1 → `InsightGraph` CFG+DFG → `insight_analysis` + Z3 → LLVM 18 JIT/AOT ELF) and passed the 3-Layer Clang-18 vs. Telos Bit-for-Bit Parity Gate on `Hello, World!`.

**Milestone 2 (`v0.2`)** upgrades Telos from structural/branch verification into a **full proof-carrying synthesis compiler** where humans and AI agents collaborate strictly on Intent, Contracts, and Verified Tests:

1. **Modular CLI/MCP Architecture Cleanup** (opening step from Milestone 1 final review): Split `src/cli/main.cpp` (2,313 LOC) into focused units (`cli_common`, `cli_commands`, `mcp_server`, thin `main.cpp`) with zero regressions before layering Milestone 2 commands.
2. **Additive `TelosIR` v0.2 Extensions** (100% backward-compatible with Milestone 1 `ir_version: 1` modules):
   - `Stmt::While { cond, invariants[], decreases?, body }`
   - Optional `requires_exprs[]` and `ensures_exprs[]` on `ExternFuncDecl`
   - First-class `TestDecl` on `TelosModule` (`id`, `target_fn_id`, literal `args[]`, optional literal `expected_ret`, `synthesized` flag)
   - `TelosPatch` support for `upsert_tests[]` and `remove_test_ids[]`
   - Full bidirectional JSON, direct Lite3 binary, and canonical S-expression codecs preserving exact bijection (`kMaxIrDepth = 128`, `kMaxWireBytes = 1 MiB`)
3. **Modular Z3 Bitvector Verification Condition (`VC`) Prover (`src/verify/vc_prover.cpp`)**:
   - Exact fixed-width bitvector semantics (`i32` ↔ `bv32`, `i64` ↔ `bv64`, `u8` ↔ `bv8`, `bool` ↔ `Bool`) matching LLVM 18 machine semantics bit-for-bit.
   - Explicit signed overflow/underflow VCs (`bvsadd_no_overflow`, `bvssub_no_overflow`, `bvsmul_no_overflow`, `bvsdiv_no_overflow`, `bvneg_no_overflow`) and runtime div-by-zero VCs (`rhs != 0`) with concrete JSON counterexample models (`witness_json`).
   - Function `requires`/`ensures` proofs + non-vacuity (`SAT(requires)`) and non-tautology (`SAT(requires && !ensures)`) contract audits.
   - Pure modular Dafny/Verus-style `while` loop proofs: base-case invariant (`LoopInvariantInit`), havoced inductive step (`LoopInvariantPreserved`), and termination (`LoopTermination`: `decreases >= 0 && decreases' < decreases`).
   - Modular interprocedural `Call` proofs: caller proves `callee.requires(args)` (`PreconditionNotMet`) and assumes `callee.ensures(args, ret)`.
4. **Test-to-Contract Soundness ($T \models S$) & Z3 CFG Path-Completeness Synthesis (`src/verify/test_engine.cpp` + `telos_llvm` JIT Thunk Runner)**:
   - Audits every `TestDecl` against its target's `requires` (`TestViolatesPrecondition`) and `ensures` (`TestContradictsPostcondition`) in Z3 bitvector theory.
   - Executes all `TestDecl`s natively in LLVM 18 ORC `LLJIT` via generated zero-arg wrapper thunks (`__telos_test_thunk_<i>`, zero `libffi` dependency, arbitrary arity/types).
   - Enumerates feasible symbolic CFG paths (branch true/false arms + loop 0-iteration skip and ≥1-iteration entry), checks coverage (`UncoveredFeasiblePath` with concrete Z3 witness when `require_path_complete_tests = true`), and auto-synthesizes missing path-complete `TestDecl`s via Z3 models + ORC `LLJIT` execution (`telos synth-tests` / `telos_synth_tests`).

### Explicit Non-Goals for Milestone 2
- **No algebraic `struct`/`enum`/`slice<T>` or ownership (`own`/`ref`/`mut_ref`) yet** — deferred to Milestone 3.
- **No recursive function termination proofs yet** — direct/mutual recursion inside VC-verified functions emits a clear `RecursionUnsupported` diagnostic; `while` + `decreases` is the verified iteration primitive in v0.2.
- **No Clang dependency inside `project_telos`** and **no modifications to `project_insight` or `project_dendron`**.

---

## 2. Architecture Overview

```mermaid
flowchart TB
    AGENT["AI Agent / Human<br/>(JSON-Schema AST or Bijective S-Expr)"]

    subgraph CLI["telos Modular CLI & --stdio MCP Server (9 Tools, 2 Resources)"]
        MAIN["main.cpp (~80 LOC)"]
        COMMON["cli_common.{hpp,cpp}"]
        CMDS["cli_commands.{hpp,cpp}<br/>schema · fmt · verify · patch · run · build · test · synth-tests"]
        MCP["mcp_server.{hpp,cpp}<br/>+ telos_run_tests · telos_synth_tests"]
        MAIN --> CMDS
        MAIN --> MCP
        CMDS --> COMMON
        MCP --> COMMON
    end

    subgraph IR["telos_ir"]
        MOD["TelosModule (v1 & v2)<br/>+ Stmt::While · Extern contracts · TestDecl · TelosPatch tests"]
        CODEC["Bijective Codecs (JSON · Direct Lite3 · S-Expr)"]
        TC["TelosTypeChecker (Types · Scope · Effects · Loop & Test Validation)"]
        MOD --> CODEC
        MOD --> TC
    end

    subgraph VER["telos_verify (Zero LLVM Dependency)"]
        GL["GraphLowerer → insight::InsightGraph<br/>(+ ControlKind::LoopHeader / LoopExit)"]
        IFDS["insight_analysis: IFDS Uninit · GraphStats · SDGSlicer"]
        VC["vc_prover.cpp (Z3 Bitvector VC Engine)<br/>• bv32/bv64/bv8 Overflow & DivByZero<br/>• requires/ensures + Non-Vacuity/Strength<br/>• Modular While (Invariant + Decreases)<br/>• Modular Call Contracts"]
        TE["test_engine.cpp (Z3 Test Engine)<br/>• T |= S Contract-Test Consistency<br/>• Feasible Path Enumeration & Coverage<br/>• Z3 Witness Input Synthesis"]
        VTM["VerifiedTelosModule (Private Constructor Barrier)"]
        GL --> IFDS --> VTM
        VC --> VTM
        TE --> VTM
    end

    subgraph LLVM["telos_llvm (LLVM 18.1.3 — Accepts ONLY VerifiedTelosModule)"]
        CG["llvm_codegen.cpp<br/>+ While Loop Lowering · ORC LLJIT · AOT ELF · C ABI .h"]
        THUNK["JIT Test Thunk Runner<br/>run_tests_jit() & synth_tests_with_jit()"]
        CG --> THUNK
    end

    AGENT <--> CLI
    CLI --> IR --> VER --> LLVM
```

---

## 3. Section 1: Additive `TelosIR` v0.2 Schema, Codecs & Type Checking

### 3.1 IR Data Model Extensions ([include/telos/ir.hpp](file:///home/darkfell/dev/project_telos/include/telos/ir.hpp))
- **`Stmt::While`**:
  ```cpp
  struct While {
      Expr cond;
      std::vector<Expr> invariants;
      std::optional<Expr> decreases;
      std::vector<Stmt> body;
  };
  ```
- **`ExternFuncDecl` Contracts**:
  Add `std::vector<Expr> requires_exprs;` and `std::vector<Expr> ensures_exprs;` (default empty; 100% source-compatible with v1 aggregate initialization/usage).
- **`TestDecl` on `TelosModule`**:
  ```cpp
  struct TestDecl {
      std::string id;
      std::string target_fn_id;
      std::vector<Expr> args;
      std::optional<Expr> expected_ret;
      bool synthesized = false;
      bool operator==(const TestDecl&) const = default;
  };
  ```
  `TelosModule` gains `std::vector<TestDecl> tests;` (default empty).
- **`TelosPatch` Test Operations**:
  `TelosPatch` gains `std::vector<TestDecl> upsert_tests;` and `std::vector<std::string> remove_test_ids;`.
- **Helper**: `bool uses_v2_features(const TelosModule& mod) noexcept;` returns `true` iff any `FuncDecl` contains a `Stmt::While`, any `ExternFuncDecl` has non-empty `requires_exprs`/`ensures_exprs`, or `!mod.tests.empty()`.

### 3.2 Versioning & Bijection Invariant Across All 3 Codecs
- **Accepted versions**: `decode_json`, `decode_lite3`, and `TelosTypeChecker` accept `ir_version == 1` and `ir_version == 2`.
- **Canonical v1/v2 bijection rule**:
  - `encode_json` and `encode_lite3` emit `mod.ir_version` verbatim. Optional fields (`tests`, extern `requires`/`ensures`) are omitted in JSON/Lite3 when empty if `mod.ir_version == 1` (preserving byte-for-byte Milestone 1 canonical JSON for `Hello, World!`) and always round-trip cleanly when present.
  - `encode_sexpr`:
    - Emits `(ir_version 2)` immediately after `(module "<name>"` ONLY when `mod.ir_version == 2 && !uses_v2_features(mod)` (or emits `(ir_version 1)` ONLY when `mod.ir_version == 1 && uses_v2_features(mod)`).
    - `decode_sexpr` parses optional `(ir_version <1|2>)`; when omitted, sets `mod.ir_version = uses_v2_features(mod) ? 2 : 1`.
    - **Guarantee**: `decode_sexpr(encode_sexpr(mod)) == mod`, `decode_json(encode_json(mod)) == mod`, and `decode_lite3(encode_lite3(mod)) == mod` hold for every valid v1 and v2 `TelosModule`!
- **Canonical S-Expr Forms**:
  - While loop:
    ```lisp
    (while <cond>
      (invariant <expr> ...)
      (decreases <expr>)
      (body <stmt> ...))
    ```
    (`(invariant ...)` and `(decreases ...)` are optional in syntax; the VC prover enforces their presence when verifying loops.)
  - Extern with contracts:
    ```lisp
    (extern "extern:abs32" (c_name "abs") (params (x i32)) (ret i32) (effects pure)
      (requires (gt (var x) (i32 -2147483648)))
      (ensures (gte (var result) (i32 0))))
    ```
  - Test declaration:
    ```lisp
    (test "test:sum_5" (target "fn:sum_to") (args (i32 5)) (expect (i32 10)))
    (test "test:sum_0" (target "fn:sum_to") (synthesized true) (args (i32 0)) (expect (i32 0)))
    ```
    (`(expect <expr>)` is omitted for `Void` target functions; `(synthesized true)` is omitted when `false`.)

### 3.3 `TelosTypeChecker` Extensions ([src/ir/typecheck.cpp](file:///home/darkfell/dev/project_telos/src/ir/typecheck.cpp))
- `Stmt::While`:
  - `cond` must typecheck to `Bool` under current scope.
  - Every `invariants[k]` must be pure (`allowed_effects = EffectBits::Pure`) and typecheck to `Bool` in the enclosing scope (at loop header, BEFORE loop-body locals exist).
  - `decreases` (if present) must be pure and typecheck to `I32` or `I64` in the enclosing scope.
  - `body` is checked in a fresh inner lexical scope.
  - `definite_return` treats `Stmt::While` as `false` (loop condition may be false on entry).
- `ExternFuncDecl` contracts:
  - `requires_exprs[k]` checked as pure `Bool` in extern parameter scope.
  - `ensures_exprs[k]` checked as pure `Bool` in extern parameter scope + `result` (of `ext.ret_type`, when non-`Void`).
- `FuncDecl::ensures_exprs`:
  - Parameter identifiers resolve to the function's **entry parameter values** (immutable entry snapshot — matching standard Hoare/Dafny semantics; parameter reassignment inside `body` mutates the local copy without altering entry parameter bindings in `ensures`).
- `TestDecl`:
  - Reject empty or duplicate `test.id` (`DuplicateTestId`).
  - Resolve `target_fn_id` against `mod.functions` (if missing, emit `UnknownTestTarget` with top-5 `rank_candidates` over function IDs!).
  - Require `args.size() == target.params.size()` (`ArgCountMismatch`).
  - Require every `args[k]` to be a literal (`LitBool`, `LitI32`, `LitI64`, `LitStrZ`, or `Unary::Neg` of `LitI32`/`LitI64`) matching `target.params[k].type` (`NonLiteralTestArg` / `TypeMismatch`).
  - Require `expected_ret` to be absent for `Void` targets and a matching literal for non-`Void` targets (`TypeMismatch` / `NonLiteralTestExpected`).
- Also enforce `kMaxIrDepth` across `Stmt::While` and `TestDecl`.

---

## 4. Section 2: Modular Bitvector Verification Condition (`VC`) Prover

Implemented in `include/telos/vc_prover.hpp` and `src/verify/vc_prover.cpp` (compiled into `telos_verify`, linking `z3` transitively through `dendron_smt_z3`).

### 4.1 Verification Options (`TelosVerifyOptions` Extensions)
```cpp
struct TelosVerifyOptions {
    bool strict_dead_branches = true;
    bool strict_dead_code = true;
    unsigned smt_timeout_ms = 5000;

    // Milestone 2 VC & Test controls
    bool verify_contracts = true;             // Prove requires/ensures, while loops, modular calls, T |= S
    bool strict_overflow_checks = true;       // Prove signed no-overflow on all contracted/looping functions
    bool verify_all_functions_overflow = false; // Also prove no-overflow on uncontracted v1 functions
    bool strict_tautological_ensures = true;  // Reject trivial/tautological postconditions
    bool require_path_complete_tests = false; // Fail verify if any feasible CFG path lacks a TestDecl
};
```
**Backward compatibility guarantee**: All Milestone 1 tests (which have uncontracted, loop-free arithmetic helpers) continue to pass 100% unchanged, while runtime `DivByZero` is checked on **all** functions (under their path condition) and full signed `SignedOverflow` VCs are proved automatically on every function with `requires`/`ensures` or `Stmt::While` (and on all functions when `verify_all_functions_overflow = true`).

### 4.2 Exact Z3 Bitvector Modeling
| `TelosType` | Z3 Sort | Arithmetic / Comparison Ops |
|---|---|---|
| `Bool` | `ctx.bool_sort()` | `&&`, `||`, `!`, `==`, `!=` |
| `I32` | `ctx.bv_sort(32)` | `bvadd`, `bvsub`, `bvmul`, `bvsdiv`, `bvneg`, `bvslt`/`bvsle`/`bvsgt`/`bvsge`, `==`/`!=` |
| `I64` | `ctx.bv_sort(64)` | `bvadd`, `bvsub`, `bvmul`, `bvsdiv`, `bvneg`, `bvslt`/`bvsle`/`bvsgt`/`bvsge`, `==`/`!=` |
| `U8` | `ctx.bv_sort(8)` | `==`, `!=` |
| `StrZ` | Uninterpreted `ctx.bv_sort(64)` handle | Distinct non-null symbolic pointer handles for literals/params |

**Exact Safety VCs Checked Under Current `path_cond`** (using `solver.push()` / `solver.pop()` with `opts.smt_timeout_ms`):
- `BinaryOp::Add`: `Z3_mk_bvsadd_no_overflow(ctx, a, b, true)` AND `Z3_mk_bvsadd_no_underflow(ctx, a, b)` → failure emits `SignedOverflow`.
- `BinaryOp::Sub`: `Z3_mk_bvssub_no_overflow(ctx, a, b)` AND `Z3_mk_bvssub_no_underflow(ctx, a, b, true)` → failure emits `SignedOverflow`.
- `BinaryOp::Mul`: `Z3_mk_bvsmul_no_overflow(ctx, a, b, true)` AND `Z3_mk_bvsmul_no_underflow(ctx, a, b)` → failure emits `SignedOverflow`.
- `UnaryOp::Neg`: `Z3_mk_bvneg_no_overflow(ctx, a)` (i.e., `a != INT_MIN`) → failure emits `SignedOverflow`.
- `BinaryOp::Div`:
  1. `b != 0` → failure emits `DivByZero`.
  2. `Z3_mk_bvsdiv_no_overflow(ctx, a, b)` (i.e., `!(a == INT_MIN && b == -1)`) → failure emits `SignedOverflow`.
- **Short-Circuit Semantics**:
  - `lhs && rhs`: evaluates `lhs`; checks `rhs`'s safety VCs under `path_cond && lhs_val`!
  - `lhs || rhs`: evaluates `lhs`; checks `rhs`'s safety VCs under `path_cond && !lhs_val`!
  - This guarantees `(b != 0) && (100 / b > 5)` proves `DivByZero`-free!

### 4.3 Verification Obligations & Counterexample Witnesses (`witness_json`)
Whenever a VC check (`path_cond && !obligation`) returns `z3::sat`, the prover extracts concrete signed decimal values for all entry parameters and current loop/local variables from `solver.get_model()` into a clean deterministic JSON object string in `RepairDiagnostic::witness_json` (e.g. `{"x": -2147483648}`), with `stage = SynthStage::FormalProof` and exact `json_path`! If Z3 returns `z3::unknown` (timeout), the prover **fails closed** with `code = "ProofTimeout"` (never silently treats `unknown` as proven!).

1. **Contract Non-Vacuity & Strength**:
   - Non-empty `requires_exprs`: verify `SAT(conj(requires))`. UNSAT → `VacuousPrecondition` at `$.functions[i].requires`.
   - Non-empty `ensures_exprs` (when `strict_tautological_ensures = true`): with fresh symbolic `entry_params` and unconstrained fresh `result_sym`, verify `SAT(conj(requires) && !conj(ensures))`. UNSAT → `TautologicalPostcondition` at `$.functions[i].ensures`.
2. **Recursion Guard**:
   - Build static call graph over `mod.functions`; if any cycle exists and `verify_contracts` is active for functions in the cycle, emit `RecursionUnsupported` at the recursive call site `json_path` (Milestone 2 uses verified `while` + `decreases` for iteration).
3. **Function Body Symbolic Execution & Postcondition Proof**:
   - Initialize `entry_env` with fresh symbolic bitvectors for each parameter, `env = entry_env`, `path_cond = conj(requires)`.
   - On `If(cond, then_body, else_body)`:
     - Check safety VCs in `cond`; fork symbolic state into `path_cond && cond_z3` (for `then_body`) and `path_cond && !cond_z3` (for `else_body`).
     - If both branches fall through, merge conservatively into a single continuation state using `z3::ite(cond_z3, then_val, else_val)` for modified outer variables (preventing exponential path explosion across sequential `if` chains!).
   - On `Return(expr)`:
     - Evaluate `ret_val` (checking safety VCs), then for each `ensures_exprs[k]` prove `path_cond => eval(ensures_k, entry_env + {result: ret_val})`. Failure → `PostconditionNotMet` with `witness_json`.
4. **Inductive `Stmt::While` Proof**:
   - Require `!invariants.empty()` (`MissingLoopInvariant`) and `decreases.has_value()` (`MissingLoopDecreases`).
   - **Base Case**: Prove `path_cond => conj(invariants)` at loop entry → failure emits `LoopInvariantInit` + `witness_json`.
   - **Compute Modified Outer Set**: Collect every variable name assigned (`Stmt::Assign`) inside `body` that belongs to an enclosing scope.
   - **Inductive Step & Termination**:
     - Create fresh symbolic bitvectors for every variable in the modified outer set (`loop_env`).
     - Set `loop_cond_pc = conj(requires_entry) && conj(invariants(loop_env)) && cond(loop_env)` (preserving immutable entry params & unmodified outer variables' symbolic equations!).
     - Check safety VCs in `invariants`, `cond`, and `decreases` under appropriate assumptions.
     - Evaluate `d_before = eval(decreases, loop_env)`.
     - Prove `loop_cond_pc => (d_before >= 0)` (signed `bvsge(d_before, 0)`) → failure emits `LoopTermination` + `witness_json`.
     - Symbolically execute `body` from `loop_env` under `loop_cond_pc` (checking all safety VCs, call preconditions, nested loops, and any early `Return` against `ensures`).
     - On normal fallthrough to `after_env`:
       - Prove `after_pc => conj(invariants(after_env))` → failure emits `LoopInvariantPreserved` + `witness_json`.
       - Evaluate `d_after = eval(decreases, after_env)` and prove `after_pc => (d_after < d_before)` (signed `bvslt`) → failure emits `LoopTermination` + `witness_json`.
   - **Post-Loop Continuation**:
     - Havoc modified outer variables to fresh symbolic bitvectors `exit_env` and assume `conj(invariants(exit_env)) && !cond(exit_env)` to continue verifying statements after the loop!
5. **Modular Interprocedural `Call(callee_id, args)` Proof**:
   - Evaluate `arg_vals` (checking safety VCs).
   - For each `callee.requires_exprs[k]`, prove `path_cond => eval(req_k, callee_param_bindings)`. Failure → `PreconditionNotMet` + `witness_json`.
   - Create fresh symbolic `ret_sym` (for non-`Void`), and conjoin `callee.ensures_exprs` (bound to `arg_vals` + `ret_sym`) onto `path_cond`!

---

## 5. Section 3: Test-to-Contract Soundness ($T \models S$) & Z3 Path-Completeness Synthesis

### 5.1 Symbolic Audit & Path Enumeration (`include/telos/test_engine.hpp`, `src/verify/test_engine.cpp` in `telos_verify`)
1. **$T \models S$ Audit (`audit_tests_against_contracts`)** — runs automatically inside `TelosVerifier::verify`:
   - For every `TestDecl` in `mod.tests`:
     - Check `SAT(target.requires(test.args))` in Z3 bitvectors → UNSAT emits `TestViolatesPrecondition` at `$.tests[i]`.
     - Check `SAT(target.ensures(test.args, test.expected_ret))` in Z3 bitvectors → UNSAT emits `TestContradictsPostcondition` at `$.tests[i]`.
2. **Feasible CFG Path Enumeration (`analyze_test_path_coverage`)**:
   - Symbolically walks feasible paths of each `FuncDecl` (each `If` true/false arm; each `While` 0-iteration skip path `L0` and 1-iteration entry path `L1`, bounded at `kMaxSynthPaths = 64` per function, guarded by `opts.smt_timeout_ms`).
   - Each feasible path produces a `FeasiblePathRecord`:
     - `path_id` (deterministic, e.g., `"fn:clamp:T"`, `"fn:clamp:F,T"`, `"fn:sum_to:L0"`, `"fn:sum_to:L1"`)
     - `function_id`
     - `witness_args`: concrete `std::vector<Expr>` extracted from `z3::model` satisfying `requires && path_cond`!
     - `covered_by_test_ids`: existing `TestDecl::id`s whose `args` satisfy `path_cond`!
   - Computes `PathCoverageReport` (`total_feasible_paths`, `covered_paths`, `coverage_pct`, `uncovered_paths[]`).
   - When `opts.require_path_complete_tests == true`, any uncovered feasible path emits `RepairDiagnostic(stage=FormalProof, code="UncoveredFeasiblePath", json_path, witness_json)` containing the exact Z3 witness inputs!
3. **Candidate Witness Extraction (`synthesize_candidate_test_inputs`)**:
   - Returns concrete `args` for every uncovered feasible path (plus contract boundary witnesses where `requires` holds) so `telos_llvm` can execute them via ORC `LLJIT` to record exact ground-truth `expected_ret` values!

### 5.2 LLVM 18 ORC `LLJIT` Test Execution & Synthesis (`telos_llvm`)
Added to `TelosLlvmBackend` in [include/telos/llvm_codegen.hpp](file:///home/darkfell/dev/project_telos/include/telos/llvm_codegen.hpp) (strictly taking `const VerifiedTelosModule&`):
- **`Stmt::While` LLVM Lowering**: Lowers `Stmt::While` to `while.cond`, `while.body`, `while.end` basic blocks (verified via `llvm::verifyModule`, optimized at `-O0`/`-O2`).
- **`run_tests_jit(const VerifiedTelosModule& verified, const CodegenOptions& opts = {})`**:
  - Generates one zero-arg wrapper thunk `__telos_test_thunk_<i>` per `TestDecl` inside a single JIT module (passing literal `args` directly in LLVM IR and comparing/returning the result — zero `libffi` dependency, handles all combinations of `Bool`, `I32`, `I64`, `U8`, `StrZ`!).
  - Compiles once with ORC `LLJIT`, executes all thunks, compares actual return vs `expected_ret`, returns `TestSuiteRunResult { bool all_passed; std::vector<TestCaseResult> results; PathCoverageReport coverage; }`.
- **`synthesize_tests_jit(const VerifiedTelosModule& verified, std::string_view fn_filter = "", const CodegenOptions& opts = {})`**:
  - Calls `synthesize_candidate_test_inputs(verified, fn_filter)` to obtain Z3 bitvector witnesses for every uncovered feasible path.
  - Generates temporary JIT wrapper thunks for each candidate witness, runs them in ORC `LLJIT` to observe exact `expected_ret`, double-checks `ensures(args, expected_ret)` in Z3, and returns ready-to-insert `std::vector<TestDecl>` (`synthesized = true`)!

---

## 6. Section 4: Modular CLI / MCP Architecture & New Commands

### 6.1 Modular `src/cli/` Refactoring (Task 1 of Milestone 2)
Split [src/cli/main.cpp](file:///home/darkfell/dev/project_telos/src/cli/main.cpp) cleanly into:
- `src/cli/cli_common.hpp` + `src/cli/cli_common.cpp` (bounded file/stdin I/O, extension-aware format detection, `resolve_sealer`, JSON diagnostic/report/certificate serializers, `TempObjFileGuard` honoring `TMPDIR`, `run_jit_capturing_stdout`)
- `src/cli/cli_commands.hpp` + `src/cli/cli_commands.cpp` (`schema`, `fmt`, `verify`, `patch`, `run`, `build`, **`test`**, **`synth-tests`**)
- `src/cli/mcp_server.hpp` + `src/cli/mcp_server.cpp` (`BoundedLineReader`, `check_mcp_json_nesting`, JSON-RPC 2.0 server, 2 resources, 9 tools)
- `src/cli/main.cpp` (~80 LOC dispatcher)

### 6.2 New CLI Subcommands & MCP Tools
- **`telos test --input <file|bundle.l3b> [--require-path-complete] [--key-file <path> | --allow-unkeyed] [-O0|-O2]`**:
  - Verifies module (including $T \models S$), runs all `TestDecl`s via `run_tests_jit`, prints structured JSON `{ok, total_tests, passed_tests, failed_tests, coverage: {total_feasible_paths, covered_paths, coverage_pct, uncovered_paths}, results: [...], diagnostics: [...]}`.
  - Exit `0` if verified, all tests pass, and (when `--require-path-complete` is set) 100% of feasible paths are covered; exit `2` on test/verification/coverage failure; exit `1` on IO/usage/sealer error.
- **`telos synth-tests --input <file> [--fn <symbol_id>] [--out <file>] [--to sexpr|json]`**:
  - Verifies module, synthesizes missing path-complete `TestDecl`s via Z3 + ORC `LLJIT`, merges them into a staged copy, re-verifies with `require_path_complete_tests = true`, optionally writes `--out`, and prints JSON `{ok, synthesized_count, coverage, tests, module}` (exit `0`/`2`/`1`).
- **New MCP Tools** (bringing `tools/list` from 7 → 9 tools):
  - `telos_run_tests` (`input`, `require_path_complete?`, `opt_level?`)
  - `telos_synth_tests` (`input`, `fn_id?`, `output_format?`)
- **Updated `telos verify` & `telos_verify`**:
  - Adds `--require-path-complete` and `--strict-overflow-all` flags; includes `vc_checks_passed`, `vc_checks_failed`, `tests_audited`, `feasible_paths`, `covered_paths` in `TelosVerificationReport` and JSON output!

---

## 7. Complete Verification Plan

1. **Task 1 (Modular CLI Split)**: All 4 Milestone 1 CTest suites pass with zero regressions (`test_telos_ir` 470, `test_telos_verify` 208, `test_telos_llvm` 140 incl. 3-Layer Clang-18 parity gate, `test_telos_e2e` 223).
2. **Task 2 (IR v0.2, Codecs, TypeChecker & `GraphLowerer`)**:
   - Bijective JSON ↔ Lite3 ↔ S-expr round-trips for `Stmt::While`, extern contracts, `TestDecl`, and `TelosPatch` test upserts/removes.
   - `TelosTypeChecker` tests for loop scoping, non-bool invariants, non-integer `decreases`, `TestDecl` literal/type/target validation, and `ir_version` 1 & 2 compatibility.
   - `GraphLowerer` `ControlKind::LoopHeader`/`LoopExit` + IFDS uninit across loops (e.g., variable initialized only inside `while` body is STILL caught as `UninitializedUse` after the loop!).
3. **Task 3 (Z3 Bitvector VC Prover — `test_telos_vc`)**:
   - `abs_i32(x)` fails without `x > INT32_MIN` (`SignedOverflow` with exact `witness_json` containing `-2147483648`), passes once `requires (gt (var x) (i32 -2147483648))` is added!
   - `safe_div(a, b)` proves clean with `b != 0 && !(a == INT32_MIN && b == -1)`, fails with `DivByZero` or `SignedOverflow` when either guard is omitted.
   - `clamp(x, lo, hi)` proves `requires lo <= hi` → `ensures lo <= result && result <= hi`.
   - `sum_to(n)` (`while` loop with `invariant` + `decreases`) proves inductive preservation, overflow-freedom, termination, and postcondition; mutating invariant or `decreases` triggers `LoopInvariantInit`, `LoopInvariantPreserved`, and `LoopTermination` with concrete `witness_json`!
   - Modular `Call` proves `PreconditionNotMet` when caller omits guard, passes when caller guards call with `if`.
   - `VacuousPrecondition`, `TautologicalPostcondition`, and `RecursionUnsupported` fail closed.
4. **Task 4 (`TestEngine` $T \models S$ + Z3 Path-Completeness + LLVM 18 `While` & JIT Thunk Runner — `test_telos_tests`)**:
   - `TestViolatesPrecondition` and `TestContradictsPostcondition` caught by Z3.
   - `synthesize_tests_jit` synthesizes path-complete `TestDecl`s for `clamp` (3 feasible branches) and `sum_to` (loop 0-iter + ≥1-iter paths), achieving 100% feasible path coverage and passing `run_tests_jit` natively in ORC `LLJIT`!
   - Native AOT `sum_to` `.o` + C ABI `.h` linked with C harness executes identically to `clang-18 -O2` reference!
5. **Task 5 (CLI `test` / `synth-tests`, MCP 9 Tools, E2E & README)**:
   - End-to-end agent self-repair loop over `telos --stdio`: agent submits buggy `abs_i32` → receives `SignedOverflow` with `witness_json: {"x": -2147483648}` → patches precondition → calls `telos_synth_tests` → patches synthesized tests → calls `telos_run_tests(require_path_complete: true)` → **100% proved, 100% path-covered, 100% JIT-passing!**
   - Milestone 1 3-Layer Clang-18 vs. Telos `Hello, World!` Bit-for-Bit Parity Gate remains 100% intact.
