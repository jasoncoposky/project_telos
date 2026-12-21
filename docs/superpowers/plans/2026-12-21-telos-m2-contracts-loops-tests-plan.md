# Project Telos — Milestone 2 (`v0.2`) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Deliver Project Telos Milestone 2 (`v0.2`): modularized CLI/MCP, additive `TelosIR` v0.2 (`Stmt::While`, extern contracts, first-class `TestDecl`), an in-process Z3 fixed-width bitvector Verification Condition (`VC`) prover (exact `bv32`/`bv64`/`bv8` overflow & div-by-zero safety, `requires`/`ensures`, inductive `while` loops with `invariant`/`decreases`, modular `Call` contracts, non-vacuity/strength audits), test-to-contract soundness ($T \models S$), Z3 CFG path-completeness test synthesis, and LLVM 18 `while` lowering + ORC `LLJIT` test thunk execution.

**Architecture:** We first split Milestone 1's 2,313-LOC `src/cli/main.cpp` cleanly into `cli_common`, `cli_commands`, `mcp_server`, and a thin `main.cpp`. Next we extend `telos_ir` (`ir`, `codec_lite3`, `codec_sexpr`, `typecheck`) and `GraphLowerer` additively while keeping 100% backward compatibility with `ir_version: 1` modules. Inside `telos_verify` (zero LLVM dependency), we add `vc_prover.{hpp,cpp}` (direct Z3 bitvector symbolic execution & modular Hoare VCs) and `test_engine.{hpp,cpp}` ($T \models S$ audit, bounded feasible path enumeration, Z3 witness input extraction). Inside `telos_llvm` (strictly `VerifiedTelosModule`-gated), we add `Stmt::While` lowering and zero-`libffi` LLVM wrapper-thunk ORC `LLJIT` execution for `run_tests_jit` and `synthesize_tests_jit`, finally exposing `telos test`, `telos synth-tests`, and MCP tools `telos_run_tests` and `telos_synth_tests`.

**Architecture Diagram:**

```mermaid
flowchart TB
    AGENT["AI Agent / Human"]
    subgraph CLI["src/cli/ (Modular)"]
        MAIN["main.cpp (~80 LOC)"]
        CMDS["cli_commands.{hpp,cpp}<br/>+ test · synth-tests"]
        MCP["mcp_server.{hpp,cpp}<br/>9 Tools · 2 Resources"]
        COMM["cli_common.{hpp,cpp}"]
        MAIN --> CMDS --> COMM
        MAIN --> MCP --> COMM
    end
    subgraph IR["telos_ir"]
        IRMOD["ir.{hpp,cpp} + codec_{lite3,sexpr}.cpp + typecheck.cpp<br/>Stmt::While · Extern contracts · TestDecl · TelosPatch tests"]
    end
    subgraph VER["telos_verify (Zero LLVM)"]
        GL["graph_lower.cpp (+ LoopHeader/LoopExit)"]
        VC["vc_prover.{hpp,cpp}<br/>Z3 bv32/bv64/bv8 VCs · Loops · Calls"]
        TE["test_engine.{hpp,cpp}<br/>T |= S · Path Coverage · Z3 Witnesses"]
        VERIF["verifier.cpp → VerifiedTelosModule"]
        GL --> VERIF
        VC --> VERIF
        TE --> VERIF
    end
    subgraph LLVM["telos_llvm (LLVM 18.1.3)"]
        CG["llvm_codegen.cpp<br/>+ While Lowering · run_tests_jit · synthesize_tests_jit"]
    end
    AGENT <--> CLI --> IR --> VER --> LLVM
```

**Tech Stack:** C++20, CMake ≥ 3.25, Z3 C++ API (`/usr/include/z3++.h`: `bvadd_no_overflow`, `bvadd_no_underflow`, `bvsub_no_overflow`, `bvsub_no_underflow`, `bvmul_no_overflow`, `bvmul_no_underflow`, `bvsdiv_no_overflow`, `bvneg_no_overflow`), LLVM 18.1.3 (`PassBuilder`, ORC `LLJIT`), `project_insight` (`INSIGHT_ANALYSIS_ONLY=ON`), `project_dendron` (`dendron_synth`, `dendron_smt_z3`, `lite3-cpp`), `nlohmann_json`.

## Global Constraints

- **Zero Clang inside `project_telos`**: `CMakeLists.txt` MUST NEVER call `find_package(Clang)` or link any `clang*` library; `project_insight` and `project_dendron` MUST NOT be modified.
- **Type-Enforced Verification Barrier**: `VerifiedTelosModule` constructor stays `private` (`friend class TelosVerifier`); every `TelosLlvmBackend` module entrypoint (`emit_ir`, `emit_object`, `run_jit`, `emit_c_header`, `run_tests_jit`, `synthesize_tests_jit`) takes ONLY `const VerifiedTelosModule&`.
- **100% Milestone 1 Backward Compatibility**: All 4 Milestone 1 CTest suites (including the **3-Layer Clang-18 vs. Telos `Hello, World!` Bit-for-Bit Parity Gate** with exact `.text` 17-byte and `.rodata.str1.1` 14-byte SHA-256) MUST continue passing with zero regressions.
- **Fail-Closed Z3 Prover**: `z3::unknown` (timeout) MUST emit `ProofTimeout` (`ok = false`), NEVER treated as proven! Every failed VC emits `SynthStage::FormalProof`, exact `json_path`, and concrete JSON `witness_json`.
- **Zero Shell Injection & Bounded Framing**: `fork()` + `execv()`/`execvp()` only, `kMaxIrDepth = 128`, `kMaxWireBytes = 1 MiB`, `kMaxMcpLineBytes = 1 MiB`, pre-parse JSON nesting guard, fail-closed keyed HMAC-SHA256 sealing by default.

---

### Task 1: Modularize `src/cli/main.cpp` Into Focused Units (Zero Behavior Change)

**Files:**
- Create: `/home/darkfell/dev/project_telos/src/cli/cli_common.hpp`
- Create: `/home/darkfell/dev/project_telos/src/cli/cli_common.cpp`
- Create: `/home/darkfell/dev/project_telos/src/cli/cli_commands.hpp`
- Create: `/home/darkfell/dev/project_telos/src/cli/cli_commands.cpp`
- Create: `/home/darkfell/dev/project_telos/src/cli/mcp_server.hpp`
- Create: `/home/darkfell/dev/project_telos/src/cli/mcp_server.cpp`
- Modify: `/home/darkfell/dev/project_telos/src/cli/main.cpp` (reduce to thin ~80-LOC entrypoint)
- Modify: `/home/darkfell/dev/project_telos/CMakeLists.txt` (add the new `.cpp` sources to `telos`)

**Interfaces:**
- Consumes: `telos_llvm` (`telos/ir.hpp`, `telos/codec.hpp`, `telos/verifier.hpp`, `telos/synth_profile.hpp`, `telos/llvm_codegen.hpp`), `dendron_synth`, `nlohmann_json`.
- Produces (`namespace telos::cli`):
  - `cli_common.hpp`: `kMaxMcpLineBytes`, `kMaxMcpJsonNestingDepth`, `check_mcp_json_nesting`, `SealerConfig`, `ResolvedSealer`, `resolve_sealer`, `read_file_bounded`, `read_stdin_bounded`, `write_file_bytes`, `has_text_telos_extension`, `has_lite3_module_extension`, `looks_like_text_telos`, `TempObjFileGuard` (honoring `std::filesystem::temp_directory_path()` instead of hardcoded `/tmp`), `load_and_verify_input`, `run_jit_capturing_stdout`, JSON serializers (`diagnostics_to_json`, `report_to_json`, `certificate_to_json`, `blast_radius_to_json`).
  - `cli_commands.hpp`: `print_usage()`, `cmd_schema`, `cmd_fmt`, `cmd_verify`, `cmd_patch`, `cmd_run`, `cmd_build`.
  - `mcp_server.hpp`: `run_mcp_stdio(const SealerConfig& sealer_cfg)`.

- [ ] **Step 1: Verify baseline test counts before refactoring**

Run:
```bash
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure
```
Expected: `100% tests passed, 0 tests failed out of 4`.

- [ ] **Step 2: Split `src/cli/main.cpp` into `cli_common`, `cli_commands`, `mcp_server`, and thin `main.cpp`**

Move all helpers cleanly into `namespace telos::cli` across the 4 translation units with zero duplicated code:
- `cli_common.{hpp,cpp}`: I/O, extension sniffing, `resolve_sealer`, `TempObjFileGuard` (using `std::filesystem::temp_directory_path()`), `load_and_verify_input`, `run_jit_capturing_stdout` (preserving `EINTR`-safe `dup2` + RAII ordering + worker thread), `check_mcp_json_nesting`, and JSON helpers.
- `cli_commands.{hpp,cpp}`: `print_usage`, `cmd_schema`, `cmd_fmt`, `cmd_verify`, `cmd_patch`, `cmd_run`, `cmd_build`.
- `mcp_server.{hpp,cpp}`: `BoundedLineReader`, MCP framing helpers (`error_handler_t::replace`, `SIGPIPE` ignore, per-request `try/catch` `-32603`), `resources/list`, `resources/read`, `tools/list`, `tools/call`, and `run_mcp_stdio`.
- `main.cpp`: parse top-level `--stdio` / subcommand and dispatch to `telos::cli::run_mcp_stdio` or `telos::cli::cmd_*`.
- Update `CMakeLists.txt`:
```cmake
add_executable(telos
    src/cli/main.cpp
    src/cli/cli_common.cpp
    src/cli/cli_commands.cpp
    src/cli/mcp_server.cpp
)
```

- [ ] **Step 3: Build with 0 warnings and run all 4 CTest suites**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure -V
```
Expected: 0 warnings, `4/4` tests passed (`test_telos_ir` 470, `test_telos_verify` 208, `test_telos_llvm` 140, `test_telos_e2e` 223).

- [ ] **Step 4: Commit Task 1**

```bash
cd /home/darkfell/dev/project_telos && \
git add CMakeLists.txt src/cli/cli_common.hpp src/cli/cli_common.cpp src/cli/cli_commands.hpp src/cli/cli_commands.cpp src/cli/mcp_server.hpp src/cli/mcp_server.cpp src/cli/main.cpp && \
git commit -m "refactor(telos): split src/cli/main.cpp into modular cli_common, cli_commands, and mcp_server"
```

---

### Task 2: Additive `TelosIR` v0.2 (`Stmt::While`, Extern Contracts, `TestDecl`), Bijective Codecs, `TelosTypeChecker` & `GraphLowerer`

**Files:**
- Modify: `/home/darkfell/dev/project_telos/include/telos/ir.hpp`
- Modify: `/home/darkfell/dev/project_telos/src/ir/ir.cpp`
- Modify: `/home/darkfell/dev/project_telos/src/ir/codec_lite3.cpp`
- Modify: `/home/darkfell/dev/project_telos/src/ir/codec_sexpr.cpp`
- Modify: `/home/darkfell/dev/project_telos/src/ir/typecheck.cpp`
- Modify: `/home/darkfell/dev/project_telos/src/verify/graph_lower.cpp`
- Modify: `/home/darkfell/dev/project_telos/src/verify/verifier.cpp` (patch support for `upsert_tests` / `remove_test_ids` + loop prefix-path cycle guard)
- Modify: `/home/darkfell/dev/project_telos/src/verify/synth_profile.cpp` (update Draft-2020-12 JSON Schema with `while`, extern contracts, `tests`, `ir_version: 1|2`)
- Modify: `/home/darkfell/dev/project_telos/tests/test_telos_ir.cpp`
- Modify: `/home/darkfell/dev/project_telos/tests/test_telos_verify.cpp`

**Interfaces:**
- Consumes: Existing `telos_ir` & `telos_verify`.
- Produces (`namespace telos`):
  - `Stmt::While { Expr cond; std::vector<Expr> invariants; std::optional<Expr> decreases; std::vector<Stmt> body; }` + `Stmt::make_while(...)` factory.
  - `ExternFuncDecl::{std::vector<Expr> requires_exprs; std::vector<Expr> ensures_exprs;}`.
  - `struct TestDecl { std::string id; std::string target_fn_id; std::vector<Expr> args; std::optional<Expr> expected_ret; bool synthesized = false; bool operator==(const TestDecl&) const = default; };`
  - `TelosModule::tests` (`std::vector<TestDecl>`).
  - `TelosPatch::upsert_tests` (`std::vector<TestDecl>`), `TelosPatch::remove_test_ids` (`std::vector<std::string>`).
  - `[[nodiscard]] bool uses_v2_features(const TelosModule& mod) noexcept;`

- [ ] **Step 1: Add failing TDD tests to `tests/test_telos_ir.cpp` and `tests/test_telos_verify.cpp`**

Add tests in `tests/test_telos_ir.cpp`:
1. `test_v2_while_extern_contracts_and_tests_bijection`: module containing `Stmt::While` (with `invariants` + `decreases`), `ExternFuncDecl` with `requires_exprs`/`ensures_exprs`, and `TestDecl` (both regular and `synthesized = true`, plus `Void` target without `expected_ret`) round-trips identically through JSON, direct Lite3 (`Buffer` + `span`), S-expr, and `decode_telos_auto`; also verify `Hello, World!` (`ir_version == 1`) JSON and S-expr output remain 100% unchanged!
2. `test_v2_patch_tests_json_roundtrip`: `TelosPatch` with `upsert_tests` & `remove_test_ids` round-trips cleanly.
3. `test_typecheck_while_and_tests`:
   - Valid `while` with `Bool` cond, pure `Bool` invariants, pure `I32` `decreases` passes.
   - Non-`Bool` cond/invariant, effectful invariant/decreases, non-integer `decreases`, loop-body variable escaping after loop, and missing return after `while` (conservative `definite_return == false`) all fail closed with exact `json_path`.
   - `ExternFuncDecl` `requires`/`ensures` validation (`result` allowed in `ensures`, rejected in `requires`).
   - `TestDecl` validation: duplicate `id` (`DuplicateTestId`), unknown `target_fn_id` (`UnknownTestTarget` with ranked `candidates`), wrong arg count (`ArgCountMismatch`), non-literal arg (`NonLiteralTestArg`), type mismatch (`TypeMismatch`), `Void` target with `expected_ret`.

Add tests in `tests/test_telos_verify.cpp`:
4. `test_graph_lower_while_and_ifds_uninit_across_loop`:
   - `(let x i32)` initialized ONLY inside `while` body and read after the loop MUST be caught as `UninitializedUse` (because loop may execute 0 times!).
   - `(let x i32 (i32 0))` updated inside `while` body passes cleanly, and `InsightGraph` contains `ControlKind::LoopHeader` + `ControlKind::LoopExit`.
   - `apply_and_verify_patch` with `upsert_tests` and `remove_test_ids` succeeds and leaves `base` immutable.

- [ ] **Step 2: Run build to confirm TDD red state**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target test_telos_ir test_telos_verify
```
Expected: FAIL (missing `Stmt::While`, `TestDecl`, etc.).

- [ ] **Step 3: Implement IR v0.2, Codecs, `TelosTypeChecker`, `GraphLowerer`, `TelosPatch` tests & JSON Schema**

- `include/telos/ir.hpp` & `src/ir/ir.cpp`:
  - Add `Stmt::While` to `Stmt::Value` variant, implement deep copy/move/`operator==` + `Stmt::make_while(...)`.
  - Add `requires_exprs`/`ensures_exprs` to `ExternFuncDecl`, `TestDecl` + `TelosModule::tests`, `TelosPatch::{upsert_tests, remove_test_ids}`, and `uses_v2_features(const TelosModule&)`.
- `src/ir/codec_lite3.cpp`:
  - Accept `ir_version == 1 || ir_version == 2` in JSON and direct Lite3 decoders.
  - Encode/decode `Stmt::While` (`"kind": "while"`, `"cond"`, `"invariants"`, optional `"decreases"`, `"body"`), optional `requires`/`ensures` on `ExternFuncDecl`, optional `"tests"` array on `TelosModule` (`id`, `target_fn_id`, `args`, optional `expected_ret`, optional `synthesized`), and optional `"upsert_tests"`/`"remove_test_ids"` on `TelosPatch`.
  - Preserve byte-for-byte v1 canonical JSON for `Hello, World!` (omit `"tests"` when empty and `ir_version == 1`; omit `"requires"`/`"ensures"` on externs when empty).
  - Keep `Lite3DecodeCtx` `remaining_nodes` / `kMaxIrDepth` / `kMaxWireBytes` enforced across all new nodes!
- `src/ir/codec_sexpr.cpp`:
  - Add optional `(ir_version 1|2)` clause in `(module ...)` per spec bijection rule.
  - Add `(while <cond> [(invariant <e>...)] [(decreases <e>)] (body <stmt>...))`, optional `(requires ...)`/`(ensures ...)` on `(extern ...)`, and `(test "<id>" (target "<fn_id>") [(synthesized true)] (args <e>...) [(expect <e>)])`.
  - Update `sexpr_grammar_spec()` with all new v0.2 grammar rules.
- `src/ir/typecheck.cpp`:
  - Accept `ir_version == 1 || ir_version == 2`.
  - Implement all `Stmt::While`, `ExternFuncDecl` contract, and `TestDecl` checks (including literal-arg check allowing `LitBool`, `LitI32`, `LitI64`, `LitStrZ`, and `Unary::Neg` of `LitI32`/`LitI64`, with `rank_candidates` on `UnknownTestTarget`).
- `src/verify/graph_lower.cpp`:
  - Lower `Stmt::While` using `ControlKind::LoopHeader` (with `"condition_expr"`), `ControlKind::LoopExit`, `BRANCH_TRUE` → body → back-edge `FLOWS_TO` → `LoopHeader`, `BRANCH_FALSE` → `LoopExit`.
  - Allocate fresh SSA versions for loop-modified outer variables at loop entry AND loop exit so `SMTPathVerifier` never produces false-positive dead branches across loop-mutated variables!
  - Note: in `verifier.cpp`'s `find_cfg_prefix_paths`, the existing `visited` set already prevents infinite DFS cycles on back-edges — double-check and verify!
- `src/verify/verifier.cpp`:
  - Support `upsert_tests` and `remove_test_ids` in `apply_and_verify_patch` (validating no duplicate IDs, unknown removal IDs).
- `src/verify/synth_profile.cpp`:
  - Update `build_telos_json_schema()` to include `"ir_version": {"enum": [1, 2]}`, `Stmt` `"while"` variant, `ExternFuncDecl` optional `requires`/`ensures`, and `TestDecl` `$def` + `"tests"` property.

- [ ] **Step 4: Build with 0 warnings and run all CTest suites**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure -V
```
Expected: 0 warnings, `4/4` suites passed (all Milestone 1 assertions + all new v0.2 IR/codec/typecheck/graph tests passing!).

- [ ] **Step 5: Commit Task 2**

```bash
cd /home/darkfell/dev/project_telos && \
git add include/telos/ir.hpp src/ir/ir.cpp src/ir/codec_lite3.cpp src/ir/codec_sexpr.cpp src/ir/typecheck.cpp src/verify/graph_lower.cpp src/verify/verifier.cpp src/verify/synth_profile.cpp tests/test_telos_ir.cpp tests/test_telos_verify.cpp && \
git commit -m "feat(telos): add additive TelosIR v0.2 (Stmt::While, extern contracts, TestDecl) across codecs, typechecker, and graph lowerer"
```

---

### Task 3: Modular Z3 Bitvector Verification Condition (`VC`) Prover (`vc_prover.{hpp,cpp}`)

**Files:**
- Create: `/home/darkfell/dev/project_telos/include/telos/vc_prover.hpp`
- Create: `/home/darkfell/dev/project_telos/src/verify/vc_prover.cpp`
- Modify: `/home/darkfell/dev/project_telos/include/telos/verifier.hpp` (add Milestone 2 `TelosVerifyOptions` & `TelosVerificationReport` VC metrics)
- Modify: `/home/darkfell/dev/project_telos/src/verify/verifier.cpp` (integrate `TelosVcProver` into `TelosVerifier::verify` Stage 4 & `VerificationCertificate`)
- Modify: `/home/darkfell/dev/project_telos/CMakeLists.txt` (add `src/verify/vc_prover.cpp` to `telos_verify` + add `test_telos_vc` CTest)
- Create: `/home/darkfell/dev/project_telos/tests/test_telos_vc.cpp`

**Interfaces:**
- Consumes: `telos_ir`, `z3++.h` (already transitively available via `insight_analysis` → `dendron_smt_z3`), `dendron::synth::RepairDiagnostic`.
- Produces (`namespace telos`):
  - `struct VcProofOptions { bool check_overflow = true; bool check_all_functions_overflow = false; bool strict_tautological_ensures = true; unsigned timeout_ms = 5000; };`
  - `struct VcProofSummary { size_t checks_passed = 0; size_t checks_failed = 0; size_t functions_proved = 0; size_t loops_proved = 0; std::vector<dendron::synth::ProofCheckResult> proof_checks; std::vector<dendron::synth::RepairDiagnostic> diagnostics; };`
  - `class TelosVcProver { public: [[nodiscard]] static VcProofSummary verify_module(const TelosModule& mod, const VcProofOptions& opts = {}); };`
  - `TelosVerifyOptions` extended with:
    - `bool verify_contracts = true;`
    - `bool strict_overflow_checks = true;`
    - `bool verify_all_functions_overflow = false;`
    - `bool strict_tautological_ensures = true;`
    - `bool require_path_complete_tests = false;`
  - `TelosVerificationReport` extended with:
    - `size_t vc_checks_passed = 0;`
    - `size_t vc_checks_failed = 0;`
    - `size_t loops_proved = 0;`
    - `size_t tests_audited = 0;`
    - `size_t feasible_paths = 0;`
    - `size_t covered_paths = 0;`

- [ ] **Step 1: Add `src/verify/vc_prover.cpp` and `test_telos_vc` to `CMakeLists.txt`, create `include/telos/vc_prover.hpp`, and write failing `tests/test_telos_vc.cpp`**

Tests in `tests/test_telos_vc.cpp`:
1. `test_vc_abs_i32_overflow_witness_and_repair`:
   - `abs_i32(x)` (`if (x < 0) return -x; else return x;`, `ensures result >= 0`) WITHOUT `requires` fails with `code == "SignedOverflow"`, `stage == SynthStage::FormalProof`, and `witness_json` parsing to `{"x": -2147483648}`!
   - Adding `requires (gt (var x) (i32 -2147483648))` proves 100% clean (`ok == true`, `vc_checks_passed > 0`, `vc_checks_failed == 0`, `certificate().z3_status == ProofCheckStatus::Proven`)!
2. `test_vc_safe_div_and_short_circuit`:
   - `safe_div(a, b)` with `requires (and (neq (var b) (i32 0)) (not (and (eq (var a) (i32 -2147483648)) (eq (var b) (i32 -1)))))` proves clean!
   - Omitting `b != 0` fails with `code == "DivByZero"` and `witness_json` having `b == 0`.
   - Omitting the `INT32_MIN / -1` guard fails with `code == "SignedOverflow"` with `a == -2147483648, b == -1`.
   - Short-circuit `if (b != 0 && 100 / b > 5)` proves `DivByZero`-free!
3. `test_vc_clamp_and_buggy_postcondition`:
   - `clamp(x, lo, hi)` (`requires lo <= hi`, `ensures result >= lo && result <= hi`) proves clean!
   - Introducing a bug (`return hi` instead of `return lo` when `x < lo`, or swapping branches) fails with `code == "PostconditionNotMet"` and a concrete JSON witness violating `ensures`!
4. `test_vc_verified_while_sum_to_and_loop_failures`:
   - `sum_to(n)` (`requires 0 <= n && n <= 1000`, `ensures result >= 0 && result <= 500500`, `while (i < n)` with `invariant 0 <= i && i <= n && 0 <= acc && acc <= i * 1000`, `decreases n - i`, `body: i = i + 1; acc = acc + i;`) proves 100% clean with `loops_proved == 1`!
   - Also proves exact closed-form `2 * acc == i * (i + 1)` on `i64` (or `i32` for `0 <= n <= 1000`)!
   - Missing invariant → `MissingLoopInvariant`; missing `decreases` → `MissingLoopDecreases`.
   - False initial invariant → `LoopInvariantInit` + `witness_json`.
   - Unpreserved invariant → `LoopInvariantPreserved` + `witness_json`.
   - Non-decreasing loop (`decreases n - i` while `i` is not incremented, or negative `decreases`) → `LoopTermination` + `witness_json`.
5. `test_vc_modular_interprocedural_calls`:
   - `caller(a, b)` calling `safe_div(a, b)` without checking `b != 0` fails with `code == "PreconditionNotMet"` + `witness_json`.
   - Adding `if (b != 0 && !(a == INT32_MIN && b == -1)) return safe_div(a, b); else return 0;` proves clean!
   - Extern contract: `extern:abs32` with `requires x > INT32_MIN`, `ensures result >= 0` lets caller prove `ensures result >= 0` modularly!
6. `test_vc_vacuity_tautology_recursion_and_i64`:
   - `requires false` → `VacuousPrecondition`.
   - `ensures true` → `TautologicalPostcondition` (and allowed when `strict_tautological_ensures = false`).
   - Direct self-recursion & 2-function mutual recursion → `RecursionUnsupported`.
   - `i64` overflow & postcondition proof (`INT64_MIN` negation witness).

- [ ] **Step 2: Run build to confirm TDD red state**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target test_telos_vc
```
Expected: FAIL (missing `src/verify/vc_prover.cpp`).

- [ ] **Step 3: Implement `src/verify/vc_prover.cpp` and integrate into `verifier.{hpp,cpp}`**

Key implementation details in `src/verify/vc_prover.cpp`:
- Configure Z3 `z3::solver` with `z3::params p(ctx); p.set("timeout", opts.timeout_ms); solver.set(p);`.
- Helper `prove_obligation(solver, path_cond, obligation, tracked_vars, diag_meta)`:
  - `solver.push(); solver.add(path_cond); solver.add(!obligation); auto cr = solver.check();`
  - `z3::unsat` → `checks_passed++`, `solver.pop()`, return `true`.
  - `z3::sat` → extract concrete signed decimal values for all `tracked_vars` (`int32_t` via `static_cast<int32_t>(u64)` for `bv32`, `int64_t` for `bv64`, `uint8_t` for `bv8`, `bool` for `Bool`) into deterministic `nlohmann::ordered_json` `witness_json`, emit `RepairDiagnostic`, `checks_failed++`, `solver.pop()`, return `false`.
  - `z3::unknown` → fail closed with `code = "ProofTimeout"`, `checks_failed++`, `solver.pop()`, return `false`.
- Exact Z3 C++ overflow predicates (verified in `/usr/include/z3++.h`):
  - `Add`: `z3::bvadd_no_overflow(a, b, true) && z3::bvadd_no_underflow(a, b)`
  - `Sub`: `z3::bvsub_no_overflow(a, b) && z3::bvsub_no_underflow(a, b, true)`
  - `Mul`: `z3::bvmul_no_overflow(a, b, true) && z3::bvmul_no_underflow(a, b)`
  - `Neg`: `z3::bvneg_no_overflow(a)`
  - `Div`: `(b != zero_bv)` (`DivByZero`) AND `z3::bvsdiv_no_overflow(a, b)` (`SignedOverflow`).
- Per-function overflow scope rule:
  - `const bool check_fn_overflow = opts.check_overflow && (opts.check_all_functions_overflow || !fn.requires_exprs.empty() || !fn.ensures_exprs.empty() || fn_contains_while(fn));`
  - `DivByZero` is ALWAYS checked on every function!
- `If` continuation merging: when both `then_body` and `else_body` fall through (neither terminated with `Return`), merge modified outer variables via `z3::ite(cond_z3, then_val, else_val)` and continue with `path_cond` (or `then_pc` / `else_pc` when only one arm falls through), preventing exponential blowup on sequential `if` chains!
- `While` inductive verification: base case → collect modified outer vars → havoc to fresh `bv` constants → check `invariants`/`cond`/`decreases` safety + `decreases >= 0` → symbolically execute `body` → prove `invariants'` + `decreases' < decreases` → havoc modified outer vars again + assume `invariants && !cond` for post-loop continuation!
- Integrate into `TelosVerifier::verify`: run `TelosVcProver::verify_module` when `opts.verify_contracts` is true, merge diagnostics + `vc_checks_passed`/`vc_checks_failed`/`loops_proved` into `report` and `VerificationCertificate::checks`!

- [ ] **Step 4: Build with 0 warnings and run all 5 CTest suites**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure -V
```
Expected: 0 warnings, `5/5` CTest suites passed (`test_telos_ir`, `test_telos_verify`, `test_telos_vc`, `test_telos_llvm`, `test_telos_e2e`)!

- [ ] **Step 5: Commit Task 3**

```bash
cd /home/darkfell/dev/project_telos && \
git add CMakeLists.txt include/telos/vc_prover.hpp src/verify/vc_prover.cpp include/telos/verifier.hpp src/verify/verifier.cpp tests/test_telos_vc.cpp && \
git commit -m "feat(telos): add modular Z3 bitvector VC prover for contracts, overflow safety, and inductive while loops"
```

---

### Task 4: Test-to-Contract Soundness ($T \models S$), Z3 Path-Completeness Synthesis & LLVM 18 `While` + ORC JIT Test Thunks

**Files:**
- Create: `/home/darkfell/dev/project_telos/include/telos/test_engine.hpp`
- Create: `/home/darkfell/dev/project_telos/src/verify/test_engine.cpp`
- Modify: `/home/darkfell/dev/project_telos/src/verify/verifier.cpp` (wire $T \models S$ audit + path coverage report + `require_path_complete_tests` gate into `TelosVerifier::verify`)
- Modify: `/home/darkfell/dev/project_telos/include/telos/llvm_codegen.hpp` (add `TestCaseResult`, `TestSuiteRunResult`, `TestSynthesisResult`, `run_tests_jit`, `synthesize_tests_jit`)
- Modify: `/home/darkfell/dev/project_telos/src/codegen/llvm_codegen.cpp` (add `Stmt::While` LLVM lowering + JIT test thunk runner & synthesizer)
- Modify: `/home/darkfell/dev/project_telos/CMakeLists.txt` (add `src/verify/test_engine.cpp` to `telos_verify` + add `test_telos_tests` CTest)
- Create: `/home/darkfell/dev/project_telos/tests/test_telos_tests.cpp`

**Interfaces:**
- Consumes: `telos_ir`, `telos_verify` (`VerifiedTelosModule`, `vc_prover`), LLVM 18 ORC `LLJIT`.
- Produces (`namespace telos`):
  - `include/telos/test_engine.hpp`:
    ```cpp
    inline constexpr size_t kMaxSynthPathsPerFn = 64;

    struct FeasiblePathRecord {
        std::string path_id;
        std::string function_id;
        std::vector<Expr> witness_args;
        std::string witness_json;
        std::vector<std::string> covered_by_test_ids;
    };

    struct PathCoverageReport {
        size_t total_feasible_paths = 0;
        size_t covered_paths = 0;
        double coverage_pct = 100.0;
        std::vector<FeasiblePathRecord> paths;
        std::vector<FeasiblePathRecord> uncovered_paths;
    };

    struct TestAuditResult {
        size_t tests_audited = 0;
        PathCoverageReport coverage;
        std::vector<dendron::synth::RepairDiagnostic> diagnostics;
    };

    struct CandidateTestInput {
        std::string suggested_id;
        std::string target_fn_id;
        std::string path_id;
        std::vector<Expr> args;
    };

    class TelosTestEngine {
    public:
        [[nodiscard]] static TestAuditResult audit_and_measure_coverage(
            const TelosModule& mod,
            bool require_path_complete = false,
            unsigned timeout_ms = 5000);

        [[nodiscard]] static std::vector<CandidateTestInput> synthesize_missing_inputs(
            const TelosModule& mod,
            std::string_view fn_filter = {},
            unsigned timeout_ms = 5000);

        [[nodiscard]] static bool check_ensures_for_concrete_io(
            const TelosModule& mod,
            std::string_view target_fn_id,
            const std::vector<Expr>& args,
            const std::optional<Expr>& ret_val,
            unsigned timeout_ms = 5000);
    };
    ```
  - `include/telos/llvm_codegen.hpp` additions on `TelosLlvmBackend`:
    ```cpp
    struct TestCaseResult {
        std::string test_id;
        std::string target_fn_id;
        bool passed = false;
        std::string expected_str;
        std::string actual_str;
        std::string error;
    };

    struct TestSuiteRunResult {
        bool ok = false;
        size_t passed_tests = 0;
        size_t failed_tests = 0;
        std::vector<TestCaseResult> results;
        PathCoverageReport coverage;
        std::string error;
    };

    struct TestSynthesisResult {
        bool ok = false;
        std::vector<TestDecl> synthesized_tests;
        PathCoverageReport before_coverage;
        PathCoverageReport after_coverage;
        std::string error;
    };

    [[nodiscard]] static TestSuiteRunResult run_tests_jit(
        const VerifiedTelosModule& verified,
        const CodegenOptions& opts = {});

    [[nodiscard]] static TestSynthesisResult synthesize_tests_jit(
        const VerifiedTelosModule& verified,
        std::string_view fn_filter = {},
        const CodegenOptions& opts = {});
    ```

- [ ] **Step 1: Add `test_engine.cpp` and `test_telos_tests` to `CMakeLists.txt`, create `include/telos/test_engine.hpp`, update `include/telos/llvm_codegen.hpp`, and write failing `tests/test_telos_tests.cpp`**

Tests in `tests/test_telos_tests.cpp`:
1. `test_t_models_s_contract_audit`:
   - `TestDecl` violating `requires` (e.g. `clamp(5, 10, 2)` where `lo > hi`) fails `TelosVerifier::verify` with `code == "TestViolatesPrecondition"`, `json_path == "$.tests[0]"`.
   - `TestDecl` contradicting `ensures` (e.g. `clamp(5, 0, 10)` expecting `99`) fails `TelosVerifier::verify` with `code == "TestContradictsPostcondition"`.
   - Valid `TestDecl`s pass $T \models S$ and pass `TelosLlvmBackend::run_tests_jit(...)` natively!
   - Wrong-but-contract-consistent test (e.g. `clamp(5, 0, 10)` expecting `7`, which satisfies `0 <= 7 <= 10` but differs from actual `5`) passes Z3 $T \models S$ and is caught at runtime by `run_tests_jit(...)` (`actual == "5"`, `expected == "7"`, `passed == false`)!
2. `test_path_completeness_and_synthesis_clamp`:
   - `clamp(x, lo, hi)` has 3 feasible paths (`x < lo`, `x > hi`, `lo <= x <= hi`).
   - With 0 tests and `require_path_complete_tests = true`, `TelosVerifier::verify` fails with 3 `UncoveredFeasiblePath` diagnostics (each carrying a concrete `witness_json`).
   - `TelosLlvmBackend::synthesize_tests_jit(*ver.verified)` produces 3 synthesized `TestDecl`s (`synthesized == true`), `after_coverage.coverage_pct == 100.0` (`3/3`), and patching them in via `apply_and_verify_patch` with `require_path_complete_tests = true` PASSES both verification AND `run_tests_jit`!
3. `test_while_llvm_jit_and_synthesis_sum_to`:
   - `sum_to(n)` (`while` loop) lowers to LLVM 18, passes `llvm::verifyModule` at `-O0` and `-O2`, executes accurately in `run_tests_jit` (`sum_to(0)==0`, `sum_to(10)==55`, `sum_to(100)==5050`).
   - `synthesize_tests_jit` covers both loop-skip (`L0`: `n == 0`) and loop-entry (`L1`: `n > 0`) paths -> 100% path coverage!
4. `test_while_aot_c_abi_parity_with_clang`:
   - Exports verified `sum_to(int32_t n)` (`export_c: true`) to `sum_to.o` + `sum_to.h`, compiles a C harness linking against `sum_to.o` AND a reference `clang-18 -O2` implementation, runs both, and verifies exact output parity for `n = 0, 1, 5, 10, 100, 1000`!

- [ ] **Step 2: Run build to confirm TDD red state**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target test_telos_tests
```
Expected: FAIL (missing `test_engine.cpp` and new `TelosLlvmBackend` methods).

- [ ] **Step 3: Implement `src/verify/test_engine.cpp`, wire into `verifier.cpp`, and implement `Stmt::While` + JIT test thunks in `src/codegen/llvm_codegen.cpp`**

- `src/verify/test_engine.cpp`:
  - Evaluates literal `TestDecl` `args` & `expected_ret` into Z3 bitvector constants (`bv32`/`bv64`/`bv8`/`bool`).
  - Audits `requires(args)` and `ensures(args, expected_ret)` under Z3 timeout (fail-closed on `z3::unknown`).
  - Symbolically enumerates feasible paths per non-main/all `FuncDecl`s (skipping functions taking `StrZ` if unmodeled or generating `"test_str"` literal for `StrZ` params!):
    - On `If(cond, then, else)`: branch into `path_cond && cond` (`T`) and `path_cond && !cond` (`F`), pruning UNSAT arms immediately via `solver.check()`.
    - On `While(cond, ...)`: branch into `L0` (`path_cond && !cond`, loop skipped 0 times) and `L1` (`path_cond && cond`, loop entered ≥1 time, executing body once under path tracking or stopping path split at `L1` entry witness — clean, fast, zero unbounded unrolling!).
    - Cap at `kMaxSynthPathsPerFn = 64` per function.
  - For each feasible path, extract concrete bitvector witness `args` from `solver.get_model()`, and test which existing `TestDecl`s satisfy `path_cond && (params == test.args)`.
- `src/codegen/llvm_codegen.cpp`:
  - `Stmt::While`: emit `while.cond`, `while.body`, `while.end` blocks cleanly with fresh lexical scope for `body`, attaching `!telos.node_id` metadata when enabled.
  - `run_tests_jit`: builds the verified module once in LLVM 18, appends zero-arg wrapper function `__telos_test_thunk_<i>()` for each `TestDecl` calling the target function with lowered literal constants and returning `i64` (sign/zero-extended from `i32`/`i64`/`i8`/`i1`, or `0` for `void`; for `StrZ` returns `ptr` compared via `std::string_view`), optimizes, loads once into ORC `LLJIT`, and runs every thunk!
  - `synthesize_tests_jit`: calls `TelosTestEngine::synthesize_missing_inputs(...)`, runs generated thunks in a single ORC `LLJIT` session to observe exact return values, verifies `TelosTestEngine::check_ensures_for_concrete_io(...)`, and returns the synthesized `std::vector<TestDecl>` plus `before_coverage` and `after_coverage`!

- [ ] **Step 4: Build with 0 warnings and run all 6 CTest suites**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure -V
```
Expected: 0 warnings, `6/6` CTest suites passed (including `test_telos_llvm` 3-Layer Clang-18 parity gate + `test_telos_vc` + `test_telos_tests`)!

- [ ] **Step 5: Commit Task 4**

```bash
cd /home/darkfell/dev/project_telos && \
git add CMakeLists.txt include/telos/test_engine.hpp src/verify/test_engine.cpp src/verify/verifier.cpp include/telos/llvm_codegen.hpp src/codegen/llvm_codegen.cpp tests/test_telos_tests.cpp && \
git commit -m "feat(telos): add T|=S test engine, Z3 path-completeness synthesis, LLVM while lowering, and ORC JIT test thunks"
```

---

### Task 5: CLI `test` & `synth-tests`, MCP `telos_run_tests` & `telos_synth_tests` (9 Tools), Full E2E Proof-Repair-Synthesize Loop & `README.md`

**Files:**
- Modify: `/home/darkfell/dev/project_telos/src/cli/cli_common.hpp`
- Modify: `/home/darkfell/dev/project_telos/src/cli/cli_common.cpp` (add `coverage_to_json`, `test_suite_result_to_json`, VC report fields)
- Modify: `/home/darkfell/dev/project_telos/src/cli/cli_commands.hpp`
- Modify: `/home/darkfell/dev/project_telos/src/cli/cli_commands.cpp` (add `cmd_test`, `cmd_synth_tests`, `--require-path-complete`, `--strict-overflow-all`)
- Modify: `/home/darkfell/dev/project_telos/src/cli/mcp_server.cpp` (add `telos_run_tests` & `telos_synth_tests` → 9 tools total; extend `telos_verify` with `require_path_complete` & `strict_overflow_all`)
- Modify: `/home/darkfell/dev/project_telos/src/cli/main.cpp` (dispatch `test` and `synth-tests`)
- Modify: `/home/darkfell/dev/project_telos/tests/test_telos_e2e.cpp` (add Milestone 2 CLI + persistent MCP self-repair-to-path-complete E2E tests)
- Modify: `/home/darkfell/dev/project_telos/README.md` (document Milestone 2 v0.2 contracts, verified loops, $T \models S$, path-completeness test synthesis, CLI `test`/`synth-tests`, and 9 MCP tools)

**Interfaces:**
- Consumes: `telos_llvm` (`TelosVerifier`, `TelosTestEngine`, `TelosLlvmBackend::{run_tests_jit, synthesize_tests_jit}`).
- Produces:
  - CLI subcommands:
    - `telos test --input <file|bundle.l3b> [--require-path-complete] [--key-file <path> | --allow-unkeyed] [-O0|-O2]`
    - `telos synth-tests --input <file> [--fn <symbol_id>] [--out <file>] [--to sexpr|json]`
    - `telos verify` gains `--require-path-complete` and `--strict-overflow-all`.
  - MCP tools (9 total): existing 7 + `telos_run_tests` + `telos_synth_tests`.

- [ ] **Step 1: Add failing Milestone 2 E2E tests to `tests/test_telos_e2e.cpp`**

Add two comprehensive E2E test suites:
1. `test_cli_m2_contracts_loops_test_and_synth`:
   - Runs `telos verify` on buggy `abs_i32` (no `requires`) → exit `2`, JSON diagnostics contain `SignedOverflow` + `witness_json` with `-2147483648`.
   - Runs `telos synth-tests --input sum_to.telos --out sum_to_tested.telos --to sexpr` → exit `0`, `synthesized_count >= 2`, `coverage.coverage_pct == 100.0`.
   - Runs `telos test --input sum_to_tested.telos --require-path-complete` → exit `0`, `ok == true`, `failed_tests == 0`, `coverage.coverage_pct == 100.0`!
2. `test_mcp_m2_agent_proof_repair_and_test_synthesis_loop`:
   - Launches persistent `telos --stdio --allow-unkeyed`.
   - Asserts `tools/list` returns all **9 tools** (including `telos_run_tests` and `telos_synth_tests`).
   - Agent calls `telos_verify` on buggy `abs_i32` → gets `SignedOverflow` with `witness_json` containing `-2147483648`.
   - Agent calls `telos_patch_and_verify` adding `requires (gt (var x) (i32 -2147483648))` → `ok == true`, `vc_checks_passed > 0`.
   - Agent calls `telos_synth_tests` on repaired `abs_i32` → receives synthesized path-complete `TestDecl`s (`coverage_pct == 100.0`).
   - Agent calls `telos_run_tests` with `require_path_complete: true` on the updated module → `ok == true`, `passed_tests >= 2`, `failed_tests == 0`, `coverage.coverage_pct == 100.0`!

- [ ] **Step 2: Run build to confirm TDD red state**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target telos test_telos_e2e && \
/home/darkfell/dev/project_telos/build/test_telos_e2e
```
Expected: FAIL (`test` / `synth-tests` / `telos_run_tests` / `telos_synth_tests` not yet implemented).

- [ ] **Step 3: Implement `cmd_test`, `cmd_synth_tests`, MCP `telos_run_tests` & `telos_synth_tests`, and update `README.md`**

- `cli_common.{hpp,cpp}`: add `vc_checks_passed`, `vc_checks_failed`, `loops_proved`, `tests_audited`, `feasible_paths`, `covered_paths` to `report_to_json`; add `coverage_to_json` and `test_suite_result_to_json`.
- `cli_commands.{hpp,cpp}` + `main.cpp`:
  - Add `--require-path-complete` and `--strict-overflow-all` to `cmd_verify`.
  - Implement `cmd_test` (supports source files AND sealed `.l3b` bundles with fail-closed key policy, runs `TelosVerifier::verify` + `TelosLlvmBackend::run_tests_jit`, exits `0` / `2` / `1`).
  - Implement `cmd_synth_tests` (verifies source, runs `TelosLlvmBackend::synthesize_tests_jit`, merges synthesized tests into staged copy, re-verifies with `require_path_complete_tests = true`, optionally writes `--out`, prints structured JSON).
- `mcp_server.cpp`:
  - Add `telos_run_tests` (captures JIT stdout via `run_jit_capturing_stdout` pattern or ensures test thunks don't corrupt MCP stdio!) and `telos_synth_tests` (likewise isolates stdout during JIT synthesis!).
  - Update `tools/list` (9 tools) and `telos_verify` (`require_path_complete`, `strict_overflow_all`).
- `README.md`: update version/status to Milestone 2 (`v0.2`), document bitvector contract proofs, verified `while` loops, $T \models S$ + path-completeness test synthesis, `telos test` / `telos synth-tests`, all 9 MCP tools, and verified test results.

- [ ] **Step 4: Full Clean Verification Across Both Repositories**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure -V && \
ldd /home/darkfell/dev/project_telos/build/telos && \
/home/darkfell/dev/project_insight/build/insight_tests --reporter compact
```
Expected:
- `project_telos`: 0 warnings, **6/6 CTest suites passing** (`test_telos_ir`, `test_telos_verify`, `test_telos_vc`, `test_telos_tests`, `test_telos_llvm` incl. 3-Layer Clang-18 parity gate, `test_telos_e2e`), zero Clang in `ldd telos`.
- `project_insight`: **478/478 test cases passing** (zero modifications to `project_insight`).

- [ ] **Step 5: Commit Task 5**

```bash
cd /home/darkfell/dev/project_telos && \
git add src/cli/cli_common.hpp src/cli/cli_common.cpp src/cli/cli_commands.hpp src/cli/cli_commands.cpp src/cli/mcp_server.cpp src/cli/main.cpp tests/test_telos_e2e.cpp README.md && \
git commit -m "feat(telos): add telos test/synth-tests CLI, MCP 9-tool server, M2 E2E tests, and README"
```

---

## Self-Review Checklist

1. **Spec Coverage**:
   - Modular CLI split: Task 1.
   - Additive `TelosIR` v0.2 (`Stmt::While`, extern contracts, `TestDecl`, `TelosPatch` tests, `ir_version` 1 & 2 bijection, `TelosTypeChecker`, `GraphLowerer` `LoopHeader`/`LoopExit`, JSON Schema): Task 2.
   - Z3 Bitvector VC Prover (`bv32`/`bv64`/`bv8` overflow/underflow + `DivByZero` + short-circuit, `requires`/`ensures`, vacuity/tautology, recursion guard, modular `While` invariant/decreases, modular `Call` contracts, `witness_json`): Task 3.
   - $T \models S$ audit, bounded feasible CFG path enumeration + `UncoveredFeasiblePath`, Z3 witness synthesis, LLVM 18 `While` lowering + ORC `LLJIT` wrapper-thunk `run_tests_jit` / `synthesize_tests_jit`, AOT loop C ABI parity: Task 4.
   - CLI `test` & `synth-tests`, MCP `telos_run_tests` & `telos_synth_tests` (9 tools, stdout-isolated during JIT!), full M2 E2E self-repair-to-path-complete loop, README: Task 5.
2. **Placeholder Scan**: Zero `TODO`, `TBD`, or vague instructions.
3. **Type Consistency**: All Z3 C++ calls (`bvadd_no_overflow`, `bvadd_no_underflow`, `bvsub_no_overflow`, `bvsub_no_underflow`, `bvmul_no_overflow`, `bvmul_no_underflow`, `bvsdiv_no_overflow`, `bvneg_no_overflow`) verified directly against host `/usr/include/z3++.h`. All Telos structs/methods match cleanly across Tasks 1–5.
