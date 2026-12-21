# Project Telos — Milestone 3 (`v0.3`) Design Specification
## Algebraic Systems Types (`struct`/`enum`/`result<T,E>`), Bounds-Tracked `slice<T>`, Lexical Ownership (`own`/`ref`/`mut_ref`/`handle`), `insight_analysis` IFDS Taint + IDE Typestate, Proof-Powered LLVM Optimization & Semantic AST Mutation (`SpecAmbiguity`)

**Date**: 2026-12-21  
**Status**: Proposed (Ready for Review)  
**Repository**: `project_telos` (zero Clang dependency; consumes `project_insight` `INSIGHT_ANALYSIS_ONLY=ON`, `project_dendron`, Z3, and LLVM 18.1.3)

---

## 1. Goal & Scope

Milestone 2 (`v0.2.0`) delivered modular Z3 bitvector contract proofs, verified `while` loops, test-to-contract soundness ($T \models S$), and Z3 CFG path-completeness test synthesis.

**Milestone 3 (`v0.3.0`)** elevates `project_telos` into a **memory-safe, protocol-safe, proof-optimized systems synthesis compiler** with automated specification-completeness auditing:

0. **Opening Milestone 2 Review Housekeeping (Task 0)**:
   - Deduplicate `decode_expr_list_l3` / `decode_expr_list_json` in `codec_lite3.cpp`, extract shared internal Z3/literal helpers (`src/verify/z3_common.hpp`), add `PathCoverageReport::truncated`, fix the `DivisionByZero` → `DivByZero` typo in `README.md`, and clean up stale `v0.1`/`v1` wording.
1. **Algebraic Systems Types & Additive `TelosIR` v0.3 (`ir_version: 1 | 2 | 3`)**:
   - Module-level `StructDecl` and `EnumDecl`, recursive `TelosType` activating all reserved `TypeKind` slots (`Struct`, `Enum`, `Result`, `Slice`, `Own`, `Ref`, `MutRef`, `Handle`).
   - Expressions & statements: `StructInit`, `FieldGet`, `Stmt::FieldSet`, `EnumInit`, `OkExpr`, `ErrExpr`, `Stmt::Match` (exhaustive!), `SliceLen`, `SliceIndex`, `Borrow`, `BorrowMut`, `Deref`, `Stmt::DerefAssign`.
   - Security & protocol annotations on `FuncDecl` and `ExternFuncDecl`: optional `TaintRole` (`None | Source | Sink | Sanitizer`) and `TypestateOp` (`None | Open | Use | Close`).
   - 100% backward-compatible with Milestone 1 (`ir_version: 1`) and Milestone 2 (`ir_version: 2`) across JSON, direct Lite3 binary, and canonical S-expression codecs.
2. **Lexical Affine Ownership & Scoped Borrow Checker (`src/ir/borrow_check.cpp`)**:
   - Move-only affine ownership for `own<T>`, `handle<Tag>`, `mut_ref<T>`, and aggregates containing move-only fields (`UseAfterMove`, `UseAfterMoveInLoop`).
   - Rust-equivalent aliasing exclusivity without lifetime annotation toil: shared `ref<T>` vs exclusive `mut_ref<T>` (`BorrowConflict`), zero escaping local borrows (`EscapingBorrow`).
3. **Z3 Aggregate & Slice-Bounds Proofs + `insight_analysis` IFDS Taint & IDE Typestate**:
   - Flattened symbolic Z3 models for `struct` fields, `{tag, payload}` `enum`/`result<T,E>`, and `{len: bv64 >= 0, data: Array<bv64, elem>}` `slice<T>`, proving `0 <= idx && idx < slice_len(s)` statically on every `SliceIndex` (`SliceOutOfBounds` + concrete `witness_json`).
   - Direct integration of `project_insight`'s `insight::TaintAnalysisProblem` (`IFDSSolver<TaintFact>`) and `insight::TypestateProblem` (`IDESolver<TypestateFact, ResourceState>`) in `TelosVerifier::verify` (`TaintViolation`, `TypestateViolation`: `UseAfterClose`, `DoubleClose`, `UseBeforeOpen`, `ResourceLeak`) with **zero modifications to `project_insight`**.
4. **Proof-Powered LLVM 18 Lowering & C ABI Headers (`src/codegen/llvm_codegen.cpp`)**:
   - C-compatible LLVM `StructType`, tagged-union `Enum`/`Result` with `llvm::SwitchInst` lowering, `{ ptr, i64 }` `slice<T>` with **zero runtime bounds checks** (`getelementptr inbounds` + raw `load`), and **proof-unlocked LLVM attributes** (`noalias nonnull` on `mut_ref<T>`, `readonly` on `ref<T>`, `add/sub/mul nsw` on Z3-proved overflow-free ops, `memory(none)` + `willreturn` + `nounwind` on verified `Pure` functions, plus `-O3` & `--cpu` support alongside `-O2`).
   - Full C ABI `.h` header emission (`typedef struct`, tagged-union `typedef`, `telos_slice_<T>`, `void*` handles, `const T*`/`T*` borrows).
5. **Semantic AST Mutation Engine & `SpecAmbiguity` Escalation (`src/verify/mutator.cpp` + `telos mutate` / MCP `telos_mutate_audit`)**:
   - Deterministic AST mutant generation (bounded at `kMaxMutantsPerFn = 32`), equivalent-mutant filtering via Z3, two-stage classification (**Contract Kill** via Z3 VC → **Test Kill** via ORC `LLJIT` → **`ContractWeakness`** vs **`SpecAmbiguity`**), and concrete Z3 **distinguishing input** synthesis (`SAT(requires && orig_ret != mutant_ret)`) with observed `orig_output` vs `mutant_output`.
   - CLI `telos mutate` + `telos verify --require-zero-spec-ambiguity` + MCP tool #10 `telos_mutate_audit`.

### Explicit Non-Goals for Milestone 3
- **No heap allocator / dynamic `Vec<T>` / closures / generics yet** — `slice<T>` is a borrowed `{ptr, i64}` view (stack or C-caller owned) and `own<T>` is value-moved affine ownership.
- **No `with_lock` concurrency or persistent `l3kvg` multi-module workspace yet** — deferred to Milestone 4.
- **No Clang dependency inside `project_telos`** and **no modifications to `project_insight` or `project_dendron`**.

---

## 2. Architecture Overview

```mermaid
flowchart TB
    AGENT["AI Agent / Human"]

    subgraph CLI["src/cli/ (9 CLI Subcommands · 10 MCP Tools · 2 Resources)"]
        CMDS["cli_commands: + mutate · verify --require-zero-spec-ambiguity · -O3"]
        MCP["mcp_server: + telos_mutate_audit (10 Tools)"]
    end

    subgraph IR["telos_ir (ir_version 1 | 2 | 3)"]
        MOD["StructDecl · EnumDecl · Recursive TelosType (Struct/Enum/Result/Slice/Own/Ref/MutRef/Handle)<br/>TaintRole · TypestateOp"]
        CODEC["Bijective JSON · Direct Lite3 · S-Expr Codecs"]
        TC["TelosTypeChecker (+ Exhaustive Match)"]
        BC["TelosBorrowChecker (Affine Moves · Exclusive Borrows · No Escaping Refs)"]
        MOD --> CODEC
        MOD --> TC --> BC
    end

    subgraph VER["telos_verify (Zero LLVM Dependency)"]
        GL["GraphLowerer → insight::InsightGraph (+ Match · Taint/Typestate Attrs)"]
        INS["insight_analysis: IFDS Uninit · IFDS Taint · IDE Typestate · GraphStats · SDGSlicer"]
        VC["vc_prover.cpp: Z3 bv32/64/8 + Structs · Enums/Result · Slice Bounds (0 <= i < len)"]
        TE["test_engine.cpp: T |= S · Path-Completeness Synthesis"]
        MUT["mutator.cpp: AST Mutants · Equiv Filter · Contract Kill · Distinguishing Inputs"]
        VTM["VerifiedTelosModule (Private Constructor Barrier)"]
        GL --> INS --> VTM
        VC --> VTM
        TE --> VTM
        MUT -.-> VTM
    end

    subgraph LLVM["telos_llvm (LLVM 18.1.3 — Proof-Powered Codegen)"]
        CG["Aggregates · Tagged Unions (switch) · {ptr, i64} Inbounds Slices<br/>noalias mut_ref · nsw Proved Arith · willreturn Pure · -O0/-O2/-O3"]
        JIT["ORC LLJIT Runner · Test Thunks · Mutant Evaluator · AOT ELF · C ABI .h"]
        CG --> JIT
    end

    AGENT <--> CLI --> IR --> VER --> LLVM
```

---

## 3. Section 1: Additive `TelosIR` v0.3 Schema & Dual Codecs

### 3.1 Recursive `TelosType` & Type Declarations ([include/telos/ir.hpp](file:///home/darkfell/dev/project_telos/include/telos/ir.hpp))
- Extend `TypeKind` with `Result` alongside the already-reserved `Struct`, `Enum`, `Slice`, `Own`, `Ref`, `MutRef`, `Handle`.
- Make `TelosType` a value-semantic recursive type (deep copy/move/equality, bounded depth `<= 16`):
  ```cpp
  struct TelosType {
      TypeKind kind = TypeKind::Void;
      std::string name;                        // Struct / Enum / Handle tag name
      std::unique_ptr<TelosType> elem;         // Slice<T>, Own<T>, Ref<T>, MutRef<T>, Result ok T
      std::unique_ptr<TelosType> err_type;     // Result err E
      // deep copy, move, operator==, factories: make_struct, make_enum, make_result, make_slice, make_own, make_ref, make_mut_ref, make_handle
  };
  ```
- Module-level declarations on `TelosModule`:
  - `struct FieldDecl { std::string name; TelosType type; };`
  - `struct StructDecl { std::string name; std::vector<FieldDecl> fields; };`
  - `struct VariantDecl { std::string name; std::optional<TelosType> payload; };`
  - `struct EnumDecl { std::string name; std::vector<VariantDecl> variants; };`
  - `TelosModule` adds `std::vector<StructDecl> structs;` and `std::vector<EnumDecl> enums;`.
  - `TelosPatch` adds `upsert_structs`, `remove_struct_names`, `upsert_enums`, `remove_enum_names`.
- Security & protocol annotations on `ExternFuncDecl` and `FuncDecl`:
  - `enum class TaintRole : uint8_t { None, Source, Sink, Sanitizer };`
  - `enum class TypestateOp : uint8_t { None, Open, Use, Close };`
  - `TaintRole taint_role = TaintRole::None;`
  - `TypestateOp typestate_op = TypestateOp::None;`

### 3.2 New Expressions & Statements
- **Expressions (`Expr::Variant`)**:
  - `StructInit { std::string type_name; std::vector<Expr> field_values; }` (positional matching `StructDecl::fields`)
  - `FieldGet { std::unique_ptr<Expr> base; std::string field_name; }`
  - `EnumInit { std::string enum_name; std::string variant_name; std::unique_ptr<Expr> payload; }` (payload null when unit variant)
  - `OkExpr { TelosType ok_type; TelosType err_type; std::unique_ptr<Expr> value; }`
  - `ErrExpr { TelosType ok_type; TelosType err_type; std::unique_ptr<Expr> value; }`
  - `SliceLen { std::unique_ptr<Expr> slice; }` (returns `I64`, always `>= 0`)
  - `SliceIndex { std::unique_ptr<Expr> slice; std::unique_ptr<Expr> index; }` (returns `elem` type)
  - `Borrow { std::string var_name; }` (produces `ref<T>`)
  - `BorrowMut { std::string var_name; }` (produces `mut_ref<T>`)
  - `Deref { std::unique_ptr<Expr> operand; }` (reads `T` from `ref<T>` / `mut_ref<T>`)
- **Statements (`Stmt::Variant`)**:
  - `FieldSet { std::string var_name; std::string field_name; Expr value; }` (mutates field on owned local struct or `mut_ref<Struct>`)
  - `DerefAssign { std::string var_name; Expr value; }` (writes through `mut_ref<T>`)
  - `Match { Expr scrutinee; std::vector<MatchArm> arms; }` where `MatchArm { std::string variant_name; std::optional<std::string> bind_name; std::vector<Stmt> body; }`

### 3.3 Canonical S-Expression & JSON/Lite3 Bijection (`ir_version: 1 | 2 | 3`)
- `uses_v3_features(mod)` detects any `structs`/`enums`, any v3 `TypeKind`/`Expr`/`Stmt`, or any non-`None` `taint_role`/`typestate_op`.
- Milestone 1 (`ir_version: 1`) and Milestone 2 (`ir_version: 2`) outputs remain 100% byte-for-byte unchanged!
- **Canonical S-Expr Forms**:
  - Types: `(struct "Point")`, `(enum "Status")`, `(result i32 i32)`, `(slice i32)`, `(own (struct "Buf"))`, `(ref (struct "Point"))`, `(mut_ref (struct "Point"))`, `(handle "File")`
  - Decl: `(struct "Point" (field x i32) (field y i32))`, `(enum "Status" (variant Ok) (variant Fail i32))`
  - Roles: `(taint source|sink|sanitizer)`, `(typestate open|use|close)`
  - Exprs: `(struct_init "Point" (i32 1) (i32 2))`, `(field (var p) x)`, `(enum_init "Status" "Fail" (i32 7))`, `(ok i32 i32 (i32 42))`, `(err i32 i32 (i32 -1))`, `(slice_len (var s))`, `(slice_index (var s) (var i))`, `(borrow p)`, `(borrow_mut p)`, `(deref (var r))`
  - Stmts: `(field_set p x (i32 10))`, `(deref_set r (i32 5))`, `(match (var res) (arm "Ok" v (ret (var v))) (arm "Err" e (ret (i32 0))))`

---

## 4. Section 2: Type Checking, Lexical Ownership/Borrow Checking & Z3 Aggregate/Slice VCs

### 4.1 `TelosTypeChecker` Extensions (`src/ir/typecheck.cpp`)
- Validate `StructDecl` & `EnumDecl` names (`is_valid_identifier`, unique across structs & enums), field/variant names (unique within decl), no infinite value-type recursion (`Struct` A containing `Struct` A directly → `RecursiveType`), no `Void` struct fields, no `Ref`/`MutRef` stored inside `Struct`/`Enum`/`Result` fields (keeps lexical borrow soundness airtight!).
- `Stmt::Match`: scrutinee must be `Enum` or `Result`; every arm's `variant_name` must exist; no duplicate arms; **all variants must be covered** (`NonExhaustiveMatch`); `bind_name` allowed iff variant has a payload (binds payload in arm's fresh inner scope); `definite_return(Match)` is `true` iff EVERY arm definitely returns!
- `SliceIndex`: `slice` must be `Slice<T>`, `index` must be `I32` or `I64`, returns `T`.
- `FieldSet` / `DerefAssign`: mutating through a `mut_ref<T>` parameter requires `EffectBits::WriteMem` in the enclosing function's effect set (mutating a local owned variable via `FieldSet` does not require `WriteMem`, matching `Stmt::Assign`).

### 4.2 Lexical Affine Ownership & Scoped Borrow Checker (`include/telos/borrow_check.hpp`, `src/ir/borrow_check.cpp`)
- `is_copy_type(type, structs, enums)`: `true` for primitives, `Slice`, `Ref`, and `Struct`/`Enum`/`Result` whose fields/payloads are all Copy; `false` (affine/move-only) for `Own<T>`, `Handle<Tag>`, `MutRef<T>`, and any aggregate transitively containing an affine type.
- Tracks `enum class MoveState { Owned, Moved, MaybeMoved }` per lexical variable:
  - Reading/passing/returning a non-Copy variable transitions it to `Moved`; any subsequent use, borrow, or move emits `RepairDiagnostic(stage=Validate, code="UseAfterMove", json_path)`.
  - Re-assigning (`Stmt::Assign`) an owned variable restores `Owned`.
  - Branch/Match join: `Owned + Moved -> MaybeMoved` (treated as unusable until re-initialized); `While` loop: moving an outer affine variable inside `body` without definitely re-initializing it on every fallthrough path emits `UseAfterMoveInLoop`!
- **Scoped Aliasing Exclusivity Law**:
  - At every `Expr::Call(callee, args)`: collect all `Borrow(v)` and `BorrowMut(v)` arguments. If any variable `v` appears in `BorrowMut(v)` more than once, OR appears in both `BorrowMut(v)` and `Borrow(v)` (or a direct read/move of `v`), emit `code="BorrowConflict"`!
  - `EscapingBorrow`: forbid any `FuncDecl` returning `Ref<T>` or `MutRef<T>` (verified both in `TelosTypeChecker` and `TelosBorrowChecker`).
  - `Deref(e)` requires `e` of type `Ref<T>` or `MutRef<T>` where `T` is Copy (cannot move out of a borrowed reference!).

### 4.3 Z3 Aggregate & `slice<T>` Bounds VCs (`src/verify/vc_prover.cpp`)
- **Structs**: Flattened per-field symbolic Z3 entries (`var.field0`, `var.field1`, ...), updated cleanly on `Stmt::FieldSet`, merged field-by-field via `z3::ite` across `If` and `Match`, and havoced field-by-field across `While` loops!
- **Enums & `result<T,E>`**: Symbolic pair `{tag: bv32, payload: SymVal}` (with variant discriminant `0..N-1`; for `Result`, `Ok = 0`, `Err = 1`). `Stmt::Match` forks `path_cond && (scrutinee.tag == arm_idx)` for each arm, binding `bind_name` to `scrutinee.payload` and merging fallthroughs cleanly!
- **Bounds-Tracked `slice<T>`**:
  - Represented by `{len: bv64, data: z3::array(bv64 -> elem_sort)}` with entry assumption `z3::sge(len, 0)` (every valid slice has non-negative length!).
  - `SliceLen(s)` returns `s.len` (`bv64`).
  - `SliceIndex(s, idx)`: sign-extends `I32` `idx` to `bv64` (`z3::sext(idx, 32)`) or uses `I64` `idx` directly, and proves:
    `path_cond => (z3::sge(idx_64, 0) && z3::slt(idx_64, s.len))`
    Failure emits `RepairDiagnostic(stage=FormalProof, code="SliceOutOfBounds", json_path, witness_json)` including both the offending index and `<slice>_len`!
  - Element value returned is `z3::select(s.data, idx_64)` so contracts can even reason about slice element consistency (e.g., `slice_index(s, i) == slice_index(s, i)`!).
- **Borrows (`Ref<T>`/`MutRef<T>`)**: Modeled transparently as alias-free value bindings in symbolic execution (`Borrow`/`Deref` read the variable's symbolic value; `DerefAssign` updates it).

---

## 5. Section 3: `insight_analysis` IFDS Taint + IDE Typestate & Semantic AST Mutation (`SpecAmbiguity`)

### 5.1 `insight_analysis` IFDS Taint & IDE Typestate (`src/verify/graph_lower.cpp`, `src/verify/verifier.cpp`)
- **Graph Lowering Conventions (Matched Directly to `project_insight/src/analysis/{taint,typestate}_analysis.cpp`)**:
  - For every `Let`/`Assign` whose RHS contains a `Call(callee, args)`:
    - Emit `EdgeKind::CALLS` + `EdgeKind::INVOKE_CALL` (`call_bb -> callee_sym`), set attributes `callee_name = callee_name`, `lhs_var = std::to_string(dest_var_id)` (and `is_sanitizer = "true"` when `callee.taint_role == Sanitizer`) on `call_bb`.
    - Emit `EdgeKind::PARAM_BINDING` (`call_bb -> arg_var_id`, `arg_index = k`) for every variable argument (including borrowed variables!).
    - Emit `EdgeKind::DFG` (`src_var -> dest_var`) for value/field/slice copies so `TaintAnalysisProblem` propagates taint across assignments and expressions.
  - For `Stmt::Match`: lower each arm via chained `ControlKind::Branch` nodes (`BRANCH_TRUE` -> arm body -> `merge_bb`, `BRANCH_FALSE` -> next arm) so `IFDSSolver<UninitFact>`, `IFDSSolver<TaintFact>`, `IDESolver<TypestateFact, ResourceState>`, and `SDGSlicer` cover every arm.
  - Build `insight::TaintAnalysisConfig` from `default_taint_config()` + all `ExternFuncDecl`/`FuncDecl` names with `TaintRole::{Source, Sink, Sanitizer}`.
  - Build `insight::TypestateConfig` from default `TypestateConfig` + all `ExternFuncDecl`/`FuncDecl` names with `TypestateOp::{Open, Use, Close}`.
- **Verifier Stage 3b (`src/verify/verifier.cpp`)**:
  - Options on `TelosVerifyOptions`: `bool strict_taint = true;`, `bool strict_typestate = true;`, `bool require_zero_spec_ambiguity = false;`.
  - Runs `insight::TaintAnalysisProblem` + `IFDSSolver<TaintFact>` → maps any `TaintVulnerability` to `RepairDiagnostic(stage=Validate, code="TaintViolation", json_path)` (`report.taint_violations`).
  - Runs `insight::TypestateProblem` + `IDESolver<TypestateFact, ResourceState>` → maps any `TypestateViolation` (`UseAfterClose`, `DoubleClose`, `UseBeforeOpen`, `ResourceLeak`) to `RepairDiagnostic(stage=Validate, code="TypestateViolation", json_path)` (`report.typestate_violations`).

### 5.2 Semantic AST Mutation & `SpecAmbiguity` Escalation (`include/telos/mutator.hpp`, `src/verify/mutator.cpp`, + `telos_llvm`)
- **Deterministic Mutant Generators** (capped at `kMaxMutantsPerFn = 32` per function, single-site edits on cloned `TelosModule`):
  1. Relational flips: `Lt ↔ Lte`, `Gt ↔ Gte`, `Eq ↔ Neq`
  2. Arithmetic swaps: `Add ↔ Sub`, `Mul → Add`
  3. Logical swaps: `And ↔ Or`, drop `Unary::Not`
  4. Constant boundary nudge: non-zero `LitI32(c)` / `LitI64(c)` → `0` (or `c + 1` if `c != INT_MAX`)
  5. Return boundary substitution: non-literal scalar `Return(expr)` → `Return(0)`
- **Equivalent-Mutant Filter & Distinguishing Input Synthesis (`TelosMutator` in `telos_verify`, zero LLVM)**:
  - For each generated mutant `(orig_fn, mut_fn)`:
    1. Typecheck + borrow-check mutant (skip if ill-typed).
    2. For loop-free / contract-verifiable functions, query Z3 for `SAT(requires && orig_ret(params) != mut_ret(params))`. If UNSAT → classify **`Equivalent`** (skipped from mutation score denominator — zero false-positive `SpecAmbiguity`!). If SAT → extract the exact concrete **distinguishing input** `args`!
    3. Run `TelosVerifier::verify(mutant_mod, {.strict_dead_branches = false, .verify_contracts = true})` (Contract Kill check):
       - If `!ver.ok` → classify **`KilledByContract`**!
       - If `ver.ok` → mutant survived Z3 contracts (`VerifiedTelosModule` produced!) → pass to `telos_llvm` Stage B!
- **Stage B — Test Kill & `SpecAmbiguity` Escalation (`TelosLlvmBackend::audit_mutations_jit` in `telos_llvm`)**:
  - For each contract-surviving verified mutant:
    - Execute existing `TestDecl` suite via `run_tests_jit(mutant_verified)`.
    - If any test fails → classify **`KilledByTest`** and emit a **`ContractWeakness`** notice (`json_path`, `original_sexpr`, `mutated_sexpr`).
    - If ALL tests pass → classify **`Survived`** (**`SpecAmbiguity`**!), evaluate BOTH `orig_verified` and `mutant_verified` on the Z3 distinguishing input via ORC `LLJIT` thunk to record `orig_output` vs `mutant_output`, and emit a structured `SpecAmbiguityRecord` + `RepairDiagnostic(stage=FormalProof, code="SpecAmbiguity", json_path, witness_json)`!
  - Computes `MutationAuditReport`: `total_mutants`, `equivalent_mutants`, `killed_by_contract`, `killed_by_test`, `survived_ambiguities`, `mutation_score_pct`, `contract_weaknesses[]`, `spec_ambiguities[]`.

---

## 6. Section 4: Proof-Powered LLVM 18 Lowering, C ABI Headers & Optimization Parity

### 6.1 Maintaining (and Exceeding) Clang C++ Performance
Telos runs the exact same LLVM 18.1.3 `PassBuilder` pipeline as `clang-18`, PLUS emits proof-derived LLVM IR attributes that C++ Clang cannot infer:
1. **`noalias nonnull` on `mut_ref<T>` & `readonly nonnull` on `ref<T>`**: Proved sound by `TelosBorrowChecker`; unlocks LLVM `LICM`, `GVN`, and loop auto-vectorization without manual `__restrict__`.
2. **`add nsw` / `sub nsw` / `mul nsw`**: Emitted on integer arithmetic inside functions where `TelosVcProver` proved signed overflow freedom (`verified.report().vc_checks_failed == 0` and overflow-checked) — unlocks `SCEV` induction variable optimization and SIMD vectorization!
3. **`getelementptr inbounds` + zero runtime bounds checks on `slice<T>`**: Proved safe by Z3 `SliceOutOfBounds` VCs — hot slice loops compile with zero inner-loop bounds branches!
4. **`memory(none)` (`readnone`) + `willreturn` + `nounwind` on verified `Pure` functions**: Every `Pure` function with verified termination (`decreases` / loop-free) gets `willreturn` + `nounwind`, enabling cross-function hoisting and CSE.
5. **Entry-block `alloca` hoisting** for all `Let`, `StructInit`, `EnumInit`, `Match` temporaries (never allocating inside `while` bodies), keeping `mem2reg` + `SROA` 100% effective.
6. **`OptLevel::O3` & `--cpu` support**: Extend `OptLevel { O0, O2, O3 }` (`PassBuilder::buildPerModuleDefaultPipeline(OptimizationLevel::O3)`) while keeping `-O2` + `"x86-64"` as the deterministic Clang-18 parity baseline!

### 6.2 Aggregate & C ABI Layout (`src/codegen/llvm_codegen.cpp`)
- **`Struct`**: `llvm::StructType::create(ctx, field_types, "struct." + name)` (C-compatible natural alignment); `StructInit` / `FieldGet` / `FieldSet` via `CreateStructGEP`.
- **`Enum` & `Result<T,E>`**: Tagged union `{ i32 tag, [max_payload_bytes x i8] payload }` (aligned to max payload alignment, zero-initialized padding); `Stmt::Match` lowers to `llvm::SwitchInst` on `tag`.
- **`Slice<T>`**: `{ ptr data, i64 len }` (16 bytes, passed in two registers `%rdi, %rsi` on x86-64 System V ABI — matching `clang-18` `typedef struct { const T* data; int64_t len; }` identically!).
- **`Own<T>` / `Ref<T>` / `MutRef<T>` / `Handle<Tag>`**: `Own<T>` lowers as `T` directly (zero wrapper overhead); `Ref<T>`/`MutRef<T>` lower as `ptr`; `Handle<Tag>` lowers as `ptr` (`void*`).
- **C ABI `.h` Header (`emit_c_header`)**: Emits topological `typedef struct` definitions for structs, tagged-union `typedef`s for enums & referenced `result<T,E>` instantiations, `telos_slice_<T>` structs, `typedef void* <HandleTag>;`, `const T*` / `T*` for `ref<T>` / `mut_ref<T>`, and exact `extern "C"` prototypes!

### 6.3 CLI & MCP Additions
- **CLI**:
  - `telos mutate --input <file> [--fn <symbol_id>] [--max-mutants 32] [--fail-on-ambiguity] [-O0|-O2|-O3]` (exit `0` clean, `2` surviving `SpecAmbiguity` with `--fail-on-ambiguity`, `1` IO/usage error).
  - `telos verify --require-zero-spec-ambiguity`, `--no-strict-taint`, `--no-strict-typestate`.
  - `-O3` and `--cpu <name>` accepted by `run`, `build`, `test`, `synth-tests`, `mutate`.
- **MCP (`tools/list` → 10 tools total)**:
  - Add **`telos_mutate_audit`** (`input`, `fn_id?`, `max_mutants?`, `fail_on_ambiguity?`), stdout-isolated during JIT mutant evaluation!
  - Extend `telos_verify` with optional `strict_taint`, `strict_typestate`, `strict_tautological_ensures`.

---

## 7. Complete Verification Plan

1. **Task 0 (M2 Housekeeping)**: Zero regressions across all 6 Milestone 1 & 2 CTest suites (`1,761+` assertions, 3-Layer Clang-18 `Hello, World!` bit-for-bit parity intact).
2. **Task 1 (`TelosIR` v0.3, Codecs, `TelosTypeChecker` & `TelosBorrowChecker` — `test_telos_borrow`)**:
   - Exact tri-format JSON/Lite3/S-expr bijection for `StructDecl`, `EnumDecl`, `Result`, `Slice`, `Own`, `Ref`, `MutRef`, `Handle`, `Match`, `TaintRole`, `TypestateOp` (`ir_version: 3`), preserving v1 & v2 byte-for-byte compatibility.
   - `NonExhaustiveMatch`, `RecursiveType`, `UseAfterMove`, `UseAfterMoveInLoop`, `BorrowConflict`, `EscapingBorrow`, valid shared borrows & `FieldSet`/`DerefAssign`.
3. **Task 2 (Z3 Struct/Enum/Result/Slice-Bounds VCs + `insight_analysis` IFDS Taint & IDE Typestate — `test_telos_security`)**:
   - `sum_slice(s: slice<i32>)` with `while (i < len(s))` proves bounds-safe; off-by-one `i <= len(s)` fails with `SliceOutOfBounds` + concrete `witness_json`.
   - `safe_div_result(a, b) -> result<i32, i32>` + `Match` proves `Ok`/`Err` postconditions.
   - IFDS Taint: `read_untrusted() -> exec_sql(raw)` fails with `TaintViolation`; `read_untrusted() -> sanitize_sql() -> exec_sql()` passes!
   - IDE Typestate: `UseAfterClose`, `DoubleClose`, `ResourceLeak` all caught as `TypestateViolation`; `open -> use -> close` passes!
4. **Task 3 (Proof-Powered LLVM 18 Lowering for Aggregates/Slices/Handles, `-O3`, C ABI `.h` & Native Parity — `test_telos_llvm` + `test_telos_tests`)**:
   - Verifies `noalias nonnull`, `nsw`, `inbounds` GEP, `willreturn` in emitted LLVM IR!
   - Compiles `sum_slice(slice<i32>)`, `make_point(Point)`, `translate_point(mut_ref<Point>)`, and `safe_div_result(result<i32,i32>)` to `.o` + `.h`, links with a C harness (`cc -Wall -Wextra -Werror`), and verifies exact native output parity against `clang-18 -O2`!
   - Verifies Milestone 1 3-Layer Clang-18 `Hello, World!` `.text` + `.rodata` bit-for-bit SHA-256 parity remains 100% green!
5. **Task 4 (Semantic AST Mutation Engine & `SpecAmbiguity` Escalation — `test_telos_mutation`)**:
   - Weak `abs_i32` (`ensures result >= 0` only, no negative test) triggers `SpecAmbiguity` with surviving mutant `return 0`, concrete distinguishing input `{"x": -5}`, `orig_output == "5"`, `mutant_output == "0"`.
   - Adding a test kills it as `KilledByTest` + `ContractWeakness`.
   - Tightening `ensures ((x < 0 && result == -x) || (x >= 0 && result == x))` kills 100% of non-equivalent mutants by `KilledByContract` (`spec_ambiguities == 0`, `mutation_score_pct == 100.0`)!
6. **Task 5 (CLI `mutate`, 10-Tool MCP Server, M3 E2E & `README.md` — `test_telos_e2e`)**:
   - Persistent MCP `--stdio` agent loop: agent submits weak `abs_i32` → calls `telos_mutate_audit` → receives `SpecAmbiguity` with distinguishing input `{"x": -5}` → patches stronger `ensures` via `telos_patch_and_verify` → re-runs `telos_mutate_audit(fail_on_ambiguity: true)` → `0` ambiguities, `100%` contract-killed!
   - `project_insight` 478/478 tests remain untouched and green; `ldd build/telos` confirms ZERO Clang libraries.
