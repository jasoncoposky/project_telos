# Project Telos — Milestone 3 (`v0.3`) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Deliver Milestone 3 (`v0.3.0`) of `project_telos`: M2 housekeeping cleanup, additive `TelosIR` v0.3 (`struct`/`enum`/`result<T,E>`/`slice<T>`/`own`/`ref`/`mut_ref`/`handle` + `TaintRole`/`TypestateOp`), lexical affine ownership & scoped borrow checking, Z3 aggregate & `slice<T>` bounds proofs, `insight_analysis` IFDS Taint + IDE Typestate integration, proof-powered LLVM 18.1.3 lowering (`noalias`, `nsw`, `inbounds`, `willreturn`, `-O3`/`--cpu`, C ABI `.h`), and the semantic AST mutation engine with `SpecAmbiguity` escalation across CLI and 10-tool MCP server.

**Architecture:** Extend `telos_ir` additively (`ir_version: 1 | 2 | 3`) with recursive value-semantic `TelosType`, algebraic declarations, and a dedicated lexical `TelosBorrowChecker`. Extend `telos_verify` (still zero LLVM) with shared Z3/literal helpers (`src/verify/z3_common.hpp`), flattened aggregate + `{len, Array}` slice-bounds VCs in `TelosVcProver`, call-site attribute & `PARAM_BINDING` lowering in `GraphLowerer` feeding `insight::TaintAnalysisProblem` and `insight::TypestateProblem`, and deterministic AST mutant generation + Z3 equivalence/contract-kill/distinguishing-input synthesis in `TelosMutator`. Extend `telos_llvm` with proof-derived LLVM IR attributes, C-compatible aggregate/tagged-union/`{ptr, i64}` slice lowering, full C ABI `.h` emission, `-O3`/`--cpu`, and ORC `LLJIT` mutant test-kill & `SpecAmbiguity` output evaluation behind the `VerifiedTelosModule` barrier, then expose `telos mutate`, `--require-zero-spec-ambiguity`, and MCP tool #10 `telos_mutate_audit` in `src/cli/`.

**Architecture Diagram:**

```mermaid
graph TD
    subgraph CLI["src/cli/ (9 Subcommands · 10 MCP Tools)"]
        CMDS["cli_commands: mutate · verify --require-zero-spec-ambiguity · -O3/--cpu"]
        MCP["mcp_server: + telos_mutate_audit"]
    end

    subgraph IR["telos_ir (ir_version 1 | 2 | 3)"]
        AST["ir.{hpp,cpp}: StructDecl · EnumDecl · Recursive TelosType · Match · Slice · Borrow · Taint/Typestate"]
        CODEC["codec_lite3.cpp · codec_sexpr.cpp (Bijective JSON/Lite3/S-Expr)"]
        TC["typecheck.cpp (+ Exhaustive Match · Non-Recursive Value Types)"]
        BC["borrow_check.{hpp,cpp} (Affine Moves · Exclusive Borrows · No Escaping Refs)"]
        AST --> CODEC
        AST --> TC --> BC
    end

    subgraph VER["telos_verify (Zero LLVM Dependency)"]
        ZC["z3_common.hpp (Shared Z3 + Literal Helpers)"]
        GL["graph_lower.cpp (+ Match · Call Attrs · PARAM_BINDING · DFG)"]
        INS["insight_analysis: IFDS Uninit · IFDS Taint · IDE Typestate · GraphStats · SDGSlicer"]
        VC["vc_prover.cpp (+ Structs · Enums/Result · Slice Bounds 0 <= i < len)"]
        TE["test_engine.cpp (+ PathCoverageReport::truncated)"]
        MUT["mutator.{hpp,cpp} (AST Mutants · Z3 Equiv Filter · Contract Kill · Witness Input)"]
        VTM["VerifiedTelosModule (Private Constructor Barrier)"]
        GL --> INS --> VTM
        ZC --> VC --> VTM
        ZC --> TE --> VTM
        ZC --> MUT -.-> VTM
    end

    subgraph LLVM["telos_llvm (LLVM 18.1.3)"]
        CG["llvm_codegen.cpp: Struct · Tagged Union · {ptr,i64} Slice · noalias/nsw/inbounds/willreturn · -O3 · C .h"]
        JIT["ORC LLJIT: run_jit · run_tests_jit · synthesize_tests_jit · audit_mutations_jit"]
        CG --> JIT
    end

    CLI --> IR --> VER --> LLVM
```

**Tech Stack:** C++20, CMake >= 3.25, `project_insight` (`INSIGHT_ANALYSIS_ONLY=ON`: `insight_graph` + `insight_analysis`), `project_dendron` (`dendron_synth`, `lite3-cpp`), Z3 C++ API (`/usr/include/z3++.h`), `nlohmann_json`, LLVM 18.1.3 (`PassBuilder`, ORC `LLJIT`).

## Global Constraints

- **Zero Clang inside `project_telos`**: Never call `find_package(Clang)`, never include Clang headers, never link `libclang*`. `ldd build/telos` MUST contain zero `clang` libraries. External `clang-18` is spawned ONLY in parity tests via `fork`/`execvp`.
- **Zero modifications to `project_insight` or `project_dendron`**: Consumed strictly as read-only sibling repositories (`../project_insight` and `../project_dendron`). Keep `project_insight/features_capabilities.md` untouched/untracked.
- **100% Milestone 1 & 2 Backward Compatibility**: `ir_version: 1` and `ir_version: 2` JSON/Lite3/S-expr outputs stay byte-for-byte compatible, and Milestone 1's 3-Layer Clang-18 `Hello, World!` bit-for-bit `.text` + `.rodata` SHA-256 parity gate MUST remain green after every task.
- **Zero Warnings**: Every target compiles cleanly with `-Wall -Wextra` and zero compiler warnings.
- **Type-Enforced Verification Barrier**: `VerifiedTelosModule` retains its private constructor (`friend class TelosVerifier;`); every `TelosLlvmBackend` entry point accepts ONLY `const VerifiedTelosModule&`.
- **Bounded Resource Safety**: Retain `kMaxIrDepth = 128`, `kMaxWireBytes = 1048576`, `kMaxTypeDepth = 16`, `kMaxSynthPathsPerFn = 64`, `kMaxMutantsPerFn = 32`, and stdout-isolated JIT execution inside MCP `--stdio`.

---

### Task 0: Milestone 2 Review Housekeeping & Shared Z3 Helpers

**Files:**
- Create: `src/verify/z3_common.hpp`
- Modify: `include/telos/test_engine.hpp:24-30`
- Modify: `src/verify/vc_prover.cpp:20-75` (replace duplicate helpers with `#include "z3_common.hpp"`)
- Modify: `src/verify/test_engine.cpp:20-160` (replace duplicate helpers with `#include "z3_common.hpp"` and set `coverage.truncated`)
- Modify: `src/ir/codec_lite3.cpp:1160-1400,2715-2965` (extract file-scope `decode_expr_list_json` and reuse file-scope `decode_expr_list_l3` — eliminate shadowed local lambda)
- Modify: `src/cli/cli_common.cpp` (`coverage_to_json` adds `"truncated": cov.truncated`)
- Modify: `src/verify/synth_profile.cpp:55-65,300-312` (clean stale `v1` wording to `v1/v2/v3` or `v1/v2`)
- Modify: `README.md:85-90` (fix `DivisionByZero` → `DivByZero`)
- Test: `tests/test_telos_tests.cpp`

**Interfaces:**
- Consumes: existing `include/telos/ir.hpp`, `include/telos/test_engine.hpp`, `include/telos/vc_prover.hpp`, `z3++.h`, `nlohmann/json.hpp`.
- Produces:
  - Internal header `src/verify/z3_common.hpp` in `namespace telos::detail` providing `is_signed_int`, `elapsed_ms_since`, `sanitize_ident`, `make_formal_diag`, `CalleeContract`, `build_callee_table`, `make_z3_sort`, `z3_literal_from_expr`, `extract_z3_expr_from_model`, and `extract_witness_json`.
  - `PathCoverageReport::truncated` (`bool truncated = false;`) exposed in `coverage_to_json`.

- [ ] **Step 1: Add failing test for `PathCoverageReport::truncated` in `tests/test_telos_tests.cpp`**

Append a focused unit test to [tests/test_telos_tests.cpp](file:///home/darkfell/dev/project_telos/tests/test_telos_tests.cpp) verifying that `PathCoverageReport::truncated` defaults to `false` on small functions and flips to `true` when feasible paths exceed `kMaxSynthPathsPerFn` (e.g., 7 sequential independent `if (x > k)` branches = $2^7 = 128 > 64$ feasible paths):

```cpp
void test_path_coverage_truncated_flag() {
    TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "trunc_test";

    FuncDecl fn;
    fn.id = "fn_many_paths";
    fn.name = "many_paths";
    fn.export_c = true;
    fn.params = {{"x", TelosType{TypeKind::I32}}};
    fn.ret_type = TelosType{TypeKind::I32};
    fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});
    // 7 independent branches on x: 2^7 = 128 > kMaxSynthPathsPerFn (64)
    for (int i = 0; i < 7; ++i) {
        fn.body.push_back(Stmt::If{
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(i * 10)),
            {Stmt::Assign{"acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i32(1))}},
            {},
        });
    }
    fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
    mod.functions.push_back(std::move(fn));

    const auto audit = TelosTestEngine::audit_and_measure_coverage(mod, false, 5000);
    // Single-variable linear ordering has 8 feasible paths (not truncated):
    CHECK(!audit.coverage.truncated);

    // 7 independent boolean params -> 2^7 = 128 feasible paths (> 64 -> truncated == true)
    TelosModule mod2;
    mod2.ir_version = 2;
    mod2.module_name = "trunc_bools";
    FuncDecl fn2;
    fn2.id = "fn_bools";
    fn2.name = "bools";
    fn2.export_c = true;
    fn2.ret_type = TelosType{TypeKind::I32};
    fn2.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});
    for (int i = 0; i < 7; ++i) {
        const std::string p = "b" + std::to_string(i);
        fn2.params.push_back({p, TelosType{TypeKind::Bool}});
        fn2.body.push_back(Stmt::If{
            Expr::make_var(p),
            {Stmt::Assign{"acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i32(1))}},
            {},
        });
    }
    fn2.body.push_back(Stmt::Return{Expr::make_var("acc")});
    mod2.functions.push_back(std::move(fn2));

    const auto audit2 = TelosTestEngine::audit_and_measure_coverage(mod2, false, 5000);
    CHECK(audit2.coverage.truncated);
    CHECK(audit2.coverage.total_feasible_paths == kMaxSynthPathsPerFn);
}
```

- [ ] **Step 2: Run build to confirm the new test fails to compile (`truncated` missing)**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_tests -j$(nproc)`
Expected: FAIL — `struct telos::PathCoverageReport` has no member named `truncated`.

- [ ] **Step 3: Create `src/verify/z3_common.hpp` with shared Z3 & literal helpers**

Create [src/verify/z3_common.hpp](file:///home/darkfell/dev/project_telos/src/verify/z3_common.hpp):

```cpp
#pragma once

#include "telos/ir.hpp"

#include "dendron/synth.hpp"

#include <nlohmann/json.hpp>
#include <z3++.h>

#include <chrono>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace telos::detail {

constexpr bool is_signed_int(TypeKind k) noexcept {
    return k == TypeKind::I32 || k == TypeKind::I64;
}

inline uint64_t elapsed_ms_since(std::chrono::steady_clock::time_point start) noexcept {
    const auto delta = std::chrono::steady_clock::now() - start;
    const auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(delta).count();
    return ms > 0 ? static_cast<uint64_t>(ms) : 0ULL;
}

inline std::string sanitize_ident(std::string_view s) {
    std::string out;
    out.reserve(s.size());
    for (char c : s) {
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
            (c >= '0' && c <= '9') || c == '_') {
            out.push_back(c);
        } else {
            out.push_back('_');
        }
    }
    return out;
}

inline dendron::synth::RepairDiagnostic make_formal_diag(std::string code,
                                                         std::string json_path,
                                                         std::string message,
                                                         std::string expected,
                                                         std::string actual,
                                                         std::string witness_json = {}) {
    dendron::synth::RepairDiagnostic d;
    d.stage = dendron::synth::SynthStage::FormalProof;
    d.error_code = dendron::ErrorCode::DomainValidationFailed;
    d.code = std::move(code);
    d.json_path = std::move(json_path);
    d.message = std::move(message);
    d.expected = std::move(expected);
    d.actual = std::move(actual);
    d.witness_json = std::move(witness_json);
    return d;
}

struct CalleeContract {
    std::string id;
    std::string name;
    const std::vector<ParamDecl>* params = nullptr;
    TelosType ret_type{};
    const std::vector<Expr>* requires_exprs = nullptr;
    const std::vector<Expr>* ensures_exprs = nullptr;
};

inline std::unordered_map<std::string, CalleeContract> build_callee_table(const TelosModule& mod) {
    std::unordered_map<std::string, CalleeContract> callees;
    callees.reserve(mod.externs.size() + mod.functions.size());
    for (const auto& ext : mod.externs) {
        callees.emplace(
            ext.id,
            CalleeContract{
                ext.id,
                ext.c_name,
                &ext.params,
                ext.ret_type,
                &ext.requires_exprs,
                &ext.ensures_exprs,
            });
    }
    for (const auto& fn : mod.functions) {
        callees.emplace(
            fn.id,
            CalleeContract{
                fn.id,
                fn.name,
                &fn.params,
                fn.ret_type,
                &fn.requires_exprs,
                &fn.ensures_exprs,
            });
    }
    return callees;
}

inline std::optional<z3::expr> z3_scalar_const(z3::context& ctx,
                                               const std::string& name,
                                               TypeKind k) {
    switch (k) {
        case TypeKind::Bool:
            return ctx.bool_const(name.c_str());
        case TypeKind::I32:
            return ctx.bv_const(name.c_str(), 32);
        case TypeKind::I64:
            return ctx.bv_const(name.c_str(), 64);
        case TypeKind::U8:
            return ctx.bv_const(name.c_str(), 8);
        default:
            return std::nullopt;
    }
}

inline std::optional<z3::expr> z3_scalar_literal(z3::context& ctx,
                                                 const Expr& expr,
                                                 TypeKind expected_kind) {
    if (const auto* b = std::get_if<Expr::LitBool>(&expr.node)) {
        if (expected_kind == TypeKind::Bool) {
            return ctx.bool_val(b->value);
        }
        return std::nullopt;
    }
    if (const auto* i32 = std::get_if<Expr::LitI32>(&expr.node)) {
        if (expected_kind == TypeKind::I32) {
            return ctx.bv_val(static_cast<int>(i32->value), 32);
        }
        if (expected_kind == TypeKind::U8 && i32->value >= 0 && i32->value <= 255) {
            return ctx.bv_val(static_cast<unsigned>(i32->value), 8);
        }
        return std::nullopt;
    }
    if (const auto* i64 = std::get_if<Expr::LitI64>(&expr.node)) {
        if (expected_kind == TypeKind::I64) {
            return ctx.bv_val(static_cast<int64_t>(i64->value), 64);
        }
        return std::nullopt;
    }
    return std::nullopt;
}

inline std::optional<Expr> z3_model_to_scalar_expr(const z3::model& m,
                                                   const z3::expr& sym,
                                                   TypeKind kind) {
    const z3::expr val = m.eval(sym, true);
    if (kind == TypeKind::Bool) {
        return Expr::make_bool(val.is_true());
    }
    if (kind == TypeKind::I32) {
        uint64_t bits = 0;
        if (val.is_numeral_u64(bits)) {
            return Expr::make_i32(static_cast<int32_t>(static_cast<uint32_t>(bits)));
        }
        return Expr::make_i32(0);
    }
    if (kind == TypeKind::I64) {
        uint64_t bits = 0;
        if (val.is_numeral_u64(bits)) {
            return Expr::make_i64(static_cast<int64_t>(bits));
        }
        return Expr::make_i64(0);
    }
    if (kind == TypeKind::U8) {
        uint64_t bits = 0;
        if (val.is_numeral_u64(bits)) {
            return Expr::make_i32(static_cast<int32_t>(bits & 0xFFu));
        }
        return Expr::make_i32(0);
    }
    return std::nullopt;
}

}  // namespace telos::detail
```

- [ ] **Step 4: Wire `z3_common.hpp`, `PathCoverageReport::truncated`, `codec_lite3.cpp` dedup, and doc fixes**

1. In [include/telos/test_engine.hpp](file:///home/darkfell/dev/project_telos/include/telos/test_engine.hpp#L24-L30), add `bool truncated = false;` to `PathCoverageReport`.
2. In [src/verify/vc_prover.cpp](file:///home/darkfell/dev/project_telos/src/verify/vc_prover.cpp) and [src/verify/test_engine.cpp](file:///home/darkfell/dev/project_telos/src/verify/test_engine.cpp), `#include "z3_common.hpp"`, reuse `detail::is_signed_int`, `detail::elapsed_ms_since`, `detail::sanitize_ident`, `detail::make_formal_diag`, `detail::CalleeContract`, `detail::build_callee_table`, `detail::z3_scalar_const`, `detail::z3_scalar_literal`, `detail::z3_model_to_scalar_expr`, and set `report.truncated = true` whenever path exploration hits `kMaxSynthPathsPerFn`.
3. In [src/ir/codec_lite3.cpp](file:///home/darkfell/dev/project_telos/src/ir/codec_lite3.cpp):
   - Extract file-scope helper `bool decode_expr_list_json(const Json& obj, const char* field_name, const std::string& path, std::vector<Expr>& target, uint32_t depth, std::vector<RepairDiagnostic>& diags)` and call it from both `decode_extern_json` and `decode_func_json`.
   - Delete the shadowed local lambda `decode_expr_list_l3` inside `decode_func_l3` (lines ~2906-2956) and call the file-scope `decode_expr_list_l3(ctx, obj_ofs, kL3Requires, path, out.requires_exprs)` and `decode_expr_list_l3(ctx, obj_ofs, kL3Ensures, path, out.ensures_exprs)` directly.
4. In [src/cli/cli_common.cpp](file:///home/darkfell/dev/project_telos/src/cli/cli_common.cpp), add `j["truncated"] = cov.truncated;` in `coverage_to_json`.
5. In [README.md](file:///home/darkfell/dev/project_telos/README.md#L87), fix `DivisionByZero` → `DivByZero`.
6. In [src/verify/synth_profile.cpp](file:///home/darkfell/dev/project_telos/src/verify/synth_profile.cpp#L306), update `"Telos IR v1 canonical module profile..."` → `"Telos IR canonical module profile (`telos.ir.v1`) with IFDS + Z3 + GraphStats pre-commit verification"`.

- [ ] **Step 5: Build and run all 6 CTest suites**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure
```
Expected: 6/6 tests PASS, 0 compiler warnings, `test_telos_tests` passes new `test_path_coverage_truncated_flag`.

- [ ] **Step 6: Commit Task 0**

```bash
git -C /home/darkfell/dev/project_telos add src/verify/z3_common.hpp include/telos/test_engine.hpp src/verify/vc_prover.cpp src/verify/test_engine.cpp src/ir/codec_lite3.cpp src/cli/cli_common.cpp src/verify/synth_profile.cpp README.md tests/test_telos_tests.cpp
git -C /home/darkfell/dev/project_telos commit -m "refactor(telos): M2 housekeeping — shared z3_common, codec dedup, PathCoverageReport::truncated"
```

---

### Task 1: Additive `TelosIR` v0.3, Tri-Format Bijective Codecs, `TelosTypeChecker` & `TelosBorrowChecker`

**Files:**
- Modify: `include/telos/ir.hpp` (full recursive `TelosType`, `TypeKind::Result`, `FieldDecl`, `StructDecl`, `VariantDecl`, `EnumDecl`, `TaintRole`, `TypestateOp`, new `Expr`/`Stmt` variants, `TelosModule::structs`/`enums`, `TelosPatch` struct/enum ops, `uses_v3_features`)
- Modify: `src/ir/ir.cpp` (deep copy/move/equality, factories, `type_to_string` returning `std::string` + `primitive_type_to_string`, `taint_role_to_string`/`string_to_taint_role`, `typestate_op_to_string`/`string_to_typestate_op`, `uses_v3_features`)
- Modify: `src/ir/codec_lite3.cpp` (`ir_version: 1|2|3`, JSON & direct Lite3 encode/decode for recursive `TelosType`, `structs`, `enums`, `taint_role`, `typestate_op`, all v3 `Expr`/`Stmt` variants, `TelosPatch` struct/enum upserts/removes)
- Modify: `src/ir/codec_sexpr.cpp` (canonical bijective S-expr encode/decode for all v3 types, decls, roles, exprs, stmts, plus updated `sexpr_grammar_spec()`)
- Modify: `src/ir/typecheck.cpp` (struct/enum uniqueness, non-recursive value types, no `Void`/borrow fields inside aggregates, exhaustive `Match`, `SliceLen`/`SliceIndex`, `Borrow`/`BorrowMut`/`Deref`/`DerefAssign`, `FieldSet` `WriteMem` rule)
- Create: `include/telos/borrow_check.hpp`
- Create: `src/ir/borrow_check.cpp` (`TelosBorrowChecker`: affine move tracking `UseAfterMove` / `UseAfterMoveInLoop`, call-site aliasing exclusivity `BorrowConflict`, `EscapingBorrow`, `MoveOutOfBorrow`)
- Modify: `src/verify/synth_profile.cpp` (update Draft-2020-12 JSON Schema for `ir_version: 1|2|3`, `structs`, `enums`, recursive types, `taint_role`, `typestate_op`)
- Modify: `src/codegen/llvm_codegen.cpp` (add clean non-crashing fallbacks for v3 `Expr`/`Stmt`/`TypeKind` switches so `telos_llvm` builds cleanly with `-Wall -Wextra` prior to Task 3)
- Modify: `src/verify/graph_lower.cpp`, `src/verify/vc_prover.cpp`, `src/verify/test_engine.cpp` (ensure all `std::visit` / `switch(TypeKind)` compile cleanly with `-Wall -Wextra` on v3 variants prior to Task 2)
- Modify: `CMakeLists.txt` (add `src/ir/borrow_check.cpp` to `telos_ir`, add `test_telos_borrow` CTest executable)
- Modify: `tests/test_telos_ir.cpp` (v3 tri-format bijection + v1/v2 untouched compatibility + typecheck error matrix)
- Create: `tests/test_telos_borrow.cpp`

**Interfaces:**
- Consumes: `dendron::synth::RepairDiagnostic`, `lite3cpp::Buffer`/`BufferView`, `nlohmann::json`.
- Produces:
  - Recursive `TelosType` with factories: `TelosType::make_primitive(TypeKind)`, `make_struct(name)`, `make_enum(name)`, `make_result(ok, err)`, `make_slice(elem)`, `make_own(elem)`, `make_ref(elem)`, `make_mut_ref(elem)`, `make_handle(tag)` + `kMaxTypeDepth = 16`.
  - `StructDecl`, `EnumDecl`, `TaintRole`, `TypestateOp`, `Expr::{StructInit, FieldGet, EnumInit, OkExpr, ErrExpr, SliceLen, SliceIndex, Borrow, BorrowMut, Deref}`, `Stmt::{FieldSet, DerefAssign, Match}`.
  - `TelosBorrowChecker::check(const TelosModule& mod)` returning `BorrowCheckResult { bool ok; std::vector<RepairDiagnostic> diagnostics; }` and helper `bool is_copy_type(const TelosType&, const TelosModule&)`.

- [ ] **Step 1: Write failing tests in `tests/test_telos_borrow.cpp` and `tests/test_telos_ir.cpp`**

Create [tests/test_telos_borrow.cpp](file:///home/darkfell/dev/project_telos/tests/test_telos_borrow.cpp) covering:
1. Valid Copy struct (`Point{i32 x, i32 y}`) reused multiple times + local `FieldSet` + shared `Borrow` twice in same call (`ok == true`).
2. `UseAfterMove`: moving `own<Point>` or `handle<File>` into a callee or second `Let`, then reading it again → `code == "UseAfterMove"`.
3. `UseAfterMoveInLoop`: moving an outer `own<Point>` inside a `While` body without re-initializing it → `code == "UseAfterMoveInLoop"`.
4. `BorrowConflict`: passing `(borrow_mut p)` twice OR `(borrow_mut p)` alongside `(borrow p)` or `(var p)` in the same `Call` → `code == "BorrowConflict"`.
5. `EscapingBorrow`: function returning `ref<i32>` or `mut_ref<Point>` → `code == "EscapingBorrow"`.
6. `MoveOutOfBorrow`: `Deref` of `ref<own<i32>>` → `code == "MoveOutOfBorrow"`.
7. Valid re-initialization after move (`let a: own<i32> = ...; consume(a); a = ...; consume(a);` → `ok == true`).
8. Valid `Match` on `result<i32, i32>` and custom `EnumDecl` (exhaustive passes; missing arm fails `TelosTypeChecker` with `NonExhaustiveMatch`; recursive struct fails with `RecursiveType`).

```cpp
// tests/test_telos_borrow.cpp (excerpt of core checks)
#include "telos/borrow_check.hpp"
#include "telos/codec.hpp"
#include "telos/ir.hpp"
#include "telos/typecheck.hpp"

#include <cstdlib>
#include <iostream>
#include <string>

using namespace telos;

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond)                                                              \
    do {                                                                         \
        if (cond) {                                                              \
            ++g_pass;                                                            \
        } else {                                                                 \
            ++g_fail;                                                            \
            std::cerr << "FAIL " << __FILE__ << ":" << __LINE__ << ": " #cond    \
                      << "\n";                                                   \
        }                                                                        \
    } while (0)

static bool has_diag_code(const std::vector<dendron::synth::RepairDiagnostic>& diags,
                          std::string_view code) {
    for (const auto& d : diags) {
        if (d.code == code) return true;
    }
    return false;
}
```
Include full runnable test functions for all 8 scenarios listed above, plus v3 tri-format round-trip assertions (JSON ↔ Lite3 ↔ S-expr exact `TelosModule` equality) in `tests/test_telos_ir.cpp`.

- [ ] **Step 2: Register `borrow_check.cpp` & `test_telos_borrow` in `CMakeLists.txt` and verify compilation fails**

Add `src/ir/borrow_check.cpp` to `telos_ir` and `add_executable(test_telos_borrow tests/test_telos_borrow.cpp)` + `add_test(NAME test_telos_borrow COMMAND test_telos_borrow)` to [CMakeLists.txt](file:///home/darkfell/dev/project_telos/CMakeLists.txt).
Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_borrow -j$(nproc)`
Expected: FAIL — `telos/borrow_check.hpp` not found.

- [ ] **Step 3: Implement recursive `TelosType`, v0.3 AST nodes, and `src/ir/ir.cpp`**

In [include/telos/ir.hpp](file:///home/darkfell/dev/project_telos/include/telos/ir.hpp):
- Add `Result` to `enum class TypeKind : uint8_t` (after `Enum`).
- Define `inline constexpr uint32_t kMaxTypeDepth = 16;`.
- Update `struct TelosType`:
  ```cpp
  struct TelosType {
      TypeKind kind = TypeKind::Void;
      std::string name;                    // Struct / Enum / Handle tag name
      std::unique_ptr<TelosType> elem;     // Slice<T>, Own<T>, Ref<T>, MutRef<T>, Result ok T
      std::unique_ptr<TelosType> err_type; // Result err E

      TelosType() = default;
      explicit TelosType(TypeKind k) : kind(k) {}
      TelosType(const TelosType& other);
      TelosType& operator=(const TelosType& other);
      TelosType(TelosType&& other) noexcept = default;
      TelosType& operator=(TelosType&& other) noexcept = default;
      ~TelosType() = default;

      bool operator==(const TelosType& other) const;

      static TelosType make_primitive(TypeKind k) { return TelosType{k}; }
      static TelosType make_struct(std::string n);
      static TelosType make_enum(std::string n);
      static TelosType make_result(TelosType ok_t, TelosType err_t);
      static TelosType make_slice(TelosType elem_t);
      static TelosType make_own(TelosType elem_t);
      static TelosType make_ref(TelosType elem_t);
      static TelosType make_mut_ref(TelosType elem_t);
      static TelosType make_handle(std::string tag);
  };
  ```
- Note: Keep `explicit` off `TelosType(TypeKind k)` OR keep `TelosType{TypeKind::I32}` aggregate-compatible? Because `TelosType` now has user-defined copy constructors, brace-init `TelosType{TypeKind::I32}` calls `TelosType(TypeKind k)` — so `TelosType(TypeKind k)` MUST be non-explicit or accept `TelosType{TypeKind::I32}` directly! Making `TelosType(TypeKind k) : kind(k) {}` matches all existing `TelosType{TypeKind::I32}` call sites with zero churn!
- Add `TaintRole { None, Source, Sink, Sanitizer }` and `TypestateOp { None, Open, Use, Close }` with defaults `None` on both `ExternFuncDecl` and `FuncDecl`.
- Add `FieldDecl`, `StructDecl`, `VariantDecl`, `EnumDecl`, plus `std::vector<StructDecl> structs{};` and `std::vector<EnumDecl> enums{};` on `TelosModule` and `upsert_structs`, `remove_struct_names`, `upsert_enums`, `remove_enum_names` on `TelosPatch`.
- Add the 10 new `Expr` variants (`StructInit`, `FieldGet`, `EnumInit`, `OkExpr`, `ErrExpr`, `SliceLen`, `SliceIndex`, `Borrow`, `BorrowMut`, `Deref`) + factories (`make_struct_init`, `make_field_get`, `make_enum_init`, `make_ok`, `make_err`, `make_slice_len`, `make_slice_index`, `make_borrow`, `make_borrow_mut`, `make_deref`).
- Add `MatchArm` and the 3 new `Stmt` variants (`FieldSet`, `DerefAssign`, `Match`) + factories (`make_field_set`, `make_deref_assign`, `make_match`).
- Change `std::string type_to_string(const TelosType& t);` (for primitives returns `"void"`, `"bool"`, `"i32"`, `"i64"`, `"u8"`, `"str_z"`; for compound types returns canonical string e.g. `"struct:Point"`, `"slice<i32>"`, `"result<i32,i32>"`, `"mut_ref<struct:Point>"`, `"handle<File>"`). Keep `string_to_type(std::string_view)` for primitive names.
- Add `uses_v3_features(const TelosModule& mod) noexcept`.

- [ ] **Step 4: Implement v0.3 JSON, Direct Lite3, and Canonical S-Expr codecs**

1. **JSON (`codec_lite3.cpp`)**:
   - `ir_version` accepts `1`, `2`, or `3`. When `uses_v3_features(mod)` is true, encode `ir_version = std::max(mod.ir_version, 3u)`; otherwise preserve exact v1/v2 output (`structs`, `enums`, `taint_role`, `typestate_op` omitted when empty/`None`).
   - Primitive `TelosType` encodes as a JSON string (`"i32"`, `"void"`, etc.) — 100% identical to v1/v2!
   - Compound `TelosType` encodes as a JSON object:
     - `Struct`: `{"kind":"struct","name":"Point"}`
     - `Enum`: `{"kind":"enum","name":"Status"}`
     - `Result`: `{"kind":"result","ok":<type>,"err":<type>}`
     - `Slice`: `{"kind":"slice","elem":<type>}`
     - `Own`: `{"kind":"own","elem":<type>}`
     - `Ref`: `{"kind":"ref","elem":<type>}`
     - `MutRef`: `{"kind":"mut_ref","elem":<type>}`
     - `Handle`: `{"kind":"handle","name":"File"}`
   - Enforce `type_depth <= kMaxTypeDepth` on decode!
   - Encode/decode all 10 new `Expr` kinds (`"struct_init"`, `"field_get"`, `"enum_init"`, `"ok"`, `"err"`, `"slice_len"`, `"slice_index"`, `"borrow"`, `"borrow_mut"`, `"deref"`) and 3 new `Stmt` kinds (`"field_set"`, `"deref_assign"`, `"match"`).
   - Encode/decode `structs`, `enums`, optional `taint_role` (`"source"|"sink"|"sanitizer"`), optional `typestate_op` (`"open"|"use"|"close"`), and `TelosPatch` fields `upsert_structs`, `remove_struct_names`, `upsert_enums`, `remove_enum_names`.
2. **Direct Lite3 (`codec_lite3.cpp`)**:
   - Mirror the exact same structure in direct `lite3cpp::Buffer` / `BufferView` with pre-hashed `HashedKey` constants and `Lite3DecodeCtx` node-budget & depth checks (`kMaxTypeDepth`, `kMaxIrDepth`).
   - Primitive `TelosType` stays `LITE3_TYPE_STRING`; compound `TelosType` is `LITE3_TYPE_OBJECT`.
3. **Canonical S-Expr (`codec_sexpr.cpp`)**:
   - Implement exact canonical forms from Spec §3.3:
     - Types: `(struct "Point")`, `(enum "Status")`, `(result i32 i32)`, `(slice i32)`, `(own (struct "Buf"))`, `(ref (struct "Point"))`, `(mut_ref (struct "Point"))`, `(handle "File")`
     - Decls: `(struct "Point" (field x i32) (field y i32))`, `(enum "Status" (variant Ok) (variant Fail i32))`
     - Roles on `extern`/`fn`: optional `(taint source|sink|sanitizer)`, `(typestate open|use|close)`
     - Exprs: `(struct_init "Point" ...)`, `(field <base> x)`, `(enum_init "Status" "Fail" <payload>?)`, `(ok <ok_t> <err_t> <val>)`, `(err <ok_t> <err_t> <val>)`, `(slice_len <s>)`, `(slice_index <s> <i>)`, `(borrow v)`, `(borrow_mut v)`, `(deref <e>)`
     - Stmts: `(field_set v f <val>)`, `(deref_set v <val>)`, `(match <scrutinee> (arm "Ok" v <stmts>...) (arm "Err" e <stmts>...))` (for unit variants, `(arm "None" <stmts>...)` — distinguish optional bind name by checking whether the token after `"Variant"` is an atom vs a statement list `(`!).
   - Update `sexpr_grammar_spec()` and `synth_profile.cpp` JSON Schema.

- [ ] **Step 5: Extend `TelosTypeChecker` (`src/ir/typecheck.cpp`) & implement `TelosBorrowChecker` (`include/telos/borrow_check.hpp`, `src/ir/borrow_check.cpp`)**

1. **`src/ir/typecheck.cpp`**:
   - Validate `structs` and `enums`: valid identifiers (`is_valid_identifier`), globally unique type names across `structs` and `enums`, unique field/variant names, no `Void` struct fields, no `Ref`/`MutRef` inside struct fields or enum/result payloads (`BorrowInAggregate`), and cycle detection (DFS 3-color) over value containment edges (`Struct -> field type`, `Enum -> variant payload`, `Result -> ok/err`, `Own -> elem`; note `Slice`/`Handle` do NOT create value-size cycles) emitting `RecursiveType`.
   - Forbid `Ref`/`MutRef` as function return type (`EscapingBorrow`).
   - Typecheck all 10 new `Expr` variants and 3 new `Stmt` variants:
     - `FieldGet`: supports `base` of type `Struct`, `Own<Struct>`, `Ref<Struct>`, or `MutRef<Struct>` (auto-deref field projection!).
     - `FieldSet`: `var_name` must have type `Struct`, `Own<Struct>`, or `MutRef<Struct>`; if `MutRef<Struct>` (mutating through borrowed pointer), require `EffectBits::WriteMem` in function effects (`MissingEffect`).
     - `Deref`: operand must be `Ref<T>` or `MutRef<T>`, returns `T`.
     - `DerefAssign`: `var_name` must be `MutRef<T>`, value must match `T`, requires `EffectBits::WriteMem`.
     - `SliceLen`: operand must be `Slice<T>`, returns `I64`.
     - `SliceIndex`: `slice` must be `Slice<T>`, `index` must be `I32` or `I64`, returns `T`.
     - `OkExpr`/`ErrExpr`: returns `Result<ok_type, err_type>`; validates value matches `ok_type` or `err_type`.
     - `EnumInit`: enum & variant must exist; payload presence must match `VariantDecl::payload`.
     - `Stmt::Match`: scrutinee must be `Enum` or `Result`; every variant of the enum (or both `"Ok"` and `"Err"` for `Result`) must appear in exactly one arm (`NonExhaustiveMatch` / `DuplicateMatchArm` / `UnknownVariant`); `bind_name` binds the payload type inside the arm's fresh scope (error if `bind_name` provided for a unit variant); `definite_return(Match)` is `true` iff every arm definitely returns.
   - Support `StructInit`/`FieldGet`/`SliceLen`/`SliceIndex`/`OkExpr`/`ErrExpr`/`EnumInit`/`Borrow`/`BorrowMut`/`Deref` cleanly in contracts (`requires`/`ensures`/`invariant`/`decreases`) when pure.
2. **`include/telos/borrow_check.hpp` & `src/ir/borrow_check.cpp`**:
   ```cpp
   #pragma once

   #include "telos/ir.hpp"
   #include "dendron/synth.hpp"

   #include <vector>

   namespace telos {

   struct BorrowCheckResult {
       bool ok = false;
       std::vector<dendron::synth::RepairDiagnostic> diagnostics;
   };

   [[nodiscard]] bool is_copy_type(const TelosType& t, const TelosModule& mod);

   class TelosBorrowChecker {
   public:
       [[nodiscard]] BorrowCheckResult check(const TelosModule& mod) const;
   };

   }  // namespace telos
   ```
   - `is_copy_type`: `true` for `Void`, `Bool`, `I32`, `I64`, `U8`, `StrZ`, `Slice`, `Ref`; `false` for `Own`, `MutRef`, `Handle`; recursively `true` for `Struct`/`Enum`/`Result` iff every field/payload is Copy (with visited set guard).
   - Lexical `MoveState { Owned, Moved, MaybeMoved }` per scoped variable:
     - `Expr::Var(x)`: if `x` is non-Copy, check `state == Owned` (else `UseAfterMove`), then transition `x` to `Moved`.
     - `Expr::Borrow(x)` / `Expr::BorrowMut(x)`: check `state == Owned` (else `UseAfterMove`); does NOT move `x`!
     - `Expr::Deref(e)`: if result type `T` is non-Copy, emit `MoveOutOfBorrow`.
     - `Expr::Call(callee, args)`: before evaluating arg moves, scan `args` for direct `Borrow(v)`, `BorrowMut(v)`, and direct `Var(v)` uses: if any variable `v` has `mut_borrows > 1`, OR (`mut_borrows >= 1 && (shared_borrows >= 1 || direct_uses >= 1)`), emit `BorrowConflict`!
     - `Stmt::Assign(x, val)`: evaluate `val` first, then restore `x` to `Owned`.
     - `Stmt::FieldSet(x, f, val)` / `Stmt::DerefAssign(x, val)`: check `x` is `Owned` (else `UseAfterMove`), evaluate `val`.
     - `Stmt::If` & `Stmt::Match`: clone state per branch/arm; for non-returning branches join states (`Owned + Owned -> Owned`, `Moved + Moved -> Moved`, else `MaybeMoved`).
     - `Stmt::While`: snapshot outer variables that are `Owned` before loop; check loop condition + body; if any outer non-Copy variable becomes `Moved` or `MaybeMoved` at the end of a non-returning loop body path, emit `UseAfterMoveInLoop`!
     - `FuncDecl` return type check: if `Ref` or `MutRef`, emit `EscapingBorrow`.

- [ ] **Step 6: Update `verifier.cpp`, `graph_lower.cpp`, `vc_prover.cpp`, `test_engine.cpp`, `llvm_codegen.cpp` for v3 switch/visit completeness, build & test**

Ensure `TelosVerifier::verify` calls `TelosBorrowChecker::check(mod)` right after `TelosTypeChecker::check(mod)` (Stage 1b) and `apply_and_verify_patch` applies `upsert_structs`/`remove_struct_names`/`upsert_enums`/`remove_enum_names`.
Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure
```
Expected: 7/7 CTest suites PASS (`test_telos_ir`, `test_telos_borrow`, `test_telos_verify`, `test_telos_vc`, `test_telos_llvm`, `test_telos_tests`, `test_telos_e2e`), 0 warnings.

- [ ] **Step 7: Commit Task 1**

```bash
git -C /home/darkfell/dev/project_telos add CMakeLists.txt include/telos/ir.hpp include/telos/borrow_check.hpp src/ir/ src/verify/ src/codegen/llvm_codegen.cpp tests/test_telos_ir.cpp tests/test_telos_borrow.cpp
git -C /home/darkfell/dev/project_telos commit -m "feat(telos): additive TelosIR v0.3 algebraic types, bijective codecs, typecheck & lexical borrow checker"
```

---

### Task 2: Z3 Aggregate & `slice<T>` Bounds VCs + `insight_analysis` IFDS Taint & IDE Typestate

**Files:**
- Modify: `include/telos/verifier.hpp:18-45` (add `strict_taint`, `strict_typestate`, `require_zero_spec_ambiguity` on `TelosVerifyOptions`; `taint_violations`, `typestate_violations`, `slice_bounds_proved` on `TelosVerificationReport`)
- Modify: `include/telos/vc_prover.hpp` (add `size_t slice_bounds_proved = 0;` and `bool overflow_proved = false;` on `VcProofSummary`)
- Modify: `src/verify/vc_prover.cpp` (flattened `Struct` symbolic values, `{tag, payload}` `Enum`/`Result` + `Match`, `{len: bv64 >= 0, data: Array<bv64, elem>}` `Slice<T>` with `SliceOutOfBounds` VC + concrete `witness_json`, `Borrow`/`Deref`/`FieldSet`/`DerefAssign`)
- Modify: `src/verify/graph_lower.cpp` (lower `Stmt::Match`, `FieldSet`, `DerefAssign`, all v3 exprs; emit `is_call_site`, `callee_name`, `lhs_var`, `return_var`, `PARAM_BINDING` on call `BasicBlock`s including borrowed vars, `is_source`/`is_sink`/`is_sanitizer`/`is_open`/`is_close`/`is_use` attributes; suppress direct `arg -> lhs` `DFG` edge on `Sanitizer` calls)
- Modify: `src/verify/verifier.cpp` (wire `insight::TaintAnalysisProblem` + `IFDSSolver<TaintFact>` and `insight::TypestateProblem` + `IDESolver<TypestateFact, ResourceState>` into Stage 3b; map `TaintVulnerability` → `TaintViolation`, `TypestateViolation` → `TypestateViolation`; propagate `taint_violations`, `typestate_violations`, `slice_bounds_proved`, `overflow_proved`)
- Modify: `src/cli/cli_common.cpp` (serialize `taint_violations`, `typestate_violations`, `slice_bounds_proved` in `report_to_json`)
- Modify: `CMakeLists.txt` (add `test_telos_security` CTest executable)
- Create: `tests/test_telos_security.cpp`

**Interfaces:**
- Consumes: `TelosIR` v0.3, `TelosBorrowChecker`, `src/verify/z3_common.hpp`, `insight::TaintAnalysisProblem`, `insight::IFDSSolver<insight::TaintFact>`, `insight::TypestateProblem`, `insight::IDESolver<insight::TypestateFact, insight::ResourceState>`.
- Produces:
  - Verified `SliceOutOfBounds`, `TaintViolation`, `TypestateViolation` enforcement inside `TelosVerifier::verify`.
  - `TelosVerificationReport::{taint_violations, typestate_violations, slice_bounds_proved, overflow_proved}` available to `TelosLlvmBackend` (Task 3) via `verified.report()`.

- [ ] **Step 1: Write failing tests in `tests/test_telos_security.cpp`**

Create [tests/test_telos_security.cpp](file:///home/darkfell/dev/project_telos/tests/test_telos_security.cpp) testing:
1. **Valid slice sum loop**: `sum_slice(s: slice<i32>) -> i64` with `while (i < slice_len(s))` + invariant `0 <= i && i <= slice_len(s)` + decreases `slice_len(s) - i` → `TelosVerifier::verify` succeeds with `report.slice_bounds_proved >= 1`!
2. **Off-by-one slice bounds bug**: `while (i <= slice_len(s))` indexing `slice_index(s, i)` → `TelosVerifier::verify` FAILS with `code == "SliceOutOfBounds"` and non-empty `witness_json` containing concrete offending `i` and `s_len`!
3. **Negative index slice bug**: `slice_index(s, idx)` without `requires idx >= 0 && idx < slice_len(s)` → FAILS with `SliceOutOfBounds` + witness!
4. **Struct + Enum/Result contract proofs**:
   - `make_point(x, y) -> Point` with `ensures (field result x) == x && (field result y) == y` → PASSES!
   - `safe_div_result(a: i32, b: i32) -> result<i32, i32>` returning `Ok(a / b)` when `b != 0` (and `a != INT32_MIN || b != -1`), else `Err(-1)`, plus caller `unwrap_or_zero(res)` using `Stmt::Match` → PASSES!
   - Buggy `unwrap_bad` missing check or violating `ensures` on `Err` arm → FAILS with `PostconditionFailed`!
5. **IFDS Taint (`insight::TaintAnalysisProblem`)**:
   - `read_untrusted() [TaintRole::Source]` → `exec_sql(raw) [TaintRole::Sink]` → FAILS with `code == "TaintViolation"` and `report.taint_violations >= 1`!
   - `read_untrusted()` → `let copy = raw;` → `exec_sql(copy)` (multi-hop DFG) → FAILS with `TaintViolation`!
   - `read_untrusted()` → `let clean = sanitize_sql(raw) [TaintRole::Sanitizer];` → `exec_sql(clean)` → PASSES (`report.taint_violations == 0`)!
   - With `strict_taint = false` → succeeds while still reporting `report.taint_violations >= 1`!
6. **IDE Typestate (`insight::TypestateProblem`)**:
   - `open_file() [Open]` → `read_file(borrow f) [Use]` → `close_file(f) [Close]` → PASSES (`report.typestate_violations == 0`)!
   - `ResourceLeak`: `open_file()` without calling `close_file()` on exit (including early-return branch!) → FAILS with `code == "TypestateViolation"` mentioning `ResourceLeak`!
   - `UseAfterClose` (on Copy `i32` fd): `open_fd() -> close_fd(fd) -> read_fd(fd)` → FAILS with `TypestateViolation` (`UseAfterClose`)!
   - `DoubleClose` (on Copy `i32` fd): `open_fd() -> close_fd(fd) -> close_fd(fd)` → FAILS with `TypestateViolation` (`DoubleClose`)!

- [ ] **Step 2: Register `test_telos_security` in `CMakeLists.txt` and verify compilation fails**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_security -j$(nproc)`
Expected: FAIL — `strict_taint`, `taint_violations`, `slice_bounds_proved` do not exist yet.

- [ ] **Step 3: Extend `TelosVcProver` (`src/verify/vc_prover.cpp`) with Aggregates, `Match`, and `Slice<T>` Bounds VCs**

Design `SymVal` inside `src/verify/vc_prover.cpp`:
```cpp
struct SymVal {
    TelosType type{};
    // Scalar (Bool, I32, I64, U8) or Handle/StrZ opaque bv64:
    std::optional<z3::expr> scalar;
    // Struct: flattened field_name -> SymVal
    std::map<std::string, SymVal> fields;
    // Enum / Result: tag (bv32) + variant_idx -> payload SymVal
    std::optional<z3::expr> tag;
    std::map<int32_t, SymVal> payloads;
    // Slice<T>: len (bv64, assumed >= 0) + data (Array<bv64, elem_sort>)
    std::optional<z3::expr> slice_len;
    std::optional<z3::expr> slice_data;
};
```
Key rules:
- `make_fresh_symval(ctx, prefix, type, mod, assumptions)`:
  - Scalar: `z3_scalar_const`.
  - `Own<T>` / `Ref<T>` / `MutRef<T>`: delegates to `T` (aliasing already excluded by `TelosBorrowChecker`!).
  - `Handle` / `StrZ`: `ctx.bv_const(prefix, 64)`.
  - `Struct`: recursively creates fresh `SymVal` for each `FieldDecl` named `prefix + "_" + field.name`.
  - `Enum` / `Result`: creates `tag = ctx.bv_const(prefix + "_tag", 32)` with assumption `0 <= tag < num_variants` (for `Result`: `0 <= tag && tag <= 1`), plus fresh payload `SymVal` per payload variant.
  - `Slice<T>`: creates `slice_len = ctx.bv_const(prefix + "_len", 64)` with assumption `z3::sge(slice_len, 0)`, and if element `T` has a scalar Z3 sort, creates `slice_data = ctx.constant((prefix + "_data").c_str(), ctx.array_sort(ctx.bv_sort(64), elem_sort))` (if `T` is a struct, represents `slice_data` per field array or fresh scalar fallback).
- `ite_symval(cond, a, b)`: recursively applies `z3::ite(cond, ...)` to `scalar`, `fields`, `tag`, `payloads`, `slice_len`, `slice_data` so `If` and `Match` merges work identically for all types!
- `SliceIndex(s, idx)`:
  - Convert `idx` to `bv64` (`z3::sext(idx, 32)` if `I32`, direct if `I64`).
  - Prove VC: `path_cond => (z3::sge(idx_64, 0) && z3::slt(idx_64, s.slice_len))`!
  - On SAT (counterexample), emit `make_formal_diag("SliceOutOfBounds", path, ..., witness_json)` where `witness_json` evaluates all scalar params + `<slice>_len` + offending index!
  - On UNSAT (proved), increment `summary.slice_bounds_proved` and return `z3::select(*s.slice_data, idx_64)` (or fresh `SymVal` if non-scalar element).
- `Stmt::Match(scrutinee, arms)`:
  - Evaluate `scrutinee` → `sv`.
  - For each arm `k` matching variant discriminant `v_idx`: fork env with `arm_pc = path_cond && (*sv.tag == ctx.bv_val(v_idx, 32))`; if `arm.bind_name` is set, bind it to `sv.payloads[v_idx]` in a fresh inner scope; symbolically execute `arm.body`; fold non-returning arm fallthrough states with `ite_symval`.
- `Stmt::FieldSet(var, field, val)` and `Stmt::DerefAssign(var, val)`: update `env[var].fields[field]` or `env[var]` directly, and include `FieldSet`/`DerefAssign` targets in `collect_modified_outer_vars` for `While` havoc!
- Record `summary.overflow_proved = (opts.check_overflow && summary.checks_failed == 0 && !any_overflow_unknown)` so `TelosLlvmBackend` knows when `add/sub/mul nsw` is mathematically justified!

- [ ] **Step 4: Extend `GraphLowerer` (`src/verify/graph_lower.cpp`) & wire IFDS Taint + IDE Typestate into `TelosVerifier::verify` (`src/verify/verifier.cpp`)**

1. In [src/verify/graph_lower.cpp](file:///home/darkfell/dev/project_telos/src/verify/graph_lower.cpp):
   - Store lookup maps `callee_taint_role_[id]`, `callee_typestate_op_[id]`, `callee_name_[id]` in `pass1_create_symbols()` and set `telos.taint_role` / `telos.typestate_op` on function symbol nodes.
   - Helper `extract_arg_var_name(const Expr& arg)`: returns `v->name` for `Expr::Var`, `Expr::Borrow`, `Expr::BorrowMut`, or recursively through `Expr::Deref` / `Expr::FieldGet` when the base is a variable.
   - In `collect_expr_deps` for `Expr::Call`:
     - Set on `bb` (`ControlKind::BasicBlock`):
       - `is_call_site = "true"`, `callee_name = callee_name`
       - If `taint_role == Source` → `is_source = "true"`
       - If `taint_role == Sink` → `is_sink = "true"`
       - If `taint_role == Sanitizer` → `is_sanitizer = "true"`
       - If `typestate_op == Open` → `is_open = "true"`
       - If `typestate_op == Use` → `is_use = "true"`
       - If `typestate_op == Close` → `is_close = "true"`
     - For each arg `k`: if `arg_var_id` resolves via `extract_arg_var_name(node.args[k])`, add `EdgeKind::PARAM_BINDING` from `bb -> arg_var_id` with `arg_index = std::to_string(k)` (in addition to `cs_node -> arg_var_id`), and for the first arg also set `arg_var = std::to_string(arg_var_id)` on `bb` when `typestate_op` is `Use`/`Close` or name matches typestate patterns!
     - Return/track whether `expr` is a direct `Sanitizer` call so `Stmt::Let` / `Stmt::Assign` does NOT add raw `arg_var_id -> dest_var_id` `DFG` edges across a sanitizer!
   - In `Stmt::Let` / `Stmt::Assign`: if `node.init` / `node.value` is a `Call`, set `lhs_var = std::to_string(var_id)` on `read_bb` (where the call lives)!
   - In `Stmt::Return`: if returning a variable `v`, set `return_var = std::to_string(v_id)` on `fn_exit` and add `RET_FLOW(fn_exit -> v_id)` so interprocedural taint/typestate return flow works!
   - Lower `Stmt::Match`, `Stmt::FieldSet`, `Stmt::DerefAssign`, and all v3 `Expr` variants (`StructInit`, `FieldGet`, `EnumInit`, `OkExpr`, `ErrExpr`, `SliceLen`, `SliceIndex`, `Borrow`, `BorrowMut`, `Deref`).
2. In [src/verify/verifier.cpp](file:///home/darkfell/dev/project_telos/src/verify/verifier.cpp):
   - Add `#include "insight/analysis/taint_analysis.hpp"` and `#include "insight/analysis/typestate_analysis.hpp"`.
   - Build `insight::TaintAnalysisConfig` starting from `insight::default_taint_config()` and appending every `extern`/`function` name with `TaintRole::Source`/`Sink`/`Sanitizer`. Run:
     ```cpp
     insight::TaintAnalysisProblem taint_problem(lowered.graph, icfg, std::move(taint_cfg));
     insight::IFDSSolver<insight::TaintFact> taint_solver(lowered.graph, icfg, taint_problem);
     taint_solver.solve();
     const auto taint_vulns = taint_problem.collect_vulnerabilities(taint_solver);
     ```
     Map each `TaintVulnerability` to `RepairDiagnostic(stage=Validate, code="TaintViolation", json_path)` and increment `report.taint_violations`. Fail verification when `opts.strict_taint && !taint_vulns.empty()`.
   - Build `insight::TypestateConfig` starting from defaults and appending every `extern`/`function` name with `TypestateOp::Open`/`Use`/`Close`. Run:
     ```cpp
     insight::TypestateProblem ts_problem(lowered.graph, icfg, std::move(ts_cfg));
     insight::IDESolver<insight::TypestateFact, insight::ResourceState> ts_solver(lowered.graph, icfg, ts_problem);
     ts_solver.solve();
     const auto ts_violations = ts_problem.collect_violations(ts_solver);
     ```
     Map each `TypestateViolation` to `RepairDiagnostic(stage=Validate, code="TypestateViolation", json_path, message = v.violation_type + " on resource '" + v.resource_name + "'")` and increment `report.typestate_violations`. Fail verification when `opts.strict_typestate && !ts_violations.empty()`.

- [ ] **Step 5: Build and run all 8 CTest suites**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure
```
Expected: 8/8 CTest suites PASS (`test_telos_security` passes all slice-bounds, aggregate, IFDS taint, and IDE typestate tests; all M1/M2 suites pass with 0 warnings).

- [ ] **Step 6: Commit Task 2**

```bash
git -C /home/darkfell/dev/project_telos add CMakeLists.txt include/telos/verifier.hpp include/telos/vc_prover.hpp src/verify/ src/cli/cli_common.cpp tests/test_telos_security.cpp
git -C /home/darkfell/dev/project_telos commit -m "feat(telos): Z3 aggregate/slice-bounds VCs and insight_analysis IFDS taint + IDE typestate"
```

---

### Task 3: Proof-Powered LLVM 18.1.3 Lowering (`Struct`, Tagged-Union `Enum`/`Result`, `{ptr, i64}` `Slice<T>`, `noalias`/`nsw`/`inbounds`/`willreturn`, `-O3`/`--cpu`, C ABI `.h` Parity)

**Files:**
- Modify: `include/telos/llvm_codegen.hpp:14-25` (extend `enum class OptLevel : uint8_t { O0, O2, O3 };`)
- Modify: `src/codegen/llvm_codegen.cpp` (full aggregate/enum/result/slice/borrow/handle lowering, proof-powered LLVM IR attributes, entry-block `alloca` hoisting, `OptLevel::O3`, full C ABI `.h` header emission)
- Modify: `tests/test_telos_llvm.cpp` (verify LLVM IR proof attributes `noalias nonnull`, `readonly nonnull`, `nsw`, `getelementptr inbounds`, `willreturn`, `-O3`, C ABI `.h` emission, native AOT C-harness parity for `sum_slice`, `make_point`, `translate_point`, `safe_div_result` compiled against `clang-18 -O2`, AND Milestone 1 3-Layer `Hello, World!` bit-for-bit parity gate!)

**Interfaces:**
- Consumes: `const VerifiedTelosModule&` (`module()`, `report().overflow_proved`, `report().slice_bounds_proved`).
- Produces:
  - Proof-optimized LLVM IR & native ELF `.o` for all `TelosIR` v0.1/v0.2/v0.3 constructs (`O0`, `O2`, `O3`, custom `--cpu`).
  - Complete C ABI `.h` header via `TelosLlvmBackend::emit_c_header(verified)`.

- [ ] **Step 1: Add failing tests to `tests/test_telos_llvm.cpp`**

Add 4 new test functions to [tests/test_telos_llvm.cpp](file:///home/darkfell/dev/project_telos/tests/test_telos_llvm.cpp):
1. `test_proof_powered_ir_attributes()`:
   - Build a module with:
     - Pure overflow-free function `add_safe(a: i32, b: i32) -> i32` (`requires -1000 <= a && a <= 1000 && -1000 <= b && b <= 1000`) → emit `-O0` IR and assert IR contains `add nsw i32` and function attributes `memory(none)` (or `readnone`), `willreturn`, `nounwind`!
     - `translate_point(p: mut_ref<Point>, dx: i32)` + `read_point_x(p: ref<Point>) -> i32` → assert `-O0` IR parameter has `noalias` and `nonnull` on `mut_ref<Point>` and `readonly` + `nonnull` on `ref<Point>`!
     - `sum_slice(s: slice<i32>) -> i64` → assert IR contains `getelementptr inbounds` and zero bounds-panic/trap calls!
     - Verify `OptLevel::O3` emits valid IR and object file cleanly.
2. `test_c_abi_header_v3_types()`:
   - Verify `emit_c_header(verified)` emits valid C99/C++ header with `typedef struct { int32_t x; int32_t y; } Point;`, `typedef struct { const int32_t* data; int64_t len; } telos_slice_i32;`, tagged-union `typedef` for `result<i32, i32>` and custom `EnumDecl`, `const Point*` / `Point*` prototypes, and `typedef void* File;`.
3. `test_native_aot_v3_c_harness_parity()`:
   - Compile a Telos v3 library module (`sum_slice`, `make_point`, `translate_point`, `safe_div_result`) with `TelosLlvmBackend::emit_object(..., O2)` + `emit_c_header(...)`.
   - Write a small C test harness `#include "v3_lib.h"` that calls all 4 functions on edge cases (empty slice, 5-element slice `{10, 20, 30, 40, 50}` -> `150`, `Point{3, 4}` translated by `(+7, -2)` -> `{10, 2}`, `safe_div_result(20, 4)` -> `Ok(5)`, `safe_div_result(20, 0)` -> `Err(-1)`).
   - Compile and link the C harness + Telos `.o` with `cc -Wall -Wextra -Werror` and also compile an identical pure-C reference with `clang-18 -O2`, run both binaries, and assert exit code `0` and 100% identical stdout!
4. Confirm existing `test_three_layer_clang18_bit_for_bit_parity()` remains enabled and untouched!

- [ ] **Step 2: Run build to confirm `OptLevel::O3` and v3 codegen tests fail**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_llvm -j$(nproc)`
Expected: FAIL — `OptLevel::O3` not defined.

- [ ] **Step 3: Implement Proof-Powered LLVM 18 Lowering & C ABI Header Emission in `src/codegen/llvm_codegen.cpp`**

Key implementation details in [src/codegen/llvm_codegen.cpp](file:///home/darkfell/dev/project_telos/src/codegen/llvm_codegen.cpp):
1. **OptLevel::O3**: Map `OptLevel::O3` → `llvm::OptimizationLevel::O3` in `PassBuilder::buildPerModuleDefaultPipeline`.
2. **Type Lowering (`llvm_type(const TelosType&)`)**:
   - `Struct(name)` → cached named `llvm::StructType::create(ctx, field_llvm_types, "struct." + name)` (topologically ordered so nested structs resolve cleanly).
   - `Enum(name)` / `Result<T, E>` → tagged union `{ i32, [max_payload_bytes x i8] }` where `max_payload_bytes = std::max<uint64_t>(1, max_variant_store_size)` (computed via `module.getDataLayout().getTypeAllocSize(...)`), aligned via `max_align` if needed (use `llvm::ArrayType::get(i64, ...)` or payload-aligned integer array matching C union alignment so `offsetof(payload)` matches the C header's `union { ... } payload;` identically!).
     - **CRITICAL C ABI ALIGNMENT RULE**: For `Enum`/`Result`, compute `max_align` across all variant payload types (`dl.getABITypeAlign(ty).value()`, e.g., 4 for `i32`, 8 for `i64`/`ptr`/`slice`). Use `[N x i64]` when `max_align == 8`, `[N x i32]` when `max_align == 4`, `[N x i8]` when `max_align == 1`, so LLVM's struct layout of `{ i32 tag, <aligned payload> }` matches C's `struct { int32_t tag; union { ... } payload; }` **byte-for-byte** on x86-64 System V ABI!
   - `Slice<T>` → cached `llvm::StructType` `{ ptr, i64 }` (exact 16-byte System V struct matching `typedef struct { const T* data; int64_t len; }`).
   - `Own<T>` → `llvm_type(T)` (zero-overhead move).
   - `Ref<T>` / `MutRef<T>` / `Handle<Tag>` → `llvm::PointerType::getUnqual(ctx)`.
3. **Entry-Block `alloca` Hoisting**:
   - Helper `create_entry_alloca(llvm::Function* fn, llvm::Type* ty, const std::string& name)` that inserts an `AllocaInst` at the start of `fn->getEntryBlock()` (using a temporary `IRBuilder<> tmp(&fn->getEntryBlock(), fn->getEntryBlock().begin())`). Use this for ALL `Let`, `StructInit`, `EnumInit`/`Ok`/`Err`, and `Match` temporaries!
4. **Proof-Derived LLVM Attributes**:
   - On `FuncDecl` parameters:
     - `MutRef<T>` → `arg->addAttr(llvm::Attribute::NoAlias); arg->addAttr(llvm::Attribute::NonNull);`
     - `Ref<T>` → `arg->addAttr(llvm::Attribute::ReadOnly); arg->addAttr(llvm::Attribute::NonNull);`
   - On `FuncDecl` itself:
     - Always `nounwind` (Telos has no exceptions).
     - When `fn.effects == EffectBits::Pure` and `!fn_contains_unproved_loop(fn)` (i.e. loop-free OR `verified.report().loops_proved > 0` with `vc_checks_failed == 0`): add `fn->setDoesNotAccessMemory()` (`memory(none)`) AND `fn->addFnAttr(llvm::Attribute::WillReturn)`!
     - **NOTE for M1 bit-for-bit parity**: `main` in Hello World has `EffectBits::Io` (NOT `Pure`) and no `add/sub/mul` — verify M1 Hello World IR & ELF remain 100% byte-for-byte identical!
   - On integer `Add`, `Sub`, `Mul`:
     - When `verified.report().overflow_proved` is true (Z3 proved no signed overflow), pass `/*HasNUW=*/false, /*HasNSW=*/true` (`builder.CreateNSWAdd` / `CreateNSWSub` / `CreateNSWMul`)!
   - On `SliceIndex(s, idx)`:
     - Extract `data_ptr = builder.CreateExtractValue(slice_val, 0)` (or load from alloca).
     - Sign-extend `i32` index to `i64` if needed (`CreateSExt`).
     - Compute element pointer with `builder.CreateInBoundsGEP(elem_llvm_ty, data_ptr, idx64, "slice_elem_ptr")` and `builder.CreateLoad(elem_llvm_ty, elem_ptr)` — ZERO runtime bounds branch!
   - On `Stmt::Match(scrutinee, arms)`:
     - Store scrutinee in an entry-block `alloca`, load `i32 tag` from struct field 0, emit `llvm::SwitchInst` jumping to each arm's basic block (first arm as default so `SwitchInst` has no unreachable trap when exhaustive!), load payload via bitcast/GEP on field 1 into arm's `bind_name` entry alloca, and branch non-terminated arms to `merge_bb`!
5. **C ABI Header (`emit_c_header`)**:
   - Emit `#include <stdbool.h>`, `#include <stdint.h>`, `#include <stddef.h>`.
   - Collect all referenced `Handle<Tag>` names → `typedef void* <Tag>;`.
   - Emit `StructDecl`s in topological order: `typedef struct { <fields> } <Name>;`.
   - Emit `EnumDecl`s: `enum <Name>_Tag { <Name>_<V0> = 0, ... }; typedef struct { int32_t tag; union { <payload fields> } payload; } <Name>;`.
   - Collect all referenced `Result<T, E>` instantiations → deterministic C name `telos_result_<mangled_T>_<mangled_E>` with `int32_t tag; union { <T> ok; <E> err; } payload;`.
   - Collect all referenced `Slice<T>` instantiations → `typedef struct { const <T>* data; int64_t len; } telos_slice_<mangled_T>;`.
   - Map `Ref<T>` → `const <T>*`, `MutRef<T>` → `<T>*`, `Own<T>` → `<T>`.

- [ ] **Step 4: Build and run all 8 CTest suites (including 3-Layer Clang-18 parity & v3 C harness parity)**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure
```
Expected: 8/8 CTest suites PASS, 0 warnings, BOTH M1 3-Layer `Hello, World!` bit-for-bit parity AND M3 v3 C harness parity pass 100%!

- [ ] **Step 5: Commit Task 3**

```bash
git -C /home/darkfell/dev/project_telos add include/telos/llvm_codegen.hpp src/codegen/llvm_codegen.cpp tests/test_telos_llvm.cpp
git -C /home/darkfell/dev/project_telos commit -m "feat(telos): proof-powered LLVM 18 lowering for v0.3 types, slices, noalias/nsw/inbounds, -O3 & C ABI headers"
```

---

### Task 4: Semantic AST Mutation Engine & `SpecAmbiguity` Escalation

**Files:**
- Create: `include/telos/mutator.hpp`
- Create: `src/verify/mutator.cpp` (in `telos_verify`, zero LLVM: deterministic AST mutant generation capped at `kMaxMutantsPerFn = 32`, Z3 equivalent-mutant filter, Contract Kill via `TelosVerifier::verify`, Z3 distinguishing-input synthesis `SAT(requires && orig_ret != mut_ret)`)
- Modify: `include/telos/llvm_codegen.hpp` (add `TelosLlvmBackend::audit_mutations_jit(const VerifiedTelosModule& verified, const MutationAuditOptions& opts = {}, const CodegenOptions& cg_opts = {})`)
- Modify: `src/codegen/llvm_codegen.cpp` (implement `audit_mutations_jit`: run Stage A `TelosMutator::prepare_mutants`, then for each contract-surviving verified mutant run `run_tests_jit(mutant_verified)` for Test Kill → `ContractWeakness` vs `SpecAmbiguity`, and evaluate both `orig_verified` and `mutant_verified` on the Z3 distinguishing input via ORC `LLJIT` wrapper thunk to capture `orig_output` vs `mutant_output`!)
- Modify: `CMakeLists.txt` (add `src/verify/mutator.cpp` to `telos_verify`, add `test_telos_mutation` CTest executable)
- Create: `tests/test_telos_mutation.cpp`

**Interfaces:**
- Consumes: `TelosVerifier::verify`, `VerifiedTelosModule`, `src/verify/z3_common.hpp`, `TelosLlvmBackend::run_tests_jit`, ORC `LLJIT` thunk emitter.
- Produces:
  - `kMaxMutantsPerFn = 32`
  - `MutationStatus { Equivalent, KilledByContract, KilledByTest, Survived }`
  - `MutationAuditOptions { std::string fn_filter; size_t max_mutants_per_fn = kMaxMutantsPerFn; unsigned smt_timeout_ms = 5000; bool fail_on_ambiguity = false; }`
  - `ContractWeaknessRecord`, `SpecAmbiguityRecord` (with `mutant_id`, `function_id`, `json_path`, `operator_name`, `original_sexpr`, `mutated_sexpr`, `distinguishing_args_json`, `orig_output`, `mutant_output`), `MutationAuditReport`.
  - `TelosMutator::analyze_static(const TelosModule& mod, const MutationAuditOptions& opts = {})` (in `telos_verify`, zero LLVM).
  - `TelosLlvmBackend::audit_mutations_jit(const VerifiedTelosModule& verified, const MutationAuditOptions& opts = {}, const CodegenOptions& cg_opts = {})` (in `telos_llvm`).

- [ ] **Step 1: Write failing tests in `tests/test_telos_mutation.cpp`**

Create [tests/test_telos_mutation.cpp](file:///home/darkfell/dev/project_telos/tests/test_telos_mutation.cpp) covering the exact 3-step `SpecAmbiguity` escalation lifecycle:
1. **Weak `abs_i32` (only `ensures result >= 0`, only positive test `abs_i32(5) == 5`)**:
   - `TelosLlvmBackend::audit_mutations_jit(verified)` produces `survived_ambiguities >= 1`, `spec_ambiguities` non-empty, `diagnostics` contains `code == "SpecAmbiguity"` with non-empty `witness_json`, AND for at least one ambiguity record: `distinguishing_args_json` contains negative `x`, `orig_output != mutant_output` (e.g., `orig_output == "5"` vs `mutant_output == "0"` or `"-5"`)!
2. **Test-killed `abs_i32` (weak `ensures result >= 0`, WITH negative test `abs_i32(-5) == 5`)**:
   - Adding the negative test kills the surviving mutant via `KilledByTest` → `killed_by_test >= 1`, `contract_weaknesses` non-empty, `survived_ambiguities == 0`!
3. **Contract-tight `abs_i32` (`requires x > INT32_MIN`, `ensures (x < 0 && result == -x) || (x >= 0 && result == x)`)**:
   - `audit_mutations_jit` kills 100% of non-equivalent mutants by Z3 contract: `survived_ambiguities == 0`, `killed_by_test == 0`, `killed_by_contract >= 1`, `mutation_score_pct == 100.0`!
4. **Equivalent mutant filtering**:
   - Function `id_plus_zero(x: i32)` with `if (x >= 0) return x; else return x;` or `x + 0` vs `x - 0`: Z3 classifies `Add -> Sub` on `0` as `Equivalent` (`equivalent_mutants >= 1`), NOT as `SpecAmbiguity`!
5. **Bounded `max_mutants_per_fn`**:
   - Respects `opts.max_mutants_per_fn = 4` cleanly (`total_mutants <= 4`).

- [ ] **Step 2: Register `mutator.cpp` & `test_telos_mutation` in `CMakeLists.txt` and verify build fails**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_mutation -j$(nproc)`
Expected: FAIL — `telos/mutator.hpp` not found.

- [ ] **Step 3: Implement `include/telos/mutator.hpp` and `src/verify/mutator.cpp`**

In [include/telos/mutator.hpp](file:///home/darkfell/dev/project_telos/include/telos/mutator.hpp):
```cpp
#pragma once

#include "telos/ir.hpp"
#include "telos/verifier.hpp"

#include "dendron/synth.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <vector>

namespace telos {

inline constexpr size_t kMaxMutantsPerFn = 32;

enum class MutationStatus : uint8_t {
    Equivalent,
    KilledByContract,
    KilledByTest,
    Survived,
};

struct MutationAuditOptions {
    std::string fn_filter;
    size_t max_mutants_per_fn = kMaxMutantsPerFn;
    unsigned smt_timeout_ms = 5000;
    bool fail_on_ambiguity = false;
};

struct ContractWeaknessRecord {
    std::string mutant_id;
    std::string function_id;
    std::string json_path;
    std::string operator_name;
    std::string original_sexpr;
    std::string mutated_sexpr;
    std::string killed_by_test_id;
};

struct SpecAmbiguityRecord {
    std::string mutant_id;
    std::string function_id;
    std::string json_path;
    std::string operator_name;
    std::string original_sexpr;
    std::string mutated_sexpr;
    std::string distinguishing_args_json;
    std::string orig_output;
    std::string mutant_output;
};

struct MutationAuditReport {
    bool ok = true;
    size_t total_mutants = 0;
    size_t equivalent_mutants = 0;
    size_t killed_by_contract = 0;
    size_t killed_by_test = 0;
    size_t survived_ambiguities = 0;
    double mutation_score_pct = 100.0;
    std::vector<ContractWeaknessRecord> contract_weaknesses;
    std::vector<SpecAmbiguityRecord> spec_ambiguities;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

// Internal handoff from telos_verify Stage A to telos_llvm Stage B (keeps telos_verify zero-LLVM!).
struct SurvivingMutantCandidate {
    std::string mutant_id;
    std::string function_id;
    std::string json_path;
    std::string operator_name;
    std::string original_sexpr;
    std::string mutated_sexpr;
    std::vector<Expr> distinguishing_args;
    std::string distinguishing_args_json;
    std::optional<VerifiedTelosModule> verified_mutant;
};

struct StaticMutationStageResult {
    MutationAuditReport partial_report;
    std::vector<SurvivingMutantCandidate> contract_survivors;
};

class TelosMutator {
public:
    [[nodiscard]] static StaticMutationStageResult analyze_static(
        const TelosModule& mod,
        const MutationAuditOptions& opts = {});
};

}  // namespace telos
```

Implementation details in [src/verify/mutator.cpp](file:///home/darkfell/dev/project_telos/src/verify/mutator.cpp):
- **Deterministic single-site AST walker** over each target `FuncDecl::body` (skipping `extern`s; filtering by `opts.fn_filter` if non-empty):
  1. Relational flips (`BinaryOp`: `Lt↔Lte`, `Gt↔Gte`, `Eq↔Neq`)
  2. Arithmetic swaps (`BinaryOp`: `Add↔Sub`, `Mul→Add`)
  3. Logical swaps (`BinaryOp`: `And↔Or`; `UnaryOp::Not(e) → e`)
  4. Constant boundary nudges (`LitI32(c)`: if `c != 0` → `0`, else → `1`; `LitI64(c)`: if `c != 0` → `0`, else → `1`)
  5. Return boundary substitution: `Stmt::Return(expr)` where `expr` is not already `LitI32(0)`/`LitI64(0)`/`LitBool(false)` and function returns `I32`/`I64`/`Bool` → `Return(0)` / `Return(0LL)` / `Return(false)`
  6. Stop once `mutants_for_fn.size() >= opts.max_mutants_per_fn`.
- **Canonical expression/statement S-expr snippet** for `original_sexpr` and `mutated_sexpr`.
- **Z3 Equivalence & Distinguishing-Input Oracle**:
  - For functions with scalar params (`Bool`/`I32`/`I64`/`U8`) and scalar return type and no `While` loops (or with bounded symbolic eval):
    - Symbolically evaluate `orig_fn(params)` → `orig_ret` and `mut_fn(params)` → `mut_ret` under `fn.requires_exprs` (reusing `z3_common.hpp` helpers, with signed-overflow & div0 safety assumptions matching the function's valid domain!).
    - Query `solver.check()` for `requires && orig_ret != mut_ret`:
      - `z3::unsat` → mark `Equivalent`, increment `partial_report.equivalent_mutants`, skip!
      - `z3::sat` → extract concrete `distinguishing_args` (`std::vector<Expr>`) and `distinguishing_args_json` (`{"param": val, ...}`) from `solver.get_model()`!
- **Contract Kill check**:
  - Run `TelosVerifier::verify(mutant_mod, {.strict_dead_branches = false, .strict_dead_code = false, .smt_timeout_ms = opts.smt_timeout_ms, .verify_contracts = true, .strict_overflow_checks = true, .strict_tautological_ensures = false})`.
  - If `!ver.ok` → `KilledByContract`, increment `partial_report.killed_by_contract`!
  - If `ver.ok` → push `SurvivingMutantCandidate` with `std::move(ver.verified)`!

- [ ] **Step 4: Implement `TelosLlvmBackend::audit_mutations_jit` in `src/codegen/llvm_codegen.cpp`**

For each `SurvivingMutantCandidate` returned by `TelosMutator::analyze_static(verified.module(), opts)`:
1. Filter tests in `candidate.verified_mutant` to those targeting `candidate.function_id`; run `TelosLlvmBackend::run_tests_jit(*candidate.verified_mutant, cg_opts)` if there are tests targeting `candidate.function_id`.
2. If any test targeting `candidate.function_id` fails:
   - Increment `report.killed_by_test`, append `ContractWeaknessRecord` with the failing `test_id`!
3. Otherwise (zero tests or ALL tests pass on the mutant!):
   - Increment `report.survived_ambiguities`!
   - If `!candidate.distinguishing_args.empty()`, evaluate BOTH `verified` and `*candidate.verified_mutant` on `candidate.distinguishing_args` via a single-call ORC `LLJIT` wrapper thunk (reusing the exact same zero-`libffi` thunk mechanism already in `run_tests_jit`!) to record `orig_output` and `mutant_output`!
   - Append `SpecAmbiguityRecord` and `RepairDiagnostic(stage=FormalProof, code="SpecAmbiguity", json_path=candidate.json_path, message=..., expected="contract or test kills mutant", actual=..., witness_json=candidate.distinguishing_args_json)`!
4. Compute `mutation_score_pct`:
   - `non_equiv = total_mutants - equivalent_mutants;`
   - `mutation_score_pct = (non_equiv == 0) ? 100.0 : (100.0 * double(killed_by_contract + killed_by_test) / double(non_equiv));`
   - `report.ok = !(opts.fail_on_ambiguity && report.survived_ambiguities > 0);`

- [ ] **Step 5: Build and run all 9 CTest suites**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure
```
Expected: 9/9 CTest suites PASS, 0 warnings, `test_telos_mutation` verifies the entire `SpecAmbiguity` → `ContractWeakness` → `100% KilledByContract` escalation loop!

- [ ] **Step 6: Commit Task 4**

```bash
git -C /home/darkfell/dev/project_telos add CMakeLists.txt include/telos/mutator.hpp include/telos/llvm_codegen.hpp src/verify/mutator.cpp src/codegen/llvm_codegen.cpp tests/test_telos_mutation.cpp
git -C /home/darkfell/dev/project_telos commit -m "feat(telos): semantic AST mutation engine with Z3 equivalence filter and SpecAmbiguity escalation"
```

---

### Task 5: CLI `mutate`, `-O3`/`--cpu`, 10-Tool MCP Server (`telos_mutate_audit`), M3 E2E Tests & `README.md`

**Files:**
- Modify: `CMakeLists.txt:2` (`project(project_telos VERSION 0.3.0 LANGUAGES C CXX)`)
- Modify: `src/cli/cli_common.hpp` (`kTelosVersion = "0.3.0"`, add `mutation_report_to_json`, `CapturedMutationAuditResult`, `audit_mutations_jit_capturing_stdout`, `parse_opt_level`)
- Modify: `src/cli/cli_common.cpp` (implement `mutation_report_to_json`, `audit_mutations_jit_capturing_stdout` with stdout isolation, `parse_opt_level` supporting `-O0`/`-O2`/`-O3`)
- Modify: `src/cli/cli_commands.hpp` & `src/cli/cli_commands.cpp` (add `cmd_mutate`, add `--require-zero-spec-ambiguity`, `--no-strict-taint`, `--no-strict-typestate` to `cmd_verify`, add `-O3` and `--cpu <name>` to `run`/`build`/`test`/`synth-tests`/`mutate`)
- Modify: `src/cli/main.cpp` (dispatch `mutate`, update `usage()` and `--version` to `0.3.0`)
- Modify: `src/cli/mcp_server.cpp` (register MCP tool #10 `telos_mutate_audit` using stdout-isolated `audit_mutations_jit_capturing_stdout`; extend `telos_verify` with optional `strict_taint`, `strict_typestate`, `strict_tautological_ensures`, `require_zero_spec_ambiguity`)
- Modify: `tests/test_telos_e2e.cpp` (add M3 E2E CLI & persistent MCP `--stdio` tests: `telos mutate` exit 2 on `SpecAmbiguity` + exit 0 after tightening contract, `telos verify` rejecting taint/typestate/slice-bounds violations, `telos build -O3 --header` on v3 slice module, and persistent MCP 10-tool `telos_mutate_audit` → `telos_patch_and_verify` → `telos_mutate_audit` resolution loop!)
- Modify: `README.md` (document Milestone 3 `v0.3.0`: algebraic types, `slice<T>`, lexical borrow checking, IFDS Taint & IDE Typestate, proof-powered LLVM optimizations, `telos mutate`, 10 MCP tools, updated architecture diagram and test matrix)

**Interfaces:**
- Consumes: `TelosLlvmBackend::audit_mutations_jit`, `MutationAuditOptions`, `MutationAuditReport`, `OptLevel::O3`, `TelosVerifyOptions::{strict_taint, strict_typestate, require_zero_spec_ambiguity}`.
- Produces:
  - CLI `telos mutate --input <file> [--fn <symbol_id>] [--max-mutants 32] [--fail-on-ambiguity] [-O0|-O2|-O3] [--cpu <name>]`
  - CLI `telos verify --require-zero-spec-ambiguity --no-strict-taint --no-strict-typestate`
  - MCP tool #10 `telos_mutate_audit` in `tools/list` and `tools/call` (10 tools total, 2 resources).

- [ ] **Step 1: Add failing M3 E2E tests in `tests/test_telos_e2e.cpp`**

Add 4 E2E tests to [tests/test_telos_e2e.cpp](file:///home/darkfell/dev/project_telos/tests/test_telos_e2e.cpp):
1. `test_cli_mutate_and_verify_ambiguity_gate()`:
   - Write weak `abs_i32` `.telos` S-expr file → invoke `telos mutate --input ... --fail-on-ambiguity` → expect exit code `2`, JSON `survived_ambiguities >= 1`, `spec_ambiguities[0].distinguishing_args` present.
   - Invoke `telos verify --input ... --require-zero-spec-ambiguity` → expect exit code `2` with `SpecAmbiguity` diagnostic!
   - Write strong-contract `abs_i32` → invoke `telos mutate --input ... --fail-on-ambiguity` → expect exit code `0`, `survived_ambiguities == 0`, `mutation_score_pct == 100.0`!
2. `test_cli_verify_v3_security_and_slice_build()`:
   - Invoke `telos verify` on tainted `read_untrusted -> exec_sql` module → exit `2`, `TaintViolation`.
   - Invoke `telos verify` on leaked `open_file` module → exit `2`, `TypestateViolation`.
   - Invoke `telos verify` on off-by-one `slice_index` module → exit `2`, `SliceOutOfBounds`.
   - Invoke `telos build --input sum_slice.telos --emit-obj ... --header ... -O3` → exit `0`, generated `.o` and `.h` exist and header contains `telos_slice_i32`.
3. `test_mcp_ten_tools_and_mutate_audit_loop()`:
   - Spawn `telos mcp --stdio`, send `initialize`, `tools/list` → assert **10 tools** including `telos_mutate_audit`.
   - Call `telos_mutate_audit` on weak `abs_i32` with `fail_on_ambiguity: true` → receive `survived_ambiguities >= 1` and `distinguishing_args`.
   - Call `telos_patch_and_verify` patching the strengthened `ensures` onto `abs_i32` → `ok: true`.
   - Call `telos_mutate_audit` on the patched module with `fail_on_ambiguity: true` → `ok: true`, `survived_ambiguities == 0`, `mutation_score_pct == 100.0`!
4. Update existing `tools/list` count assertion in `tests/test_telos_e2e.cpp` from `9` to `10` (and version check from `"0.2.0"` to `"0.3.0"`).

- [ ] **Step 2: Run `test_telos_e2e` to confirm the new assertions fail**

Run: `cmake --build /home/darkfell/dev/project_telos/build --target test_telos_e2e -j$(nproc) && /home/darkfell/dev/project_telos/build/test_telos_e2e`
Expected: FAIL — `mutate` subcommand unknown, `tools/list` has 9 tools, version is `0.2.0`.

- [ ] **Step 3: Implement CLI `mutate`, `--require-zero-spec-ambiguity`, `-O3`/`--cpu`, and MCP tool #10 `telos_mutate_audit`**

1. Bump `CMakeLists.txt` `VERSION 0.3.0` and `kTelosVersion = "0.3.0"` in `src/cli/cli_common.hpp`.
2. In `src/cli/cli_common.{hpp,cpp}`:
   - Add `mutation_report_to_json(const MutationAuditReport&)` and `audit_mutations_jit_capturing_stdout(const VerifiedTelosModule&, const MutationAuditOptions&, const CodegenOptions&)` using the same `dup(STDOUT_FILENO)`-before-`pipe()` stdout-isolation pattern as `run_tests_jit_capturing_stdout`.
   - Validate `fn_filter` with `has_matching_function` (fail closed with exit `1` / MCP `isError: true` when unknown!).
3. In `src/cli/cli_commands.{hpp,cpp}` and `src/cli/main.cpp`:
   - Implement `cmd_mutate` accepting `--input`, `--fn`, `--max-mutants`, `--fail-on-ambiguity`, `-O0|-O2|-O3`, `--cpu`, plus sealer flags.
   - In `cmd_verify`: accept `--no-strict-taint`, `--no-strict-typestate`, `--require-zero-spec-ambiguity`. When `--require-zero-spec-ambiguity` is set and initial verification succeeds, run `audit_mutations_jit_capturing_stdout(*loaded.verified, {.fail_on_ambiguity = true}, {})`; if `survived_ambiguities > 0`, include `"mutation_audit"` in output JSON, append `SpecAmbiguity` diagnostics, and exit `2`!
   - Support `-O3` and `--cpu <name>` in `cmd_run`, `cmd_build`, `cmd_test`, `cmd_synth_tests`, `cmd_mutate`.
4. In `src/cli/mcp_server.cpp`:
   - Add tool #10 `telos_mutate_audit` (`input`, `fn_id?`, `max_mutants?`, `fail_on_ambiguity?`, `opt_level?`, `cpu?`, sealer opts) using `audit_mutations_jit_capturing_stdout` so MCP JSON-RPC stdout is never corrupted!
   - Extend `telos_verify` schema & handler with optional `strict_taint`, `strict_typestate`, `strict_tautological_ensures`, `require_zero_spec_ambiguity`.
5. Update `README.md` with Milestone 3 (`v0.3.0`) capabilities, CLI/MCP examples, architecture diagram, and 9-suite test table.

- [ ] **Step 4: Run full cross-repo verification (all 9 Telos CTest suites + zero-Clang check + untouched `project_insight` 478/478 tests)**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure && \
(! ldd /home/darkfell/dev/project_telos/build/telos | grep -i clang) && \
/home/darkfell/dev/project_insight/build/tests/insight_tests
```
Expected:
- 9/9 `project_telos` CTest suites PASS (`test_telos_ir`, `test_telos_borrow`, `test_telos_verify`, `test_telos_vc`, `test_telos_security`, `test_telos_llvm`, `test_telos_tests`, `test_telos_mutation`, `test_telos_e2e`), 0 compiler warnings.
- `ldd build/telos` contains ZERO Clang libraries.
- `project_insight` `insight_tests`: 478/478 test cases PASS (zero modifications to `project_insight`).

- [ ] **Step 5: Commit Task 5**

```bash
git -C /home/darkfell/dev/project_telos add CMakeLists.txt src/cli/ tests/test_telos_e2e.cpp README.md
git -C /home/darkfell/dev/project_telos commit -m "feat(telos): CLI mutate, -O3/--cpu, 10-tool MCP server telos_mutate_audit, M3 E2E & v0.3 docs"
```
