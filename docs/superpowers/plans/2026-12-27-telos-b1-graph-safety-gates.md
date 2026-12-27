# Track B — Milestone B1: Graph Safety Gates & `project_insight` Deep Wiring Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Wire all 7 existing `project_insight` deep analyzers (`LCP`, `ContextSensitiveAlias`, `MemorySSA`, `SVFG`, `ControlDependence`, `Provenance`, `ModRefCluster`) into `TelosVerifier`, feed LCP/SVFG precision into dead-branch pruning & Z3 VC proofs, enforce hard pre-commit systems-safety gates (Constant-Time/Implicit-Flow CDG, Mutual Recursion SCC with Z3 joint `decreases`, Lock-Hold Hazards) plus configurable engineering budgets, and certify `project_lithos`'s `lithos_sigv4_ct_eq` & `lithos_digest_ct_eq` as constant-time.

**Architecture:** Enrich `src/verify/graph_lower.cpp` additively with `StoreExpr`/`LoadExpr`/`AllocationSite`/`MEM_STORE`/`MEM_LOAD`/`lcp_*` metadata, fix a 64-bit `NodeId` collision bug in `project_insight/src/analysis/control_dependence.cpp`, and build a dedicated zero-LLVM `graph_gates.hpp/.cpp` module inside `telos_verify` invoked from `TelosVerifier::verify_with_imports` and `TelosVerifier::verify_workspace`.

**Architecture Diagram:**

```mermaid
graph TD
    IR["Telos IR v13<br/>(constant_time, secret params)"] --> GL["graph_lower.cpp<br/>(LCP StoreExpr, LoadExpr, AllocSite, field/ctx)"]
    GL --> GG["graph_gates.cpp (zero-LLVM telos_verify)"]
    subgraph "7 project_insight Analyzers"
        LCP["LCPProblem + IDESolver"]
        CS["ContextSensitiveAlias"]
        MSSA["MemorySSA"]
        SVFG["SparseValueFlowGraph"]
        CDG["ControlDependenceAnalysis<br/>(64-bit NodeId fix)"]
        PROV["ProvenanceAnalyzer"]
        MRC["ModRefClusterer"]
        CS --> MSSA --> SVFG
    end
    GG --> LCP
    GG --> CS
    GG --> CDG
    GG --> PROV
    GG --> MRC
    LCP -->|"dead-branch pruning"| VER["TelosVerifier"]
    SVFG -->|"mut_ref havoc narrowing"| VC["TelosVcProver (telos.proof.v3)"]
    GG -->|"SCC peers -> joint decreases"| VC
    CDG -->|"ConstantTimeViolation / SecretImplicitFlow"| VER
    GG -->|"MutualRecursion / LockHold / Budgets"| VER
    VER --> CLI["CLI + MCP JSON Telemetry"]
```

**Tech Stack:** C++20, `project_insight` (`insight_graph`, `insight_analysis`), Z3 C++ API (`libz3.so`), CMake/CTest.

## Global Constraints
- `telos_ir` and `telos_verify` MUST have **zero LLVM and zero Clang dependencies** (verified via `ldd` on `test_telos_graph_gates`).
- `ir_version <= 12` modules MUST remain 100% backward-compatible with zero source changes required.
- All builds MUST compile cleanly under `-Wall -Wextra` with **zero compiler warnings**.
- All existing non-self-host CTests (20 existing + 1 new `test_telos_graph_gates` = 21 CTests) MUST pass 100%.
- Never commit `build*/`, `.telos_ws/`, `.superpowers/`, or `project_insight/features_capabilities.md`.

---

### Task B1.1: Fix 64-Bit `NodeId` Collision in `project_insight` `ControlDependenceAnalysis::materialize_edges`

**Files:**
- Modify: `/home/darkfell/dev/project_insight/src/analysis/control_dependence.cpp:448-480`
- Test: `/home/darkfell/dev/project_insight/tests/analysis/test_control_dependence.cpp`

**Interfaces:**
- Consumes: `insight::ControlDependenceAnalysis::materialize_edges(InsightGraph&)`
- Produces: Collision-free 64-bit `NodeId` deduplication for Telos workspace graphs (`(module_index << 32) | local_id`).

- [ ] **Step 1: Add failing regression test in `project_insight/tests/analysis/test_control_dependence.cpp`**

Add a test case constructing two disjoint CFGs whose `NodeId`s differ only in the upper 32 bits — e.g., module 1 nodes `(1ULL << 32) | 1..4` and module 2 nodes `(2ULL << 32) | 1..4` — running `ControlDependenceAnalysis(g)` and `materialize_edges(g)`, and asserting that **both** modules' `CONTROLS` edges are materialized (without the second module colliding with the first under `(source << 32) | target`).

- [ ] **Step 2: Build & run `test_control_dependence` to verify failure**

Run:
```bash
cmake --build /home/darkfell/dev/project_insight/build --target test_control_dependence -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_insight/build -R test_control_dependence --output-on-failure
```
Expected: FAIL because module 2's `CONTROLS` edges collide in `existing_controls`.

- [ ] **Step 3: Fix `existing_controls` in `project_insight/src/analysis/control_dependence.cpp`**

```cpp
struct NodePairHash {
    size_t operator()(const std::pair<NodeId, NodeId>& p) const noexcept {
        const size_t h1 = std::hash<NodeId>{}(p.first);
        const size_t h2 = std::hash<NodeId>{}(p.second);
        return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
    }
};
```
Replace `std::unordered_set<uint64_t> existing_controls;` with `std::unordered_set<std::pair<NodeId, NodeId>, NodePairHash> existing_controls;` and key by `{e.source, e.target}` / `{controller, dep}`.

- [ ] **Step 4: Build & run `project_insight` analysis tests**

Run:
```bash
cmake --build /home/darkfell/dev/project_insight/build --target test_control_dependence -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_insight/build -R test_control_dependence --output-on-failure
```
Expected: PASS (0 warnings).

- [ ] **Step 5: Commit fix in `project_insight`**

```bash
cd /home/darkfell/dev/project_insight && git add src/analysis/control_dependence.cpp tests/analysis/test_control_dependence.cpp && git commit -m "fix(cdg): use 64-bit NodeId pair key in ControlDependenceAnalysis::materialize_edges"
```

---

### Task B1.2: IR Extension (`ir_version 13` — `FuncDecl::constant_time` & `ParamDecl::secret`)

**Files:**
- Modify: `/home/darkfell/dev/project_telos/include/telos/ir.hpp` (`kMaxIrVersion = 13`, `ParamDecl::secret`, `FuncDecl::constant_time`)
- Modify: `/home/darkfell/dev/project_telos/include/telos/module_index.hpp` (`ImportedFuncView::constant_time`)
- Modify: `/home/darkfell/dev/project_telos/src/ir/module_index.cpp` (hash `constant_time` and `param.secret` into `interface_sha256`, copy into `ImportedFuncView`)
- Modify: `/home/darkfell/dev/project_telos/src/ir/codec_sexpr.cpp` (parse & emit `(constant_time true)` and `(p T (secret true))`)
- Modify: `/home/darkfell/dev/project_telos/src/ir/codec_lite3.cpp` (JSON + Lite3 binary round-trip for `constant_time` and `secret`)
- Modify: `/home/darkfell/dev/project_telos/src/ir/monomorphize.cpp` (preserve `constant_time` and `param.secret` on instantiated functions)
- Modify: `/home/darkfell/dev/project_telos/src/ir/typecheck.cpp` (require `ir_version >= 13` when `constant_time` or `param.secret` is set)
- Test: `/home/darkfell/dev/project_telos/tests/test_telos_ir.cpp`

**Interfaces:**
- Produces: `kMaxIrVersion = 13`, `FuncDecl::constant_time`, `ParamDecl::secret`, `ImportedFuncView::constant_time`, bijective S-expr/JSON/Lite3 codecs.

- [ ] **Step 1: Write failing round-trip, version-gate, monomorphization, and `interface_sha256` tests in `tests/test_telos_ir.cpp`**

Add tests checking:
1. `ir_version 13` module with `(fn ... (constant_time true) (params (a (slice u8) (secret true)) (pub_len i64)) ...)` round-trips bijectively through S-expr, JSON, and Lite3 binary.
2. `ir_version 12` module setting `constant_time = true` or `param.secret = true` is rejected by `TelosTypeChecker` with `IrVersionFeatureUnsupported`.
3. Flipping `constant_time` or `param.secret` changes `compute_module_interface_sha256`.
4. Monomorphizing a generic `(constant_time true)` function preserves `constant_time` and `param.secret`.

- [ ] **Step 2: Implement `ir_version 13` across IR, codecs, `module_index`, `monomorphize`, and `typecheck`**

- `include/telos/ir.hpp`: set `kMaxIrVersion = 13`, add `bool secret = false;` to `ParamDecl`, add `bool constant_time = false;` to `FuncDecl` (and update `FuncDecl::operator==`).
- `include/telos/module_index.hpp` + `src/ir/module_index.cpp`: add `bool constant_time = false;` to `ImportedFuncView`, copy `fn.constant_time`, and include `fn.constant_time` and `p.secret` in `interface_sha256` (keeping hash identical when both are `false` if desired, or cleanly hashed under `interface_sha256` for public exports).
- `src/ir/codec_sexpr.cpp`:
  - In `parse_param`: after `(name type ...)`, allow optional trailing `(secret true)` / `(secret false)` form.
  - In `emit_param`: emit `(name type (secret true))` when `param.secret == true`, otherwise `(name type)`.
  - In `parse_fn` / `emit_fn`: handle `(constant_time true)` / `(constant_time false)` identically to `export_c`.
- `src/ir/codec_lite3.cpp`: encode/decode `"constant_time"` on function objects and `"secret"` on parameter objects in both JSON and Lite3 binary encoders/decoders.
- `src/ir/monomorphize.cpp`: copy `constant_time` and `ParamDecl::secret` when instantiating generic functions.
- `src/ir/typecheck.cpp`: emit `IrVersionFeatureUnsupported` if `mod_.ir_version < 13` and any function has `constant_time` or any parameter has `secret`.

- [ ] **Step 3: Build & run `test_telos_ir` and verify zero warnings**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build --target test_telos_ir -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_telos/build -R test_telos_ir --output-on-failure
```
Expected: PASS (0 warnings).

- [ ] **Step 4: Commit Task B1.2**

```bash
cd /home/darkfell/dev/project_telos && git add include/telos/ir.hpp include/telos/module_index.hpp src/ir/ tests/test_telos_ir.cpp && git commit -m "feat(ir): add ir_version 13 constant_time and secret parameter annotations"
```

---

### Task B1.3: Enrich `InsightGraph` Lowering for All 7 `project_insight` Analyzers

**Files:**
- Modify: `/home/darkfell/dev/project_telos/src/verify/graph_lower.cpp`

**Interfaces:**
- Consumes: `TelosModule`, `insight::InsightGraph`
- Produces: Additive `StoreExpr`, `LoadExpr`, `AllocationSite`, `MEM_STORE`, `MEM_LOAD`, `POINTS_TO`, `lcp_*` attributes, `field_name`, `call_site` context, and `GlobalVar` ModRef edges on `LoweredGraph` / `LoweredWorkspaceGraph`.

- [ ] **Step 1: Add LCP `StoreExpr` + affine/constant metadata emission in `src/verify/graph_lower.cpp`**

Add a helper `extract_affine_int_expr(const Expr& e, const VarLookup& vars)` recognizing:
- Integer literal `c` -> `kind = "const"`, `b = c`.
- Variable `v` -> `kind = "affine"`, `a = 1`, `b = 0`, `src = v`.
- `Add(v, c)` / `Add(c, v)` -> `a = 1`, `b = c`.
- `Sub(v, c)` -> `a = 1`, `b = -c`.
- `Mul(v, c)` / `Mul(c, v)` -> `a = c`, `b = 0`.
- `Add(Mul(v, a), b)` / `Sub(Mul(v, a), b)` -> `a`, `±b`.

In `lower_stmt` for `StmtKind::Let` and `StmtKind::Assign` (and `Call` LHS):
- Emit `DataKind::StoreExpr` contained by current `BasicBlock` (`bb --CONTAINS--> store_expr`) with monotonic `elem_idx`, `lcp_target_var`, `lcp_kind`, `lcp_const`, `lcp_coeff`, `lcp_source_var`, and `EdgeKind::MEM_STORE` (`store_expr -> target_var`).
- On `DataKind::CallSite`: set `lhs_var` when the call result is bound to a variable, set `param_const_<idx>` for constant integer arguments, and on `StmtKind::Return` with integer literal set `return_const` on `FunctionExit`.

- [ ] **Step 2: Add `AllocationSite`, `LoadExpr`/`StoreExpr`, `MEM_LOAD`/`MEM_STORE`, field & call-site metadata, and `GlobalVar` ModRef edges**

- For `BoxNew`, `VecNew`, `BufAlloc`, `StructInit`: emit `DataKind::AllocationSite` (`alloc_kind` attr) contained by current `BasicBlock`, with `POINTS_TO` from target variable to `alloc_node`.
- For `FieldGet`, `Deref`, `SliceIndex`, `VecGet`, `BufLoad`, `AtomicLoad`, and `GlobalVar` reads: emit `DataKind::LoadExpr` (`bb --CONTAINS--> load_expr`, `elem_idx`) with `EdgeKind::MEM_LOAD` to the base/global variable node (setting `EdgePayload::field_name` on field accesses).
- For `FieldSet`, `DerefAssign`, `SliceSet`, `VecSet`, `BufStore`, `AtomicStore`, `AtomicFetchAdd`, `AtomicCas`, and `GlobalVar` writes: emit `DataKind::StoreExpr` (`bb --CONTAINS--> store_expr`, `elem_idx`) with `EdgeKind::MEM_STORE` to the target variable/global node (setting `EdgePayload::field_name` on field writes).
- Ensure `CALLS` and `PARAM_BINDING` carry `EdgePayload::context_kind = ContextKind::CallSite` and `context_id = cs_node`, and emit `RET_FLOW` connecting callee return variable to caller LHS variable (while keeping existing ICFG `target_exit -> call_bb` edges intact).

- [ ] **Step 3: Build & run all existing non-self-host CTests to verify zero regressions**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_telos/build -E test_telos_self_host --output-on-failure
```
Expected: 20/20 PASS (0 warnings).

- [ ] **Step 4: Commit Task B1.3**

```bash
cd /home/darkfell/dev/project_telos && git add src/verify/graph_lower.cpp && git commit -m "feat(verify): enrich InsightGraph lowering with LCP, MemorySSA, SVFG, and AllocationSite metadata"
```

---

### Task B1.4: Implement Zero-LLVM `graph_gates.hpp/.cpp`, Wire Into `TelosVerifier` & `TelosVcProver`, and Add `test_telos_graph_gates`

**Files:**
- Create: `/home/darkfell/dev/project_telos/include/telos/graph_gates.hpp`
- Create: `/home/darkfell/dev/project_telos/src/verify/graph_gates.cpp`
- Modify: `/home/darkfell/dev/project_telos/CMakeLists.txt` (add `src/verify/graph_gates.cpp` to `telos_verify` and register `test_telos_graph_gates`)
- Modify: `/home/darkfell/dev/project_telos/include/telos/verifier.hpp` (add B1 options to `TelosVerifyOptions` and B1 telemetry fields to `TelosVerificationReport`)
- Modify: `/home/darkfell/dev/project_telos/include/telos/vc_prover.hpp` (pass optional `GraphGateVcHints*` with `vc_non_aliased_locals` and `mutual_recursion_peers` into `TelosVcProver::verify_module`)
- Modify: `/home/darkfell/dev/project_telos/src/verify/vc_prover.cpp` (support intra-SCC mutual-recursion `decreases` checks, SVFG/CSAlias `mut_ref` non-aliasing preservation, and bump cache key to `telos.proof.v3`)
- Modify: `/home/darkfell/dev/project_telos/src/verify/verifier.cpp` (invoke `run_module_graph_gates` / `run_workspace_graph_gates`, feed LCP constants into dead-branch pruning and `GraphGateVcHints` into `TelosVcProver`, aggregate report & diagnostics)
- Create: `/home/darkfell/dev/project_telos/tests/test_telos_graph_gates.cpp`

**Interfaces:**
- Consumes: `insight::LCPProblem`, `insight::IDESolver`, `insight::ContextSensitiveAliasAnalysis`, `insight::MemorySSA`, `insight::SparseValueFlowGraph`, `insight::ControlDependenceAnalysis`, `insight::ProvenanceAnalyzer`, `insight::ModRefClusterer`.
- Produces: `telos::run_module_graph_gates`, `telos::run_workspace_graph_gates`, `telos::GraphGateOptions`, `telos::GraphGateSummary`, `telos::GraphGateOutcome`, `telos::GraphGateVcHints`.

- [ ] **Step 1: Create `include/telos/graph_gates.hpp` and `src/verify/graph_gates.cpp`**

Implement the 6 stages from the spec:
1. **Stage 1 (Insight Deep-Analysis Bundle):** Run `InterproceduralCFG`, `LCPProblem` + `IDESolver`, `ContextSensitiveAliasAnalysis` (`materialize_edges`), `MemorySSA`, `SparseValueFlowGraph` (`materialize_vfg_edges`), `ControlDependenceAnalysis` (`materialize_edges`), `ProvenanceAnalyzer` (on all `AllocationSite` nodes), and `ModRefClusterer` (enforce `max_modref_clusters` when `> 0` with `CouplingBudgetExceeded`).
2. **Stage 2 (Feed-Forward Summaries):** Populate `lcp_fn_constants` (per-function & per-branch LCP-proven constants) and `vc_non_aliased_locals` (using `cs_alias.alias(...) == AliasResult::NoAlias` + `!svfg.can_flow_to(...)` for `mut_ref` call sites).
3. **Stage 3 (Constant-Time & Secret Implicit-Flow CDG Gate):**
   - Identify secret sources (`constant_time` fn params, explicit `param.secret`, `TaintRole::Source` returns, interprocedural secret summaries).
   - Treat `SliceLen` / `VecLen` as public metadata; treat `SliceIndex` / `VecGet` / `Deref` of secret values as secret.
   - Propagate secret taint forward via fixed-point over AST + `DFG`/`VFG_DEF_USE`/`VFG_PARAM`/`VFG_RET`.
   - Reject secret-dependent `if`/`while`/`match`/short-circuit `and`/`or` (cross-checked with `ControlDependenceAnalysis`), secret-dependent memory indices (`SliceIndex`/`SliceSet`/`VecGet`/`VecSet`/`BufLoad`/`BufStore`), secret `Div`/`Rem` in `constant_time` fns, and opaque `extern` calls with secret args in `constant_time` fns (`ConstantTimeViolation` / `SecretImplicitFlow`).
   - Allow branchless `cast`/`eq`/`neq`/`bit_and`/`bit_or`/`bit_xor`/arithmetic masking.
4. **Stage 4 (Mutual Recursion SCC Gate):**
   - Build directed call graph over functions (excluding `TestDecl` harnesses), run Tarjan's SCC.
   - For any SCC with `|SCC| >= 2`: if any member lacks `decreases_expr`, emit `MutualRecursionNoTermination` with full cycle path. If all members declare `decreases_expr`, record `mutual_recursion_peers` for `TelosVcProver` to prove strict intra-SCC decrease (`callee_decreases(args) < caller_decreases`).
5. **Stage 5 (Lock-Hold Hazard Gate):**
   - Compute transitive effects and transitive lock sets across call graph.
   - Inside every `StmtKind::WithLock`, reject direct or transitive `Io` / `Ffi` / `Thread` (`LockHoldHazard`), reject nested acquisition of the same lock (`LockHoldHazard`), and reject `Alloc` under lock when `opts.strict_lock_alloc == true`.
6. **Stage 6 (Static Stack Depth & Hot-Loop Hazards):**
   - Condense call graph to SCC DAG, compute `max_call_depth`, enforce `max_stack_depth > 0` (`StackDepthBudgetExceeded`).
   - Walk every `StmtKind::While` body for direct/transitive `Alloc`/`Io`/`Ffi`/`Lock`/`Thread`, populate `hot_loop_findings`, enforce `strict_hot_loop_hazards` (`HotLoopHazard`).

- [ ] **Step 2: Wire `graph_gates` into `TelosVerifier` (`verifier.hpp/.cpp`) and `TelosVcProver` (`vc_prover.hpp/.cpp`)**

- In `verifier.cpp`:
  - Call `run_module_graph_gates` in `verify_with_imports` and `run_workspace_graph_gates` in `verify_workspace`.
  - Before Z3 SMT dead-branch checks, check `lcp_branch_constants`: if a branch condition evaluates statically to `true` or `false` via LCP, immediately report dead arm (when `strict_dead_branches`) or skip Z3 and increment `report.lcp_branches_pruned`.
  - Pass `GraphGateVcHints` (`vc_non_aliased_locals`, `mutual_recursion_peers`, plus workspace peer `FuncDecl` lookup for cross-module mutual recursion if any) into `TelosVcProver::verify_module`.
  - Merge `GraphGateSummary` counters/findings into `TelosVerificationReport` and append diagnostics (failing closed when `!gate_outcome.ok`).
- In `vc_prover.cpp`:
  - Extend recursive `decreases` check from self-call `callee.id == fn.id` to also cover every `callee.id` in `mutual_recursion_peers[fn.id]` (substituting call arguments into the callee's `decreases_expr` and proving `0 <= callee_decreases < caller_decreases`!).
  - When a call passes `(mut_ref target)`, preserve Z3 facts on locals in `vc_non_aliased_locals[fn.id]` that are not the `mut_ref` target.
  - Bump proof cache key version to `telos.proof.v3` and include peer `decreases` hashes in `compute_fn_proof_key`.

- [ ] **Step 3: Write comprehensive unit & integration test suite `tests/test_telos_graph_gates.cpp` and register in `CMakeLists.txt`**

Cover every single requirement from Spec §7:
1. All 7 `project_insight` analyzers fire with non-zero telemetry (`lcp_constants_found`, `alias_edges_materialized`, `memory_ssa_annotations`, `svfg_edges_materialized`, `cdg_edges_materialized`, `modref_cluster_count`, `provenance_findings`).
2. LCP dead-branch pruning (`lcp_branches_pruned > 0`).
3. SVFG/CSAlias `mut_ref` havoc narrowing (proves postcondition relying on disjoint local across `mut_ref` call).
4. Constant-time positive test (branchless XOR-OR compare with public `slice_len` check).
5. Constant-time negative tests: secret `if` branch, secret `slice_index` lookup table, secret `div`/`rem`, `secret` param implicit flow in normal fn, interprocedural secret leak, and `strict_constant_time = false` opt-out.
6. Mutual recursion SCC: unproved `A -> B -> A` rejected (`MutualRecursionNoTermination`), valid joint `decreases` `even(n) <-> odd(n)` accepted & Z3-proved, invalid non-decreasing `A(n) <-> B(n)` rejected by Z3!
7. Lock-hold hazards: direct `io`/`ffi`/`thread` under `with_lock` rejected, transitive `io` callee under `with_lock` rejected, nested same-lock re-acquire rejected, clean lock body accepted, `strict_lock_alloc` off vs on.
8. Engineering budgets: `max_stack_depth`, `strict_hot_loop_hazards`, `max_modref_clusters`.

- [ ] **Step 4: Build, run `test_telos_graph_gates` + `ldd` zero-LLVM check + full 21-test suite**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build -E test_telos_self_host --output-on-failure && \
! ldd /home/darkfell/dev/project_telos/build/test_telos_graph_gates | grep -i llvm
```
Expected: 21/21 PASS, 0 warnings, zero LLVM in `ldd`.

- [ ] **Step 5: Commit Task B1.4**

```bash
cd /home/darkfell/dev/project_telos && git add CMakeLists.txt include/telos/graph_gates.hpp include/telos/verifier.hpp include/telos/vc_prover.hpp src/verify/graph_gates.cpp src/verify/verifier.cpp src/verify/vc_prover.cpp tests/test_telos_graph_gates.cpp && git commit -m "feat(verify): wire 7 project_insight analyzers and B1 systems-safety graph gates"
```

---

### Task B1.5: CLI / MCP Wiring + Real-World `project_lithos` Constant-Time Certification + Full Ecosystem Verification

**Files:**
- Modify: `/home/darkfell/dev/project_telos/src/cli/main.cpp`
- Modify: `/home/darkfell/dev/project_telos/src/cli/cli_workspace.cpp`
- Modify: `/home/darkfell/dev/project_telos/src/cli/mcp_server.cpp`
- Modify: `/home/darkfell/dev/project_telos/tests/test_telos_e2e.cpp`
- Modify: `/home/darkfell/dev/project_lithos/telos/modules/lithos_sigv4.telos`
- Modify: `/home/darkfell/dev/project_lithos/telos/modules/lithos_digest.telos`

**Interfaces:**
- Consumes: `TelosVerifyOptions` & `TelosVerificationReport` B1 fields.
- Produces: CLI flags (`--no-constant-time`, `--no-mutual-recursion`, `--no-lock-hazards`, `--strict-lock-alloc`, `--strict-hot-loops`, `--max-stack-depth`, `--max-coupling`), JSON `"graph_gates"` telemetry, MCP params, and constant-time-certified LithOS SigV4/Digest modules.

- [ ] **Step 1: Wire CLI flags and JSON `"graph_gates"` report output in `main.cpp`, `cli_workspace.cpp`, and `mcp_server.cpp`**

- Parse all 7 CLI flags on `telos verify`, `telos ws verify`, and `telos ws patch`.
- Serialize `"graph_gates": { "lcp_constants_found": ..., "lcp_branches_pruned": ..., "alias_edges_materialized": ..., "memory_ssa_annotations": ..., "svfg_edges_materialized": ..., "cdg_edges_materialized": ..., "constant_time_fns_verified": ..., "constant_time_violations": ..., "mutual_recursion_sccs": ..., "lock_hazards": ..., "hot_loop_hazards": ..., "max_call_depth": ..., "modref_cluster_count": ..., "provenance_findings": [...], "hot_loop_findings": [...] }` in verification JSON output.
- Expose corresponding optional params in `mcp_server.cpp` (`telos_verify`, `telos_ws_verify`, `telos_ws_patch`).

- [ ] **Step 2: Add CLI & MCP E2E tests in `tests/test_telos_e2e.cpp`**

Verify:
1. `telos verify --json` emits `"graph_gates"` with expected telemetry and rejects a secret-branching `(constant_time true)` module unless `--no-constant-time` is passed.
2. `telos ws verify --max-stack-depth 1` rejects a 3-deep call chain and passes with `--max-stack-depth 5`.
3. MCP `telos_verify` returns `"graph_gates"` and enforces `strict_hot_loop_hazards`.

- [ ] **Step 3: Upgrade `lithos_sigv4.telos` and `lithos_digest.telos` to `(constant_time true)` branchless returns**

In both files:
- Set `(ir_version 13)`.
- Add `(constant_time true)` on `fn:lithos_sigv4_ct_eq` and `fn:lithos_digest_ct_eq`.
- Replace trailing `(if (eq (var diff) (u32 0)) (then (ret (i32 1))) (else (ret (i32 0))))` with `(ret (cast i32 (eq (var diff) (u32 0))))`.

- [ ] **Step 4: Run full verification across `project_telos` and all ecosystem workspaces**

Run:
```bash
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build -E test_telos_self_host --output-on-failure && \
for ws in project_morphe/telos project_morphekv/telos project_morphekvg/telos project_dendron/telos libconveyor/telos project_lithos/telos; do
  echo "=== Verifying $ws ===" && \
  /home/darkfell/dev/project_telos/build/telos ws verify "/home/darkfell/dev/$ws" --json > /tmp/ws_b1_check.json || exit 1
done
```
And rebuild + test `project_lithos`:
```bash
cmake --build /home/darkfell/dev/project_lithos/build -j$(nproc) && ctest --test-dir /home/darkfell/dev/project_lithos/build --output-on-failure
```
Expected: 21/21 `project_telos` CTests PASS, 6/6 ecosystem workspaces verify clean with `constant_time_fns_verified >= 2` on `project_lithos/telos`, and all `project_lithos` CTests PASS!

- [ ] **Step 5: Commit & Push (`project_insight`, `project_telos`, `project_lithos`)**

Commit CLI/MCP/E2E in `project_telos`, commit LithOS constant-time certification in `project_lithos`, and push `project_insight`, `project_telos`, and `project_lithos` to `origin/main`.
