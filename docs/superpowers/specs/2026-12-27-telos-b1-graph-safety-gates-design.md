# Track B — Milestone B1: `project_insight` Deep-Analysis Wiring & Static Systems-Safety Gates

**Date:** 2026-12-27  
**Status:** Approved Design  
**Scope:** `project_insight` (64-bit `NodeId` CDG bugfix), `project_telos` (`ir_version 13`, `graph_lower.cpp` enrichment, new zero-LLVM `graph_gates.hpp/.cpp` inside `telos_verify`, `TelosVerifier`/`TelosVcProver` integration, CLI & MCP flags), and `project_lithos` (real-world `(constant_time true)` proof on `lithos_sigv4_ct_eq` & `lithos_digest_ct_eq`).  
**Companion Milestone:** Milestone B2 (Pre-Commit Semantic Diff Regression Gate + MorpheKVG Cypher Architecture Fitness Functions + Health Telemetry & Prisma Overlays) will be specified separately once B1 lands.

---

## 1. Goals & Non-Goals

### Goals
1. **Activate all 7 existing `project_insight` analyzers on real Telos CPGs:**
   - `LCPProblem` + `IDESolver<LCPFact, LCPValue>` (IDE Linear Constant Propagation)
   - `ContextSensitiveAliasAnalysis` (1-Call / 1-Object Andersen pointer analysis)
   - `MemorySSA` (`MuLoad` / `ChiStore` / `PhiMerge`)
   - `SparseValueFlowGraph` (`VFG_DEF_USE` / `VFG_PARAM` / `VFG_RET`)
   - `ControlDependenceAnalysis` (Lengauer-Tarjan post-dominance & CDG)
   - `ProvenanceAnalyzer` (allocation escape & ownership inference)
   - `ModRefClusterer` (cohesion / architectural coupling clusters)
2. **Feed deep graph precision back into `TelosVerifier` and `TelosVcProver`:**
   - Use LCP interprocedural constants to prune statically-known dead branches before Z3 SMT path checking.
   - Use Context-Sensitive Alias + SVFG non-aliasing to narrow `mut_ref` call-site havoc inside `TelosVcProver` so unrelated local bindings/fields are preserved across `mut_ref` calls.
   - Materialize `POINTS_TO`, `ALIASED_TO`, `VFG_DEF_USE`/`VFG_PARAM`/`VFG_RET`, and `CONTROLS` edges onto `VerifiedTelosModule::graph()` and `VerifiedWorkspace::graph()` so Milestone B2's MorpheKVG Cypher rules can query them directly.
3. **Enforce hard pre-commit systems-safety & security gates (fail-closed by default):**
   - **Constant-Time & Secret Implicit-Flow CDG Gate** (`ConstantTimeViolation`, `SecretImplicitFlow`)
   - **Mutual Recursion SCC Gate** (`MutualRecursionNoTermination`)
   - **Lock-Hold Hazard Gate** (`LockHoldHazard`)
4. **Surface configurable engineering budgets (always reported; fail-closed when configured):**
   - **Static Stack-Depth Analysis** (`max_stack_depth`, `StackDepthBudgetExceeded`)
   - **Hot-Loop Hazard Telemetry** (`strict_hot_loop_hazards`, `HotLoopHazard`)
   - **Architectural Coupling Budget** (`max_modref_clusters`, `CouplingBudgetExceeded`)
5. **Preserve zero-LLVM / zero-Clang boundary:** `telos_ir` and `telos_verify` MUST remain strictly LLVM-free (verified via `ldd`).

### Non-Goals (Deferred to Milestone B2)
- `old_graph` vs `new_graph` semantic contract/capability diff gating.
- MorpheKVG Cypher architecture fitness rules in `telos.workspace.json`.
- Patch-epoch `CO_CHANGED_WITH` temporal coupling, Louvain modularity, cognitive complexity, and Prisma Studio health overlays.

---

## 2. IR Extension (`ir_version 13`, Backward-Compatible)

Bump `kMaxIrVersion` from `12` to `13` in `include/telos/ir.hpp`. All `ir_version <= 12` modules continue to parse, validate, verify, and compile identically without modification.

### 2.1 New IR Fields
- `FuncDecl`:
  ```cpp
  bool constant_time = false;
  ```
- `ParamDecl`:
  ```cpp
  bool secret = false;
  ```

### 2.2 Canonical Serialization
- **S-expr (`src/ir/codec_sexpr.cpp`):**
  - Function attribute: `(constant_time true)` (emitted only when `true`, matching `(export_c true)`).
  - Parameter form: `(params (a (slice u8) (secret true)) (b (slice u8)))` — `(secret true)` is an optional trailing form inside a parameter tuple.
- **JSON (`src/ir/codec_lite3.cpp`):**
  - Function field: `"constant_time": true` (optional, defaults to `false`).
  - Parameter field: `"secret": true` (optional, defaults to `false`).
- **Lite3 Binary (`src/ir/codec_lite3.cpp`):**
  - `constant_time` bool on function objects (omitted when `false`); `secret` bool on param objects (omitted when `false`).
- **Equality, Monomorphization & Interface Hashing:**
  - `ParamDecl::operator==` and `FuncDecl::operator==` include `secret` and `constant_time`.
  - `src/ir/monomorphize.cpp` preserves both flags when instantiating generic functions.
  - `src/ir/module_index.cpp` hashes both `constant_time` and each parameter's `secret` bit into `interface_sha256` and `ExportedFuncSig` so callers see cross-module secret/constant-time contracts.
  - `src/ir/typecheck.cpp` enforces `ir_version >= 13` whenever `fn.constant_time` or any `param.secret` is `true` (diagnostic code `IrVersionFeatureUnsupported`).

---

## 3. `project_insight` Fix & `InsightGraph` Enrichment

### 3.1 Fix 64-Bit `NodeId` Collision in `project_insight`
In `project_insight/src/analysis/control_dependence.cpp` (`ControlDependenceAnalysis::materialize_edges`), lines 451–466 currently pack `(static_cast<uint64_t>(e.source) << 32) | e.target` into `std::unordered_set<uint64_t>`. Because Telos workspace graphs encode `NodeId = (module_index << 32) | local_id`, any `module_index >= 1` truncates `source` and corrupts `target`.
- Replace `std::unordered_set<uint64_t>` with `std::unordered_set<std::pair<NodeId, NodeId>, PairHash>` (using 64-bit splitmix/FNV combining on both full 64-bit `NodeId`s).
- Add a regression test in `project_insight/tests/analysis/` verifying `materialize_edges()` with high-bit 64-bit `NodeId`s (`(1ULL << 32) | 1`, `(2ULL << 32) | 1`).

### 3.2 Enrich `src/verify/graph_lower.cpp`
All additions are strictly additive so every existing analysis (`UninitializedVariableProblem`, `TaintAnalysisProblem`, `TypestateProblem`, `ConcurrencyAnalyzer`, `SMTPathVerifier`, `SDGSlicer`) keeps its exact existing graph structure:

1. **LCP (`LCPProblem`) Lowering:**
   - Whenever `let` or `set` assigns an integer constant `c` (`IntLit`) or affine expression `a * var + b` (`Add`/`Sub`/`Mul` of a `VarRef` and `IntLit`s, including `x + k`, `x - k`, `k * x`, `k * x + b`, `0 + x`, `var` copy `1 * var + 0`), emit a `DataKind::StoreExpr` node attached to the active `BasicBlock` via `bb --CONTAINS--> store_expr` with:
     - `elem_idx` (monotonic per-block statement order)
     - `lcp_target_var` = `std::to_string(target_var_node_id)`
     - `lcp_kind` = `"const"` (with `lcp_const = std::to_string(c)`) or `"affine"` (with `lcp_coeff = std::to_string(a)`, `lcp_const = std::to_string(b)`, `lcp_source_var = std::to_string(src_var_node_id)`)
     - `EdgeKind::MEM_STORE` from `store_expr -> target_var_node_id`
   - For `Call` statements with a destination `let`/`set` LHS variable, set `lhs_var = std::to_string(lhs_var_id)` on the `DataKind::CallSite` node, and for constant integer arguments set `param_const_<idx>` on `CallSite`. For constant integer `Return` statements, set `return_const` on `FunctionExit`.

2. **Context-Sensitive Alias, MemorySSA & SVFG Lowering:**
   - **Allocations (`DataKind::AllocationSite`):** Emit `AllocationSite` nodes for `BoxNew`, `VecNew`, `BufAlloc`, and `StructInit` (owned heap/aggregate allocations), attached to the active `BasicBlock` via `bb --CONTAINS--> alloc_node` with `EdgeKind::POINTS_TO` from LHS variable to `alloc_node` and `alloc_kind` attribute (`"box"`, `"vec"`, `"buf"`, `"struct"`).
   - **Loads (`DataKind::LoadExpr` + `EdgeKind::MEM_LOAD`):** For `FieldGet`, `Deref`, `SliceIndex`, `VecGet`, `BufLoad`, `AtomicLoad`, and `GlobalVar` reads, emit a `LoadExpr` node contained by the active `BasicBlock` (`bb --CONTAINS--> load_expr`) with `EdgeKind::MEM_LOAD` to the base/global variable node (carrying `EdgePayload::field_name` for struct fields and `elem_idx`).
   - **Stores (`DataKind::StoreExpr` + `EdgeKind::MEM_STORE`):** For `FieldSet`, `DerefAssign`, `SliceSet`, `VecSet`, `BufStore`, `AtomicStore`, `AtomicFetchAdd`, `AtomicCas`, and `GlobalVar` writes, emit a `StoreExpr` node contained by the active `BasicBlock` (`bb --CONTAINS--> store_expr`) with `EdgeKind::MEM_STORE` to the target variable/global node (carrying `EdgePayload::field_name` for struct fields and `elem_idx`).
   - **Call-Site Context:** Ensure `CALLS`, `PARAM_BINDING`, and `RET_FLOW` edges carry `EdgePayload::context_kind = ContextKind::CallSite` and `EdgePayload::context_id = cs_node`, and connect `callee_ret_var -> caller_lhs_var` via `RET_FLOW` when the callee returns a tracked variable so `ContextSensitiveAliasAnalysis` and `SparseValueFlowGraph` connect interprocedurally without breaking existing `target_exit -> call_bb` ICFG edges.
   - **ModRef Global Visibility:** Direct `MEM_LOAD` / `MEM_STORE` from `BasicBlock`-contained `LoadExpr`/`StoreExpr` to `SymbolKind::GlobalVar` (in addition to existing `global_data_shadow_` `DFG` edges) ensures `ModRefClusterer` sees atomic and lock-protected global accesses.

---

## 4. Dedicated Zero-LLVM Module: `include/telos/graph_gates.hpp` & `src/verify/graph_gates.cpp`

To keep `src/verify/verifier.cpp` focused and each analysis independently testable, all Milestone B1 logic lives in a dedicated module in `telos_verify`:

```cpp
namespace telos {

struct GraphGateOptions {
    bool enable_insight_deep_analysis = true;
    bool strict_constant_time = true;
    bool strict_mutual_recursion = true;
    bool strict_lock_hazards = true;
    bool strict_lock_alloc = false;
    bool strict_hot_loop_hazards = false;
    size_t max_stack_depth = 0;       // 0 = report-only
    size_t max_modref_clusters = 0;   // 0 = report-only
};

struct ProvenanceFinding {
    std::string module_name;
    std::string fn_id;
    std::string alloc_kind;
    std::string json_path;
    std::string recommended_type;
    bool escapes_scope = false;
    bool has_shared_ownership = false;
    bool is_read_only = false;
};

struct HotLoopHazardInfo {
    std::string module_name;
    std::string fn_id;
    std::string json_path;
    std::string hazard_kind;  // "alloc" | "io" | "ffi" | "lock" | "thread"
    std::string detail;
};

struct GraphGateSummary {
    size_t lcp_constants_found = 0;
    size_t lcp_branches_pruned = 0;
    size_t alias_edges_materialized = 0;
    size_t memory_ssa_annotations = 0;
    size_t svfg_edges_materialized = 0;
    size_t cdg_edges_materialized = 0;
    size_t constant_time_fns_verified = 0;
    size_t constant_time_violations = 0;
    size_t mutual_recursion_sccs = 0;
    size_t lock_hazards = 0;
    size_t hot_loop_hazards = 0;
    size_t max_call_depth = 0;
    size_t modref_cluster_count = 0;
    std::vector<ProvenanceFinding> provenance_findings;
    std::vector<HotLoopHazardInfo> hot_loop_findings;
    // Per-function LCP-proven integer constants: fn_id -> (var_name -> int64_t)
    std::unordered_map<std::string, std::unordered_map<std::string, int64_t>> lcp_fn_constants;
    // Per-function non-aliasing pairs for VC prover mut_ref havoc narrowing:
    // fn_id -> set of variable names proven NOT to alias any mut_ref arg passed to callees.
    std::unordered_map<std::string, std::unordered_set<std::string>> vc_non_aliased_locals;
    // Mutual-recursion SCC membership so TelosVcProver checks intra-SCC decreases edges:
    // fn_id -> set of peer fn_ids in the same non-trivial SCC.
    std::unordered_map<std::string, std::unordered_set<std::string>> mutual_recursion_peers;
};

struct GraphGateOutcome {
    bool ok = true;
    GraphGateSummary summary;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

[[nodiscard]] GraphGateOutcome run_module_graph_gates(
    const TelosModule& mod,
    const ImportedSymbolTable* imports,
    insight::InsightGraph& graph,
    const std::unordered_map<insight::NodeId, std::string>& node_to_jp,
    const std::unordered_map<std::string, insight::NodeId>& fn_entry_nodes,
    const GraphGateOptions& opts);

[[nodiscard]] GraphGateOutcome run_workspace_graph_gates(
    const std::vector<TelosModule>& ordered_modules,
    const std::unordered_map<std::string, ImportedSymbolTable>& import_tables,
    insight::InsightGraph& graph,
    const std::unordered_map<insight::NodeId, std::string>& node_to_jp,
    const std::unordered_map<std::string, insight::NodeId>& fn_entry_nodes,
    const GraphGateOptions& opts);

}  // namespace telos
```

### 4.1 Execution Pipeline Inside `run_*_graph_gates`

#### Stage 1: Insight Deep-Analysis Bundle
1. Build `insight::InterproceduralCFG icfg(graph)`.
2. Run `insight::LCPProblem lcp(graph, icfg)` + `insight::IDESolver<LCPFact, LCPValue> lcp_solver(lcp, icfg)` → extract constants per function (`collect_function_constants`), populate `lcp_constants_found` and `lcp_fn_constants`.
3. Run `insight::ContextSensitiveAliasAnalysis cs_alias(graph)` → call `cs_alias.materialize_edges(graph)` → record `alias_edges_materialized`.
4. Run `insight::MemorySSA mem_ssa(graph, cs_alias)` → record `memory_ssa_annotations`.
5. Run `insight::SparseValueFlowGraph svfg(graph, cs_alias, mem_ssa)` → call `svfg.materialize_vfg_edges(graph)` → record `svfg_edges_materialized`.
6. Run `insight::ControlDependenceAnalysis cdg(graph)` → call `cdg.materialize_edges(graph)` → record `cdg_edges_materialized`.
7. Run `insight::ProvenanceAnalyzer prov` over every `DataKind::AllocationSite` node → populate `provenance_findings`.
8. Run `insight::ModRefClusterer clusterer` → compute `modref_cluster_count`. If `opts.max_modref_clusters > 0 && modref_cluster_count > opts.max_modref_clusters`, emit `CouplingBudgetExceeded` error.

#### Stage 2: Feed-Forward Precision Into `TelosVerifier` & `TelosVcProver`
1. **LCP Dead-Branch Pruning (`verifier.cpp`):** Before spawning Z3 SMT path checks for a branch condition `(cmp (var x) (i64 k))`, if LCP proved `x == c` at the branch node (via `collect_constants(lcp_solver, branch_node)`), evaluate the constant comparison immediately — marking the impossible arm dead (when `strict_dead_branches`) or skipping redundant Z3 solver work and incrementing `lcp_branches_pruned`.
2. **SVFG / CSAlias `mut_ref` Havoc Narrowing (`vc_prover.cpp`):** When a function passes `(mut_ref target_var)` to a callee, `TelosVcProver` currently havocs `target_var` (and conservatively havocs mutable locals that might alias through raw pointers/refs). Using `cs_alias.alias(local_node, arg_node) == AliasResult::NoAlias` + `!svfg.can_flow_to(...)`, `vc_non_aliased_locals` preserves Z3 equality facts for provably disjoint locals across `mut_ref` / FFI calls.

#### Stage 3: Constant-Time & Secret Implicit-Flow CDG Gate (`strict_constant_time = true`)
- **Secret Taint Sources:**
  1. For any function with `fn.constant_time == true`:
     - If one or more params have `param.secret == true`, those params are secret; remaining params (e.g. public lengths or configuration flags) are public.
     - If NO param has `param.secret == true`, **all** params of that function are secret.
  2. For *any* function (even `constant_time == false`):
     - Any param with `param.secret == true` is secret.
     - Any return value of a call to a `TaintRole::Source` function or a callee returning a secret-dependent value (interprocedural secret summary) is secret.
  3. **Public Metadata Exception:** `SliceLen(s)` and `VecLen(v)` return public length metadata even when the contents of `s`/`v` are secret (so constant-time functions like `lithos_sigv4_ct_eq` can legitimately validate `len(a) == len(b)` before running the branchless byte-comparison loop). Indexing `SliceIndex(s, i)` or `VecGet(v, i)` on a secret slice/vec yields a **secret** value.
- **Propagation:**
  - Dataflow propagation within each function (over expressions, `let`, `set`, `cast`, unary/binary ops, `struct_init`, `field_get`, `field_set`, `enum_init`, `deref`) AND across graph `DFG` / `VFG_DEF_USE` / `VFG_PARAM` / `VFG_RET` edges (fixed-point worklist across functions in the module/workspace).
  - Cross-module: checks `ImportedSymbolTable` `ExportedFuncSig` for imported `constant_time` / `secret` signatures.
- **Violations Rejected (fail-closed when `opts.strict_constant_time`):**
  1. **Secret-Dependent Control Flow (`ConstantTimeViolation` in `constant_time` fn, `SecretImplicitFlow` in non-`constant_time` fn):**
     - Any `if`, `while`, `match`, or short-circuit `and`/`or` whose condition expression depends on a secret value — cross-checked against `ControlDependenceAnalysis` (`cdg.get_controlled_nodes(branch_node)` non-empty or controlling a `Return`/mutation/side-effect).
     - Note: A non-branching `select` / bitwise expression (e.g. `(ret (cast i32 (eq (var diff) (u32 0))))`, XOR/OR/AND/masking) is explicitly **allowed** because it executes constant-time branchless instructions (`icmp` + `zext`/`cmov`) without control-flow divergence.
  2. **Secret-Dependent Memory Indexing (`ConstantTimeViolation` / `SecretImplicitFlow`):**
     - Any `SliceIndex`, `SliceSet`, `VecGet`, `VecSet`, or `BufLoad`/`BufStore` offset expression that depends on a secret value (prevents cache-timing table lookup leaks).
  3. **Variable-Time Division/Remainder on Secrets (`ConstantTimeViolation`):**
     - Inside a `(constant_time true)` function, any `Div` or `Rem` whose operand depends on a secret value (hardware integer division is variable-time on x86_64/ARM64).
- **Direct Call Enforcement:** Calling a non-`constant_time` function with a secret argument inside a `(constant_time true)` function either analyzes the callee interprocedurally (if local/in-workspace) or rejects if it is an opaque `extern` FFI call (`ConstantTimeViolation`).

#### Stage 4: Mutual Recursion SCC Gate (`strict_mutual_recursion = true`)
- Build directed call graph over all functions in the module (or across the entire workspace in `run_workspace_graph_gates`, excluding `TestDecl` harnesses).
- Run Tarjan's Strongly Connected Components algorithm.
- For every SCC with `|SCC| >= 2` (mutual recursion cycle such as `A → B → A`):
  - Increment `summary.mutual_recursion_sccs`.
  - Check that **every** function `f` in the SCC declares `f.decreases_expr.has_value()`.
  - If any function in the SCC lacks a `decreases` measure, emit fail-closed diagnostic `MutualRecursionNoTermination` pointing to the function's `json_path` and listing the full cycle (`A -> B -> A`).
  - If all functions in the SCC declare `decreases`, populate `summary.mutual_recursion_peers[f.id]` so `TelosVcProver` verifies both `decreases >= 0` at entry AND `callee_decreases(args) < caller_decreases` at every intra-SCC call site (reusing the exact same Z3 termination infrastructure already used for direct self-recursion!).
- *(Direct self-recursion `|SCC| == 1` with self-edge continues to be verified by `TelosVcProver`'s existing `decreases` check.)*

#### Stage 5: Lock-Hold Hazard Gate (`strict_lock_hazards = true`)
- Compute transitive effect closure `transitive_effects[fn_id]` and transitive acquired lock set `transitive_locks[fn_id]` across the call graph (fixed-point propagation; `extern` functions contribute their declared `effects`).
- Walk every `StmtKind::WithLock` body (and nested statements/expressions/calls inside it):
  1. **Blocking / External Effects Under Lock (`LockHoldHazard`):** If any direct statement or transitive callee inside `with_lock` has `EffectBits::Io`, `EffectBits::Ffi`, or `EffectBits::Thread` (`spawn`/`join`), emit fail-closed `LockHoldHazard` with the exact offending call chain and `json_path`.
  2. **Self-Deadlock / Nested Same-Lock Acquisition (`LockHoldHazard`):** If the body of `with_lock(L)` directly or transitively acquires the same lock `L` again, emit fail-closed `LockHoldHazard` (`"Re-acquiring non-reentrant lock while already held"`).
  3. **Optional Allocation Under Lock (`strict_lock_alloc = false`):** If `EffectBits::Alloc` occurs under lock, record in `lock_hazards` telemetry when `strict_lock_alloc` is enabled and emit `LockHoldHazard` only when `opts.strict_lock_alloc == true`.

#### Stage 6: Static Stack-Depth & Hot-Loop Hazard Budgets
1. **Static Stack Depth:**
   - Condense the call graph into its DAG of SCCs.
   - Compute longest path length (`max_call_depth`, counting 1 per function frame) along the DAG; if an unproved cycle exists, `MutualRecursionNoTermination` already failed the gate (if a proved mutual-recursion SCC exists, add a conservative sentinel penalty or report the DAG depth + SCC note).
   - Always record `summary.max_call_depth`. If `opts.max_stack_depth > 0 && summary.max_call_depth > opts.max_stack_depth`, emit `StackDepthBudgetExceeded`.
2. **Hot-Loop Hazards:**
   - Walk every `StmtKind::While` body; inspect direct operations and transitive callees for `EffectBits::Alloc`, `EffectBits::Io`, `EffectBits::Ffi`, `EffectBits::Lock`, and `EffectBits::Thread`.
   - Record every finding in `summary.hot_loop_findings` and increment `summary.hot_loop_hazards`.
   - If `opts.strict_hot_loop_hazards == true`, emit `HotLoopHazard` diagnostics for each finding.

---

## 5. `TelosVerifyOptions`, `TelosVerificationReport`, CLI & MCP Wiring

### 5.1 `TelosVerifyOptions` (`include/telos/verifier.hpp`)
Add:
```cpp
bool strict_constant_time = true;
bool strict_mutual_recursion = true;
bool strict_lock_hazards = true;
bool strict_lock_alloc = false;
bool strict_hot_loop_hazards = false;
size_t max_stack_depth = 0;
size_t max_modref_clusters = 0;
```

### 5.2 `TelosVerificationReport` (`include/telos/verifier.hpp`)
Add:
```cpp
size_t lcp_constants_found = 0;
size_t lcp_branches_pruned = 0;
size_t alias_edges_materialized = 0;
size_t memory_ssa_annotations = 0;
size_t svfg_edges_materialized = 0;
size_t cdg_edges_materialized = 0;
size_t constant_time_fns_verified = 0;
size_t constant_time_violations = 0;
size_t mutual_recursion_sccs = 0;
size_t lock_hazards = 0;
size_t hot_loop_hazards = 0;
size_t max_call_depth = 0;
size_t modref_cluster_count = 0;
std::vector<ProvenanceFinding> provenance_findings;
std::vector<HotLoopHazardInfo> hot_loop_findings;
```

### 5.3 CLI & MCP Flags
- CLI (`src/cli/main.cpp`, `src/cli/cli_workspace.cpp`):
  - `--no-constant-time`, `--no-mutual-recursion`, `--no-lock-hazards`, `--strict-lock-alloc`, `--strict-hot-loops`, `--max-stack-depth <N>`, `--max-coupling <N>` supported on `telos verify`, `telos ws verify`, and `telos ws patch`.
  - JSON verification report emits a `"graph_gates"` object containing all telemetry counters plus `provenance_findings` and `hot_loop_findings`.
- MCP (`src/cli/mcp_server.cpp`):
  - Expose optional boolean/integer parameters `strict_constant_time`, `strict_mutual_recursion`, `strict_lock_hazards`, `strict_lock_alloc`, `strict_hot_loop_hazards`, `max_stack_depth`, `max_modref_clusters` on `telos_verify`, `telos_ws_verify`, and `telos_ws_patch`.

### 5.4 Proof Cache Compatibility
- Bump `TelosVcProver` proof cache version prefix from `telos.proof.v2` to `telos.proof.v3` whenever `mutual_recursion_peers` or `vc_non_aliased_locals` participate in verification, so stale v2 entries never skip intra-SCC `decreases` verification.

---

## 6. Real-World Ecosystem Proof (`project_lithos`)

Update `/home/darkfell/dev/project_lithos/telos/modules/lithos_sigv4.telos` and `/home/darkfell/dev/project_lithos/telos/modules/lithos_digest.telos`:
- Bump `ir_version` to `13` on those two modules.
- Annotate `lithos_sigv4_ct_eq` and `lithos_digest_ct_eq` with `(constant_time true)`.
- Replace their trailing secret-dependent branch:
  ```lisp
  (if (eq (var diff) (u32 0))
    (then (ret (i32 1)))
    (else (ret (i32 0))))
  ```
  with strictly branchless:
  ```lisp
  (ret (cast i32 (eq (var diff) (u32 0))))
  ```
- Verify `project_lithos/telos` with `telos ws verify` and run `project_lithos` CTests to prove zero regressions and real constant-time certification on production crypto kernels.

---

## 7. Verification & Testing Plan

1. **`project_insight` unit test:** Add high-64-bit `NodeId` test for `ControlDependenceAnalysis::materialize_edges()` and run `project_insight` CTest suite.
2. **`test_telos_ir`:** Round-trip S-expr / JSON / Lite3 tests for `ir_version 13` (`constant_time`, `ParamDecl::secret`), `ir_version < 13` rejection diagnostic, monomorphization preservation, and `interface_sha256` sensitivity.
3. **`test_telos_graph_gates` (new CTest linked against `telos_verify` only):**
   - `ldd` check confirming **zero LLVM** symbols/libraries in `test_telos_graph_gates`.
   - Insight wiring tests asserting non-zero `lcp_constants_found`, `alias_edges_materialized`, `memory_ssa_annotations`, `svfg_edges_materialized`, `cdg_edges_materialized`, `modref_cluster_count`, and `provenance_findings` on lowered Telos modules.
   - LCP dead-branch pruning test (`lcp_branches_pruned > 0`).
   - SVFG/CSAlias `mut_ref` havoc narrowing test (disjoint local fact preserved across `mut_ref` call in Z3).
   - Constant-time positive test (branchless XOR-OR loop + public `slice_len` check passes with `constant_time_fns_verified == 1`).
   - Constant-time negative tests: (a) secret branch inside `constant_time` fn, (b) secret-indexed lookup table (`slice_index`), (c) secret `div`/`rem`, (d) `secret` param causing implicit flow in a non-`constant_time` fn, (e) interprocedural secret flow into helper branch, (f) `--no-constant-time` bypass flag.
   - Mutual recursion SCC tests: (a) unproved `A -> B -> A` cycle rejected (`MutualRecursionNoTermination`), (b) `A -> B -> A` with valid joint `decreases` accepted & Z3-verified, (c) `A -> B -> A` with non-decreasing measure rejected by Z3!
   - Lock-hold hazard tests: (a) direct `io`/`ffi`/`thread` inside `with_lock` rejected, (b) transitive callee with `io`/`ffi` called from `with_lock` rejected, (c) nested acquisition of the same lock rejected, (d) clean lock body passes, (e) `strict_lock_alloc = false` vs `true`.
   - Engineering budget tests: `max_stack_depth`, `strict_hot_loop_hazards`, `max_modref_clusters`.
4. **Full regression:**
   - All `project_telos` non-self-host CTests (21/21 PASS, 0 warnings).
   - `telos ws verify` across `project_morphe`, `project_morphekv`, `project_morphekvg`, `project_dendron`, `libconveyor`, and `project_lithos` (ensuring zero false positives on existing verified workspaces + constant-time certification on LithOS SigV4/Digest!).
