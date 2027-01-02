<p align="center">
  <img src="docs/assets/telos-logo.jpeg" alt="Project Telos — Zero-Human-Review AST-to-LLVM Synthesis Compiler" width="100%" />
</p>

# Project Telos

**Zero-Human-Review AST-to-LLVM Synthesis Compiler**

Project Telos is a proof-carrying compiler and agent synthesis runtime that replaces flat text source files with a typed, graph-native Intermediate Representation (**IR**) compiled directly to native machine code via LLVM 18—with **zero C/C++ text source files and zero Clang dependency** in the compiler itself.

---

## Operating Thesis

Traditional text-based programming languages force humans and AI agents to collaborate through flat UTF-8 text files—creating syntax toil, merge conflicts, fragile line-based diffs, and a human code-review bottleneck that caps engineering velocity.

Project Telos separates **intent** from **implementation**:

1. **Humans and AI collaborate on contracts, types, module boundaries, and security policies** (multi-module `import`s, zero-config bundled `stdlib/` (`telos_bytes`, `telos_hashmap`, `telos_btree`), `public`/`private` visibility, qualified `alias::symbol` references, static algebraic types `struct` (with `(align N)`, `(linear true)`, `(repr c)`), `enum`, `result<T,E>`, numeric & bitwise primitives `u32`/`u64`/`f32`/`f64`/`cast`/`bitcast`, bounds-tracked `slice<T>` & `mut_slice<T>`, owned zero-copy memory `box<T>`/`buf<T>`/`stack_buf<T,N>`/`arena`/`vec<T>` with deterministic LIFO RAII drops, lexical affine ownership/borrowing `own`/`ref`/`mut_ref`/`handle`/`linear_handle`, concurrency & systems primitives `GlobalDecl`/`mutex<T>`/`rwlock<T>`/`condvar`/`arc<T>`/`atomic<T>`/`fn_ptr`/`thread_handle<R>`/`with_lock`/`with_read_lock`/`with_write_lock`/`spawn`/`join`, C-FFI interop `var_addr_mut`/`raw_ptr_*`/`sizeof_type`, effect capabilities, taint/typestate annotations, formal `requires`/`ensures` contracts, inductive `while` loop `invariant`/`decreases` clauses, bounded recursion `decreases`, and first-class `test` declarations).
2. **Implementation is synthesized directly as a canonical Abstract Syntax Tree (AST)** (`TelosModule`, `ir_version: 1..11`, including zero-overhead monomorphized generics `type_params` / `type_param` / `type_app` / `type_args`), represented losslessly in Draft-2020-12 JSON, compact bijective S-expressions, and binary Lite3 buffers.
3. **Every module passes a type-enforced pre-commit verification barrier before code generation**:
   - `TelosTypeChecker` validates scopes, numeric/bitwise/`cast` rules, algebraic types, exhaustive `match` arms, `GlobalDecl` initializers, `DataRaceHazard` rejection for `mut_ref`/`mut_slice` crossing `spawn`, definite returns, literal divide-by-zero, contract/loop/test well-formedness, and transitive effect containment (`callee.effects ⊆ caller.effects`, including `thread` and `lock`), emitting machine-actionable `RepairDiagnostic`s with JSONPath locations and edit-distance candidates.
   - `TelosBorrowChecker` enforces lexical affine ownership, scoped borrowing, `buf<T>`/`box<T>` drop lifetimes, thread-handle join-before-exit discipline, and scoped-spawn borrow soundness (`UseAfterMove`, `UseAfterMoveInLoop`, `BorrowConflict`, `MoveOutOfBorrow`, `EscapingBorrow`, `UnjoinedThread`, `SpawnedBorrowConflict`, `CannotMoveGlobal`), proving aliasing and concurrency soundness without garbage collection.
   - `GraphLowerer` deterministically lowers `TelosModule` into `project_insight`'s coupled **Control Flow Graph (CFG)** + **Data Flow Graph (DFG)** (`InsightGraph`), including lock acquisition/release edges, spawn/join concurrency edges, and shared global accesses.
   - `insight_analysis` runs **IFDS** uninitialized-variable tracking, **IFDS Taint** (`source` → `sink` / `sanitizer` enforcement), **IDE Typestate** (`open` → `use` → `close` leak/double-close/use-after-close enforcement), **Stage 3c `insight::ConcurrencyAnalyzer`** (`DeadlockCycle` AB/BA lock-order inversion, interprocedural `DoubleLock`, and unsynchronized `DataRaceHazard` → `ConcurrencyViolation`), **SMT** branch-feasibility proofs via **Z3**, and whole-graph dead-code analysis.
   - `TelosVcProver` runs modular Z3 bitvector (`bv32`/`bv64`/`bv8`) & IEEE-754 floating-point (`f32`/`f64`) contract verification (`requires`/`ensures`), shift-range (`ShiftOutOfRange`) and float-to-int cast-range (`FloatCastOutOfRange`) safety proofs, aggregate (`struct`/`enum`/`result`) and `slice<T>`/`mut_slice<T>`/`buf<T>` bounds proofs (`SliceOutOfBounds`), signed overflow and divide-by-zero safety proofs, and inductive `while`-loop verification (`invariant` + `decreases`), returning concrete JSON counterexample witnesses on any failure.
   - `TelosTestEngine` audits declared tests for contract soundness ($T \models S$) and enumerates feasible CFG paths via Z3 to measure and enforce path-completeness (`--require-path-complete`, reporting `paths_truncated` honestly).
   - `TelosMutator` + `audit_mutations_jit` performs deterministic single-site semantic AST mutation with Z3 equivalent-mutant filtering, contract-kill checks, ORC JIT test evaluation, and concrete distinguishing-input **`SpecAmbiguity`** escalation (`--require-zero-spec-ambiguity` / `telos mutate`).
   - Only passing modules can construct a `VerifiedTelosModule` (enforced at C++ compile time via private constructor + `friend class TelosVerifier`) and receive a cryptographically sealed `ExecutableBundle` (HMAC-SHA256 by default).
4. **Only `VerifiedTelosModule` instances reach LLVM 18**, which emits **proof-powered IR attributes** (`noalias nonnull` on `mut_ref<T>`, `readonly nonnull` on `ref<T>`, `add`/`sub`/`mul nsw` on overflow-proved signed arithmetic, wrapping unsigned `u32`/`u64` ops, IEEE-754 `f32`/`f64` ops, `getelementptr inbounds` with zero inner-loop bounds branches on verified slices/buffers, deterministic LIFO `free`/`pthread_mutex_destroy` drops, inline LLVM 18 hardware atomics `load atomic`/`store atomic`/`atomicrmw add`/`cmpxchg`, inline `pthread_mutex_lock`/`unlock` with early-return unlock cleanup, zero-malloc stack-trampoline `pthread_create`/`pthread_join`, and `memory(none)` + `willreturn` + `nounwind` on verified `Pure` functions) with **zero custom Telos runtime library**, compiling straight to in-process **ORC JIT** execution, **AOT** native **ELF** binaries (`-O0`/`-O2`/`-O3`, `--cpu`, `-pthread`), relocatable `.o` objects, LLVM IR (`.ll`), and C ABI headers (`.h`).
5. **Every code modification is a speculative `TelosPatch` or multi-module `WorkspacePatch` (or graph-native `telos_refactor` operation)**, backed by a persistent content-addressed `l3kvg` workspace store (`.telos_ws/`), analyzed with **System Dependence Graph (SDG)** forward/backward slicing (`SDGSlicer`) for blast-radius containment, accelerated by content-addressed per-function Z3 proof caching and incremental `.o` object caching, and rolled back automatically with zero disk or database mutations on any verification failure.

---

> **What "verified" means here.** `telos ws verify` proves every function memory/bounds-safe and terminating. Functional correctness is proven only where a function carries `ensures` postconditions; `telos ws explain` rates each contract `strong`, `partial`, or `unconstrained`. Across the downstream stack, 13% of Telos functions are `strong` today. Stack-wide claims: [ASSURANCE.md](https://github.com/jasoncoposky/project_dendron/blob/main/docs/ASSURANCE.md).

## Ecosystem Architecture

Project Telos is part of a unified zero-copy data, compute, verification, and visualization stack—with zero-breakage strangler aliases preserving legacy CMake targets and C++ namespaces:

| Component | Legacy / Repo Name | Role in the Stack |
| :--- | :--- | :--- |
| **Morphe** | `lite3-cpp` (`morphe::morphe`, `<morphe/morphe.hpp>`) | Telos-verified, zero-copy mutable B-tree binary format. **`main` now runs 100% on 8 Z3-verified Telos modules (Waves 1–4, 1,801 VCs, 33/33 path-complete tests)** with legacy C++ archived on branch `cpp` and `LITE3CPP_USE_TELOS=OFF` fallback preserved. |
| **MorpheKV** | `L3KV` (`morphekv::engine`, `<morphekv/morphekv.hpp>`) | Persistent geo-distributed key-value store with direct append-only WAL & zero-copy shard scans |
| **MorpheKVG** | `l3kvg` (`morphekvg::engine`, `<morphekvg/morphekvg.hpp>`) | Federated sharded property graph mesh with bifurcated native adjacency substrate (backing `.telos_ws/`) |
| **Dendron** | `project_dendron` | Zero-allocation active-data compute substrate: AST/bytecode VM, zero-copy lenses, Active Objects & `dendron_synth` |
| **Insight** | `project_insight` | Generalized code indexer, CFG/DFG/SDG static analysis (IFDS/IDE/Concurrency), and C++ → Telos migration bridge |
| **Lithos** | `project_lithos` | Split-plane data management control plane with Merkle dataset versioning, POSIX/S3/iRODS access & policy sets |
| **Telos** | `project_telos` (**v1.0.0 GA**) | Proof-carrying AST-to-LLVM 18 synthesis compiler, Z3/IFDS/borrow verification engine, verified `stdlib/`, external C-library linker & `--emit-shared` (zero Clang dependency) |
| **Prisma** | `project_prisma` | Standalone ESM multi-lens `<prisma-canvas>` Web Component & Interactive Visual Programming Studio (L0 Workspace -> L1 Module -> L2 Nested Blockly) with live MorpheKVG CDC & real `telos` Z3 verification |
| **Conveyor** | `libconveyor` (`main`, legacy C++ on `cpp`) | Zero-copy asynchronous I/O buffering library — **100% pure-Telos runtime (9 Z3-verified modules, zero C++ core, 11/11 CTests)** with C11/C++20 ABI parity |

---

## Architecture

```mermaid
flowchart TB
    AGENT["AI Agent / Human<br/>(JSON-Schema AST, Bijective S-Expr, or Antigravity Plugin)"]

    subgraph Telos["project_telos v1.0.0 GA (Zero Clang Dependency · Zero Custom Runtime)"]
        IR["telos_ir<br/>• TelosModule v1–v11: Generics, Imports, Visibility, u32/u64/f32/f64, Struct(align/linear/repr c)/Enum/Result,<br/>  Slice/MutSlice/SubSlice/SliceCopy/SliceLoad(LE/BE/U16), Box/Buf/StackBuf/Arena/Vec, GlobalDecl, Mutex/RwLock/CondVar/Arc/Atomic/FnPtr,<br/>  C-FFI Out-Params (var_addr_mut, raw_ptr_offset/load/store, sizeof_type) &amp; Bounded Recursion<br/>• Canonical Lite3 / JSON + Bijective S-Expr Codecs + Owner-Scoped Monomorphizer + Module DAG &amp; interface_sha256<br/>• TelosTypeChecker (Cross-Module, Algebraic, Effects) + TelosBorrowChecker (Affine, Linear, Scoped Reborrow, Send/Sync)"]
        VER["telos_verify (Zero LLVM · Zero L3KVG)<br/>• GraphLowerer: Single-Module &amp; Whole-Workspace Stitched InsightGraph (CFG + DFG + Lock/Thread Edges)<br/>• Pre-Commit Barrier: IFDS Uninit &amp; Taint + IDE Typestate + Stage 3c ConcurrencyAnalyzer<br/>  (Cross-Module DeadlockCycle / DoubleLock / DataRaceHazard) + Z3 SMT + GraphStats + SDGSlicer<br/>• TelosVcProver (Modular Cross-Module Contracts, var_addr_mut Havoc Soundness, Bounded Recursion &amp; IVcProofCache) + TelosTestEngine + TelosMutator<br/>• Speculative apply_and_verify_patch() &amp; VerifiedWorkspace + Sealed ExecutableBundle ('telos.ir.v1')"]
        REF["telos_refactor (Zero LLVM · Zero L3KVG)<br/>• Graph-Native Transactional Refactoring: rename_symbol, move_symbol, extract_function,<br/>  inline_function, dead_code_elimination &amp; advisory modref_cluster (ModRefClusterer)"]
        WS["telos_workspace (Zero LLVM · Isolates l3kvg)<br/>• Git-Tracked telos.workspace.json + telos.lock + .telos/.telos.json &lt;-&gt; Git-Ignored .telos_ws/l3kvg<br/>• Zero-Config Bundled stdlib/ Auto-Resolution (telos_bytes, telos_hashmap, telos_btree) &amp; Cross-Workspace Dependencies<br/>• Live MorpheKVG ZMQ CDC Event Publishing + Content-Addressed Z3 &amp; .o Cache + Transactional WorkspacePatch"]
        LLVM["telos_llvm (LLVM 18.1 · Zero L3KVG)<br/>• Type-Enforced Barrier: Accepts ONLY VerifiedTelosModule or VerifiedWorkspace<br/>• Proof-Powered IR: noalias/nonnull/readonly, nsw, inbounds GEP, willreturn, LIFO RAII Drops<br/>• Whole-Workspace LLVM LTO (--lto): Merged IR + Internalization + Cross-Module Inlining<br/>• External C-Library Linking (-l/-L/--pkg-config/--link-obj), --emit-shared (.so), &amp; ORC LLJIT dlopen<br/>• Inline Hardware Atomics &amp; Zero-Malloc pthread Stack Trampolines + Unified C ABI .h"]
        CLI["telos 1.0.0 CLI (10 Subcommands incl. telos ws build/run/test/lock) &amp; Warm [mcp] --stdio MCP Server (17 Tools)"]

        IR --> VER
        VER --> REF
        VER --> WS
        REF --> WS
        VER --> LLVM
        WS --> CLI
        LLVM --> CLI
    end

    subgraph Deps["Shared Ecosystem Libraries"]
        DENDRON["project_dendron<br/>dendron_synth + dendron_smt_z3 + lite3-cpp"]
        INSIGHT["project_insight (INSIGHT_ANALYSIS_ONLY=ON)<br/>insight_graph + insight_analysis (Zero Clang / LLVM / L3KVG)"]
        L3KVG["l3kvg<br/>Persistent LSM KV + Property Graph Engine (Linked ONLY by telos_workspace)"]
        LLVM18["LLVM 18.1<br/>Core · Support · Target · Native · OrcJIT · Passes"]
    end

    AGENT <--> CLI
    DENDRON --> IR
    DENDRON --> VER
    INSIGHT --> VER
    L3KVG --> WS
    LLVM18 --> LLVM
```

---

## Prerequisites & Build Instructions

### Dependencies

- **C++20 compiler** (GCC 12+ or Clang 16+) and **CMake 3.25+**
- **LLVM 18.1** development libraries (`/usr/lib/llvm-18/lib/cmake/llvm`) — **NO Clang libraries required** (`project_telos` never calls `find_package(Clang)` and links zero Clang targets)
- **Z3** (`libz3-dev`), **nlohmann_json** (`nlohmann-json3-dev`), **system C linker (`cc`)**
- Sibling repositories in the same parent workspace:
  - `../project_dendron` (`dendron_synth`, `dendron_smt_z3`, `lite3-cpp`)
  - `../project_insight` (automatically configured with `-DINSIGHT_ANALYSIS_ONLY=ON` so only `insight_graph` and `insight_analysis` are built with **zero Clang/LLVM/L3KVG dependency**)
  - `../l3kvg` (linked exclusively by `telos_workspace` via prebuilt `libl3kvg_engine.a` / `libl3kv_engine.a`; custom path via `-DL3KVG_ROOT=...` or `L3KVG_ROOT` env var)
- Optional (only for the parity test in `test_telos_llvm`): `clang-18` and `objcopy`

### 2-Step Quick Start (`bootstrap.sh` / `CMakePresets.json`)

```bash
./bootstrap.sh --test
# Optional: install `telos`, bundled `stdlib/`, and `TelosConfig.cmake`:
./bootstrap.sh --install --prefix /usr/local
# Or using CMakePresets.json directly:
cmake --preset default && cmake --build --preset default && ctest --preset default
```

`bootstrap.sh` checks required host tools (`cmake`, `ninja`, `c++`, `llvm-18`, `z3`), builds with Ninja (`--debug`, `--test`, `--build-dir <dir>`, `--install`, `--prefix <dir>` supported), and prints the 1-line `export TELOS_ROOT=... PATH=...` snippet.

### Manual Configure, Build, and Test

```bash
cmake -S . -B build
cmake --build build -j"$(nproc)"
ctest --test-dir build --output-on-failure
```

Custom sibling paths can be passed via `-DDENDRON_DIR=/path/to/project_dendron`, `-DINSIGHT_DIR=/path/to/project_insight`, and `-DL3KVG_ROOT=/path/to/l3kvg`.

### Test Suites (`ctest` — 18 Suites)

| Test Target | Coverage |
|---|---|
| `test_telos_ir` | Bijective JSON ↔ Lite3 ↔ S-expr round-trips (v1–v11 including monomorphized generics `type_params`/`type_param`/`type_app`/`type_args`, owner-scoped cross-module specialization, depth/size limits, multi-module `ImportDecl`, `Visibility`, qualified `"alias::..."` references, numeric/bitwise/cast, `mut_slice`/`box`/`buf`/`stack_buf`/`arena`/`vec`, `GlobalDecl`/`mutex`/`rwlock`/`condvar`/`arc`/`atomic`/`fn_ptr`/`thread_handle`, `LegacyOrigin`), nesting depth bounds, `TelosTypeChecker` error matrix & edit-distance candidates |
| `test_telos_borrow` | `TelosBorrowChecker` lexical affine ownership, linear types (`linear_handle`, `(linear true)` structs), scoped reborrows, `buf<T>`/`box<T>`/`mutex<T>` drop lifetimes, `UnjoinedThread`, `SpawnedBorrowConflict`, `CannotMoveGlobal`, and exhaustive `Match` checking |
| `test_telos_verify` | `InsightGraph` CFG+DFG lowering, IFDS uninitialized variable tracking, Z3 SMT dead-branch detection with SSA versioning, `GraphStatsAnalyzer` dead-code gate, speculative `TelosPatch` rollback + `SDGSlicer` blast radius + O(1) rename, `telos.ir.v1` sealed bundle round-trip |
| `test_telos_vc` | Modular Z3 bitvector (`bv32`/`bv64`/`bv8`) contract verification (`requires`/`ensures`), `SignedOverflow` / `DivByZero` counterexample witnesses, inductive `while` loop `invariant`/`decreases` proofs, bounded recursion `decreases`, tautological postcondition checks, and cyclic contract guards |
| `test_telos_security` | Z3 `Struct`/`Enum`/`Result` & `slice<T>` bounds VCs (`SliceOutOfBounds` + witnesses), `insight_analysis` IFDS Taint (`TaintViolation`, multi-hop & sanitizer soundness), and IDE Typestate (`TypestateViolation`: `RESOURCE_LEAK`, `USE_AFTER_CLOSE`, `DOUBLE_CLOSE`) |
| `test_telos_concurrency` | Z3 bitwise/shift (`ShiftOutOfRange`), IEEE-754 `f32`/`f64` & float-to-int (`FloatCastOutOfRange`), `mut_slice`/`buf` bounds & mutation havoc VCs, and Stage 3c `insight::ConcurrencyAnalyzer` (`DeadlockCycle` AB/BA & interprocedural, `DoubleLock` through globals & `ref<mutex<T>>`, `strict_concurrency` toggle) |
| `test_telos_refactor` | Graph-native transactional refactoring: cross-module `rename_symbol` (with collision & `export_c` guards), `move_symbol` (with `ImportDecl` rewriting & cycle rejection), `extract_function` (free-var/effect/return inference), `inline_function` (capture-avoiding alpha-renaming & single-eval), workspace-wide `dead_code_elimination`, and advisory `modref_cluster` |
| `test_telos_workspace` | Persistent `l3kvg` workspace engine (`telos_workspace`): v5+ cross-module imports/visibility/cycle guards, cross-workspace `dependencies` & deterministic `telos.lock` generation/checking, modular cross-module Z3 contracts, cross-module IFDS Taint / IDE Typestate / Stage 3c `DeadlockCycle`, `L3KVGWorkspaceStore` persistence & `.telos_ws/` wipe + `sync()` re-hydration, content-addressed Z3 proof cache & fail-closed invalidation, transactional `WorkspacePatch` commit/rollback, and transitive `.o` cache keys |
| `test_telos_llvm` | Proof-powered LLVM 18 IR attributes (`noalias nonnull`, `readonly nonnull`, `nsw`, `inbounds` GEP, `willreturn`), `-O3`, v4–v7 multi-module incremental `.o` & whole-workspace `--lto` emission, ELF (`-pthread`) / static `.a` / unified C11+C++20 `.h` header linking & multi-module ORC LLJIT, C-harness parity vs. `clang-18 -O2`, and the **3-Layer Clang-18 vs. Telos Bit-for-Bit Parity Gate** |
| `test_telos_memory` | IR v7 zero-copy memory primitives: `stack_buf<T,N>`, bump `arena` (`arena_create`/`arena_alloc`/`arena_used`/`arena_cap`/`arena_reset`), struct/field `(align N)` cache-line layout, linear resources (`linear_handle`, `(linear true)` structs), and Z3 arena/alignment proofs |
| `test_telos_threads` | Real multi-threaded AOT ELF (`-pthread`) & ORC LLJIT execution: 4-thread shared `GlobalDecl` `mutex<i64>` (`4 × 25,000 = 100,000`), 4-thread lock-free `atomic_fetch_add` & `atomic_cas` (`100,000`), zero-malloc fork-join parallel `slice<i32>` sum (`500500`), local `ref<mutex<i64>>` + `pthread_mutex_destroy`, early `return` inside `with_lock`, and non-x86-64-Linux fail-closed guard |
| `test_telos_m9_runtime` | IR v8 runtime & systems primitives: `fn_ptr` indirect calls & null checks, `condvar` wait/wait-timeout/notify, `rwlock` (`with_read_lock`/`with_write_lock`), atomic `arc<T>` (`arc_new`/`arc_clone`/`arc_deref`/`arc_strong_count`), monotonic & realtime clocks |
| `test_telos_m10_runtime` | IR v9 runtime primitives: typed growable `vec<T>` (bounds-proved `vec_get`/`vec_borrow`/`vec_borrow_mut`/`vec_as_slice`), `arc_new_with_drop`, raw Arc handles (`arc_into_raw`/`arc_from_raw`/`arc_borrow_raw`/`arc_clone_raw`), `atomic_fetch_sub`/`atomic_swap`, `raw_ptr_as_slice`/`slice_as_raw_ptr`, `aligned_alloc_bytes`/`aligned_free_bytes`, `os_errno_get/set`, `cpu_count`, `thread_yield` |
| `test_telos_m11_runtime` | IR v10 byte/slice/Vec/endian/sleep primitives (`strz_as_slice`, `slice_cmp`, `slice_eq`, `slice_find_byte`, `slice_fill`, `vec_reserve`, `vec_extend_slice`, `vec_truncate`, `slice_load/store_u32/u64_be`, `slice_load/store_u16_le/be`, `thread_sleep_ns`), bounded recursion `decreases`, and full Z3 + native runtime verification of bundled `stdlib/` (`telos_bytes`, `telos_hashmap`, `telos_btree` — **236 VCs, 0 diagnostics**) |
| `test_telos_tests` | Test-to-contract soundness ($T \models S$), Z3 CFG path-completeness gate, ORC JIT test thunks & test synthesis (`clamp`, `sum_to`), and `Stmt::While` AOT C ABI parity vs. `clang-18 -O2` |
| `test_telos_mutation` | Semantic AST mutation engine, Z3 equivalent-mutant filtering, `KilledByContract` / `KilledByTest` (`ContractWeakness`) / `SpecAmbiguity` escalation with concrete distinguishing inputs and ORC JIT `orig_output` vs. `mutant_output` witnesses |
| `test_telos_e2e` | All 10 `telos` CLI subcommands (`telos 1.0.0`, full `telos ws` 10-action multi-module lifecycle, cross-workspace `dependencies`, `telos ws lock [--check]`, `telos ws run`, `--depfile` escaping + dependency propagation, incremental `.o` cache, `.telos_ws/` wipe + `sync`, `mutate`, `-O3`/`--cpu`, 4-thread ELF build & run), fail-closed keyed sealing policy, persistent `[mcp] --stdio` 17-tool warm workspace MCP loop, `cmake/TelosMacros.cmake` Ninja smoke test, `CMakePresets.json` / `bootstrap.sh`, and 5-skill Antigravity `plugin/telos/` integrity |
| `test_telos_m12_ga` | Telos 1.0.0 GA external C-library & IR v11 integration suite: IR v11 S-expr/JSON/Lite3 bijection, Z3 `var_addr_mut` havoc soundness (`PostconditionNotMet` on stale post-FFI assumptions) & `sizeof_type > 0`, **real host OpenSSL `libcrypto`** (`SHA256("abc")` via `--pkg-config libcrypto`), **real host `zlib`** (`compress2`/`uncompress` with `var_addr_mut` out-params in **both** ORC JIT `dlopen` and native `-l z` ELF), **`liberasurecode`-style** `(repr c)` + `uint8_t***` out-param C library linked into a Telos `--emit-shared` `.so` plugin loaded via `dlopen`/`dlsym`, and zero-config bundled `stdlib/` (`telos_bytes`) workspace import + manifest `build.link_libs` |

---

## Canonical `Hello, World!` Module

### Bijective S-Expression (`hello.telos`)

```lisp
(module "hello"
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))
  (fn "fn:main" (name "main") (export_c true) (params) (ret i32) (effects ffi io)
    (body
      (expr (call "extern:puts" (str_z "Hello, World!")))
      (ret (i32 0)))))
```

### Canonical JSON (`hello.json`)

```json
{
  "ir_version": 1,
  "module_name": "hello",
  "externs": [
    {
      "id": "extern:puts",
      "c_name": "puts",
      "params": [
        { "name": "s", "type": "str_z" }
      ],
      "ret_type": "i32",
      "effects": ["ffi", "io"]
    }
  ],
  "functions": [
    {
      "id": "fn:main",
      "name": "main",
      "export_c": true,
      "params": [],
      "ret_type": "i32",
      "effects": ["ffi", "io"],
      "requires": [],
      "ensures": [],
      "body": [
        {
          "kind": "expr",
          "expr": {
            "kind": "call",
            "callee_id": "extern:puts",
            "args": [
              { "kind": "lit_str_z", "value": "Hello, World!" }
            ]
          }
        },
        {
          "kind": "return",
          "value": { "kind": "lit_i32", "value": 0 }
        }
      ]
    }
  ]
}
```

---

## Verified Contracts, Inductive Loops & Path-Complete Tests (`v0.2.0`)

TelosIR v0.2 adds first-class Z3 bitvector contracts (`requires`/`ensures`), verified `while` loops (`invariant`/`decreases`), and contract-audited `test` declarations:

```lisp
(module "verified_math"
  (ir_version 2)
  ;; Z3 proves overflow-free negation because requires excludes INT32_MIN (-2147483648)
  (fn "fn:abs_i32" (name "abs_i32") (export_c true) (params (x i32)) (ret i32) (effects pure)
    (requires (gt (var x) (i32 -2147483648)))
    (ensures (gte (var result) (i32 0)))
    (body
      (if (lt (var x) (i32 0))
        (then (ret (neg (var x))))
        (else (ret (var x))))))

  ;; Z3 proves inductive invariant, termination (decreases), and no bv32 overflow
  (fn "fn:sum_to" (name "sum_to") (export_c true) (params (n i32)) (ret i32) (effects pure)
    (requires (and (lte (i32 0) (var n)) (lte (var n) (i32 1000))))
    (ensures
      (and
        (eq (mul (i32 2) (var result)) (mul (var n) (add (var n) (i32 1))))
        (gte (var result) (i32 0))))
    (body
      (let i i32 (i32 0))
      (let acc i32 (i32 0))
      (while (lt (var i) (var n))
        (invariant
          (and
            (and (lte (i32 0) (var i)) (lte (var i) (var n)))
            (and
              (lte (i32 0) (var acc))
              (eq (mul (i32 2) (var acc)) (mul (var i) (add (var i) (i32 1)))))))
        (decreases (sub (var n) (var i)))
        (body
          (set i (add (var i) (i32 1)))
          (set acc (add (var acc) (var i)))))
      (ret (var acc))))

  (test "test:sum_0" (target "fn:sum_to") (args (i32 0)) (expect (i32 0)))
  (test "test:sum_10" (target "fn:sum_to") (args (i32 10)) (expect (i32 55))))
```

If `requires (gt (var x) (i32 -2147483648))` is omitted on `abs_i32`, `telos verify` rejects the module with a `SignedOverflow` diagnostic carrying the exact Z3 counterexample witness `{"x": -2147483648}`.

---

## Verified Concurrency, Atomics & Owned Buffers (`v0.4.0`)

TelosIR v0.4 adds `GlobalDecl` shared `mutex<T>`/`atomic<T>`, lexical `with_lock` guards, zero-malloc scoped `spawn`/`join`, and LIFO RAII `box<T>`/`buf<T>`—verified by `TelosTypeChecker` (`DataRaceHazard`), `TelosBorrowChecker` (`UnjoinedThread`/`SpawnedBorrowConflict`/`CannotMoveGlobal`), and Stage 3c `insight::ConcurrencyAnalyzer` (`DeadlockCycle`/`DoubleLock`) before lowering directly to inline LLVM 18 hardware atomics and `pthread` calls with zero custom runtime:

```lisp
(module "parallel_counter"
  (ir_version 4)
  (global "g:mtx" "g_mtx" (mutex i64) (i64 0))
  (global "g:atm" "g_atm" (atomic i64) (i64 0))
  (extern "extern:puts" (c_name "puts") (params (s str_z)) (ret i32) (effects ffi io))

  (fn "fn:worker" (name "worker") (export_c false) (params (iters i64)) (ret void) (effects lock)
    (requires (and (gte (var iters) (i64 0)) (lte (var iters) (i64 100000))))
    (body
      (let i i64 (i64 0))
      (while (lt (var i) (var iters))
        (invariant (and (lte (i64 0) (var i)) (lte (var i) (var iters))))
        (decreases (sub (var iters) (var i)))
        (body
          (with_lock (var g_mtx) g
            (if (lt (deref (var g)) (i64 1000000000))
              (then (deref_set g (add (deref (var g)) (i64 1))))))
          (expr (atomic_fetch_add acq_rel (var g_atm) (i64 1)))
          (set i (add (var i) (i64 1)))))))

  (fn "fn:main" (name "main") (export_c true) (params) (ret i32) (effects ffi io lock thread)
    (body
      (let t1 (thread_handle void) (spawn "fn:worker" (i64 25000)))
      (let t2 (thread_handle void) (spawn "fn:worker" (i64 25000)))
      (let t3 (thread_handle void) (spawn "fn:worker" (i64 25000)))
      (let t4 (thread_handle void) (spawn "fn:worker" (i64 25000)))
      (expr (join t1)) (expr (join t2)) (expr (join t3)) (expr (join t4))
      (let mv i64 (i64 0))
      (with_lock (var g_mtx) g (set mv (deref (var g))))
      (let av i64 (atomic_load acquire (var g_atm)))
      (if (and (eq (var mv) (i64 100000)) (eq (var av) (i64 100000)))
        (then (expr (call "extern:puts" (str_z "100000 100000"))) (ret (i32 0)))
        (else (ret (i32 1)))))))
```

Build and run natively (AOT ELF linked with `-pthread`, or directly in-process via ORC JIT):

```bash
./build/telos build --input parallel_counter.telos --emit-exe ./parallel_counter -O2
./parallel_counter          # prints: 100000 100000 (exit 0)
./build/telos run --input parallel_counter.telos -O2
```

---

## External C-Library FFI, `--emit-shared`, & Bundled `stdlib/` (`v1.0.0 GA`)

Telos `1.0.0` GA enables direct linking against arbitrary system and third-party C libraries (OpenSSL, `zlib`, `zstd`, `libzmq`, `libfuse`, `liberasurecode`, etc.) from pure verified Telos—both in AOT binaries/shared libraries and in-process via ORC JIT `dlopen`:

```lisp
(module "zlib_roundtrip"
  (extern "extern:compress2" (c_name "compress2")
    (params (dest (handle "RawBuf")) (dest_len (handle "RawBuf"))
            (source (handle "RawBuf")) (source_len u64) (level i32))
    (ret i32) (effects ffi read_mem write_mem))
  (fn "fn:main" (name "main") (export_c true) (params) (ret i32) (effects ffi read_mem write_mem)
    (body
      (let comp_buf (stack_buf u8 256) (stack_buf_zero u8 256))
      (let comp_len u64 (u64 256))
      ;; var_addr_mut passes &comp_len to C and havocs comp_len in Z3 for soundness
      (ret (call "extern:compress2"
        (slice_as_raw_ptr (buf_as_mut_slice comp_buf))
        (var_addr_mut comp_len)
        (slice_as_raw_ptr (strz_as_slice (str_z "Hello Telos 1.0.0 GA!")))
        (u64 21) (i32 6))))))
```

```bash
# Run directly via ORC JIT (dlopen loads libz.so):
./build/telos run --input zlib_roundtrip.telos -l z --allow-unkeyed

# Build a standalone native executable with pkg-config (e.g., OpenSSL libcrypto):
./build/telos build --input sha256_app.telos --emit-exe ./sha256_app --pkg-config libcrypto --allow-unkeyed

# Emit a C-ABI shared library (.so) linking against custom -L/-l libraries:
./build/telos build --input ec_plugin.telos --emit-shared ./libec_plugin.so -L ./c_deps -l erasurecode --allow-unkeyed
```

### Bundled Verified `stdlib/` (Zero-Config Auto-Resolution)

Telos ships a formally verified standard library under [`stdlib/`](stdlib/) (**236 Z3 VCs, 0 diagnostics**):
- **`telos_bytes`** — FNV-1a 64-bit hashing, prefix/suffix matching, decimal/hex parsing, big-endian/little-endian framing.
- **`telos_hashmap`** — Open-addressed linear-probing hash table backed by owned `vec<T>` with Z3-proved probe termination & bounds safety.
- **`telos_btree`** — Cache-friendly sorted B-tree index with Z3-proved binary search termination & split/insert bounds.

Any workspace can simply declare `(import "telos_bytes")` (or `telos_hashmap` / `telos_btree`) with **zero `dependencies` boilerplate** in `telos.workspace.json`—`TelosWorkspace` automatically resolves the bundled `stdlib/` via `TELOS_STDLIB_DIR`, `<exe_dir>/../share/telos/stdlib`, or the build-tree stdlib path. External C library dependencies can also be declared persistently in `telos.workspace.json`:

```json
{
  "build": {
    "artifact_kind": "exe",
    "lto": true,
    "opt_level": "O3",
    "link_libs": ["z", "erasurecode"],
    "link_dirs": ["/usr/local/lib"],
    "pkg_config": ["libcrypto", "libzmq"],
    "extra_objs": []
  }
}
```

---

## `telos` CLI Quickstart

All CLI commands enforce strict exit-code semantics: `0` = success, `2` = structured repairable diagnostics (`RepairDiagnostic` JSON) or test/coverage failure, `1` = usage / I/O / sealing / toolchain error.

### Keyed Sealing Policy (Fail-Closed by Default)

Sealing (`telos verify`) and unpacking `.l3b` bundles (`telos run` / `telos build` / `telos test` / `telos mutate`) **fail closed** unless you supply a secret key via `--key-file <path>` (or the `TELOS_HMAC_KEY` environment variable) for HMAC-SHA256 authentication, or explicitly opt into unkeyed SHA-256 integrity sealing with `--allow-unkeyed`. Passing both `--key-file` and `--allow-unkeyed` is rejected.

### Subcommands (10)

1. **`telos schema`** — Print the Draft-2020-12 JSON Schema or S-expression grammar spec:
   ```bash
   ./build/telos schema --format json-schema
   ./build/telos schema --format sexpr-spec
   ```
2. **`telos fmt`** — Losslessly convert between S-expression, JSON, and binary Lite3 (supports `--input -` for stdin):
   ```bash
   ./build/telos fmt --input hello.telos --to json --out hello.json
   ./build/telos fmt --input hello.json --to lite3 --out hello.l3
   ./build/telos fmt --input hello.l3 --to sexpr
   ```
3. **`telos verify`** — Run type/effect checking, lexical borrow & `Send`/`Sync` checking, IFDS (uninit + taint), IDE typestate, Stage 3c `ConcurrencyAnalyzer` (deadlock/double-lock/data-race), Z3 SMT (branches, contracts, overflow, shifts, float-casts, loops, aggregates, slice/buf bounds, $T \models S$ tests), optional zero-`SpecAmbiguity` mutation gate, and seal an `ExecutableBundle` (`.l3b`):
   ```bash
   printf 'my-secret-signing-key\n' > telos.key
   ./build/telos verify --input hello.telos --author agent:demo --key-file telos.key --out hello.l3b
   ./build/telos verify --input abs.telos --require-zero-spec-ambiguity --key-file telos.key
   ```
   Optional flags: `--require-path-complete`, `--require-zero-spec-ambiguity`, `--max-mutants <1..128>`, `-O0|-O2|-O3`, `--cpu <name>`, `--strict-overflow-all`, `--no-strict-tautological-ensures`, `--no-strict-taint`, `--no-strict-typestate`, `--no-strict-concurrency`, `--no-strict-dead-branches`, `--no-strict-dead-code`.
4. **`telos patch`** — Apply a speculative `TelosPatch` JSON, report `SDGSlicer` blast radius, and emit the verified updated module (supports `--no-strict-taint`, `--no-strict-typestate`, `--no-strict-concurrency`, `--no-strict-dead-branches`, `--no-strict-dead-code`):
   ```bash
   ./build/telos patch --base hello.telos --patch add_fn.json --to sexpr --out patched.telos
   ```
5. **`telos run`** — Verify and execute natively in-process via LLVM 18 ORC JIT (accepts source files or sealed `.l3b` bundles; supports external C libraries via `-l`, `-L`, `--pkg-config` loaded with `dlopen`):
   ```bash
   ./build/telos run --input hello.telos --fn main -O3 --cpu x86-64
   ./build/telos run --input zlib_app.telos -l z --allow-unkeyed
   ./build/telos run --input hello.l3b --key-file telos.key
   ```
6. **`telos build`** — Verify and compile AOT via LLVM 18 to a native ELF executable (`--out` or `--emit-exe`, linked with `-pthread`), shared library (`--emit-shared <.so>`), LLVM IR, object file, and/or C ABI header (`--emit-header` or `--header`), with external C-library linking (`-l`, `-L`, `--pkg-config`, `--link-obj`):
   ```bash
   ./build/telos build --input sum_slice.telos -O3 --cpu x86-64 \
     --emit-obj sum_slice.o --header sum_slice.h
   ./build/telos build --input ec_plugin.telos -O3 \
     --emit-shared libec_plugin.so --pkg-config libcrypto -L ./deps -l erasurecode
   ./build/telos build --input hello.l3b --key-file telos.key -O2 \
     --emit-exe ./hello --emit-ir hello.ll --emit-obj hello.o --emit-header hello.h
   ./hello
   ```
7. **`telos test`** — Verify (including $T \models S$ contract soundness) and run all declared `test` cases via LLVM 18 ORC JIT with Z3 path-coverage reporting (accepts source files or sealed `.l3b` bundles):
   ```bash
   ./build/telos test --input sum_to_tested.telos --require-path-complete -O2
   ./build/telos test --input sum_to.l3b --key-file telos.key --require-path-complete
   ```
8. **`telos synth-tests`** — Synthesize missing Z3 CFG path-complete tests via ORC JIT, verify 100% path completeness through `apply_and_verify_patch`, and emit the test-augmented module:
   ```bash
   ./build/telos synth-tests --input sum_to.telos --out sum_to_tested.telos --to sexpr
   ```
9. **`telos mutate`** — Audit specification tightness via semantic AST mutation, Z3 equivalent-mutant filtering, contract-kill checks, ORC JIT test evaluation, and concrete `SpecAmbiguity` distinguishing-input synthesis:
   ```bash
   ./build/telos mutate --input abs.telos --fail-on-ambiguity --max-mutants 32 -O3 --cpu x86-64
   ./build/telos mutate --input abs.telos --fn fn:abs_i32 --fail-on-ambiguity
   ```
10. **`telos ws <action>`** — Persistent multi-module `l3kvg` workspace commands (discovers `telos.workspace.json` from `--dir <path>` or walking up from CWD; supports cross-workspace `"dependencies": [{"name": "...", "path": "...", "git": "...", "rev": "..."}]`; all 10 actions emit structured JSON):
    - **`telos ws init`** — Create `telos.workspace.json`, `.gitignore` (`.telos_ws/`), and `.telos_ws/l3kvg`:
      ```bash
      ./build/telos ws init --dir ./my_ws --name my_ws --format sexpr
      ```
    - **`telos ws sync`** — Synchronize external Git edits into `.telos_ws/l3kvg` (or re-hydrate after deleting `.telos_ws/`; `--rebuild` forces a clean rebuild):
      ```bash
      ./build/telos ws sync --dir ./my_ws [--rebuild]
      ```
    - **`telos ws status`** — Inspect topological module DAG, stored symbols, source/interface hashes, epoch, graph node/edge counts, and Z3 proof / `.o` cache counts:
      ```bash
      ./build/telos ws status --dir ./my_ws
      ```
    - **`telos ws verify`** — Incremental whole-workspace verification (cross-module contracts, IFDS taint, IDE typestate, Stage 3c `ConcurrencyAnalyzer`, Z3 proof cache; supports all strictness flags):
      ```bash
      ./build/telos ws verify --dir ./my_ws [--require-path-complete] [--strict-overflow-all]
      ```
    - **`telos ws patch`** — Transactional multi-module `WorkspacePatch` (`module_patches`, `add_modules`, `remove_modules`, `add_module_paths`) with `SDGSlicer` blast radius, `--dry-run`, and atomic commit/rollback:
      ```bash
      ./build/telos ws patch --dir ./my_ws --patch workspace_patch.json [--dry-run]
      ```
    - **`telos ws refactor`** — Graph-native transactional refactoring (`rename`, `move`, `extract`, `inline`, `dce`, `cluster`) verified before commit (supports `--dry-run`, `--allow-export-c-rename`, `--call-site <idx>`, `--keep-unused`):
      ```bash
      ./build/telos ws refactor --dir ./my_ws rename --module math --symbol fn:old --new-id fn:new --new-name new [--allow-export-c-rename]
      ./build/telos ws refactor --dir ./my_ws move --from math --to core --symbol fn:helper
      ./build/telos ws refactor --dir ./my_ws extract --module lib --fn fn:run --start 1 --end 3 --new-id fn:step --new-name step
      ./build/telos ws refactor --dir ./my_ws inline --module lib --target fn:step --caller fn:run [--call-site 0] [--keep-unused]
      ./build/telos ws refactor --dir ./my_ws dce [--module lib]
      ./build/telos ws refactor --dir ./my_ws cluster --min-size 2
      ```
    - **`telos ws run`** — Verify workspace (reusing warm `l3kvg` proof cache) and execute an entry function directly in-process via multi-module LLVM 18 ORC LLJIT (auto-detects the unique module defining `--fn`, default `main`, or accepts explicit `--module <name>`):
      ```bash
      ./build/telos ws run --dir ./my_ws -O2 [--module app] [--fn main] [--cpu <name>]
      ```
    - **`telos ws test`** — Multi-module in-process ORC LLJIT test runner with captured stdout & Z3 path coverage:
      ```bash
      ./build/telos ws test --dir ./my_ws -O2 [--require-path-complete]
      ```
    - **`telos ws build`** — Incremental content-addressed `.o` compilation OR whole-workspace LLVM LTO cross-module inlining (`--lto` / `--no-lto` / manifest `build.lto`), emitting native ELF executable (`--emit-exe`), shared library (`--emit-shared <.so>`), static archive (`--emit-lib` / `--emit-archive`), unified C11/C++20 header (`--emit-header`), and atomic GCC/Ninja Makefile depfile (`--depfile <path.d>`), with external C-library linking (`-l`, `-L`, `--pkg-config`, `--link-obj` merged with manifest `build.link_*`), combinable in a single invocation (also supports `--cpu <name>` incl. `--cpu native` and `--target <triple>`):
      ```bash
      ./build/telos ws build --dir ./my_ws -O3 --lto [--cpu native] [--target <triple>] \
        -l z --pkg-config libcrypto --emit-exe ./app --emit-shared ./libapp.so --emit-header ./app.h --depfile ./app.d
      ```
    - **`telos ws lock`** — Atomically generate (`telos.lock`) or verify (`--check`) deterministic SHA-256 lockfile digests (`workspace_sha256`, `interface_sha256`, per-module `module_sha256`/`interface_sha256`) across all resolved workspace dependencies (exits `0` if up to date, `1` if missing/stale/mismatched):
      ```bash
      ./build/telos ws lock --dir ./my_ws
      ./build/telos ws lock --dir ./my_ws --check
      ```

### CMake / Ninja Integration (`cmake/TelosConfig.cmake` & `cmake/TelosMacros.cmake`)

After `./bootstrap.sh --install`, downstream CMake projects can use standard `find_package(Telos REQUIRED)` via [`cmake/TelosConfig.cmake`](cmake/TelosConfig.cmake) (supporting static `.a`, shared `.so`, executables, and `-l`/`-L`/`--pkg-config`/`--link-obj`), or include [`cmake/TelosMacros.cmake`](cmake/TelosMacros.cmake) directly during strangler-fig migrations:

```cmake
find_package(Telos REQUIRED)
telos_add_workspace_library(my_telos_lib
    WORKSPACE "${CMAKE_CURRENT_SOURCE_DIR}/telos"
    OPT_LEVEL 3
    PKG_CONFIG libcrypto
    LIBS z
)
target_link_libraries(my_app PRIVATE my_telos_lib)

# Or build a standalone verified executable or shared (.so) plugin:
telos_add_workspace_executable(my_telos_app WORKSPACE "${CMAKE_CURRENT_SOURCE_DIR}/telos" OPT_LEVEL 3 LIBS z)
telos_add_workspace_library(my_plugin WORKSPACE "${CMAKE_CURRENT_SOURCE_DIR}/telos" SHARED LIBS erasurecode)
```

---

## `--stdio` MCP JSON-RPC 2.0 Server

Start the persistent MCP server over `stdin`/`stdout` (1 MiB bounded line framing; JSON-RPC 2.0 strictly on `stdout`; JIT `stdout` captured safely via POSIX pipe redirection so protocol framing is never corrupted; open `TelosWorkspace` instances stay warm in RAM across agent turns with automatic sync on external Git edits):

```bash
./build/telos mcp --stdio --key-file telos.key
# or equivalently:
./build/telos --stdio --key-file telos.key
# or for local unkeyed development:
./build/telos mcp --stdio --allow-unkeyed
```

### MCP Resources

| URI | MIME Type | Description |
|---|---|---|
| `telos://schema` | `application/schema+json` | Canonical Draft-2020-12 JSON Schema for `TelosModule` v1–v5 (`telos.ir.v1`, including `ImportDecl`, `Visibility`, and `TelosPatch`) |
| `telos://sexpr-grammar` | `text/plain` | Canonical lossless bijective S-expression grammar specification (v0.5, including `import`, `vis`, and `alias::symbol`) |

### MCP Tools (17)

| Tool | Purpose |
|---|---|
| `telos_get_schema` | Retrieve JSON Schema (`json-schema`) or S-expression grammar (`sexpr-spec`) |
| `telos_convert_format` | Convert between `json`, `sexpr`, and `lite3_base64` |
| `telos_verify` | Run full verification barrier (borrow & `Send`/`Sync`, IFDS taint, IDE typestate, Stage 3c `ConcurrencyAnalyzer`, Z3 BV/FP/shift/float-cast/slice/buf VCs, optional `require_path_complete`, `require_zero_spec_ambiguity`, strictness flags, `opt_level`, `cpu`) and seal an `ExecutableBundle` |
| `telos_patch_and_verify` | Speculatively apply a `TelosPatch`, compute `SDGSlicer` blast radius, and verify before returning the updated module |
| `telos_run_jit` | Verify and run a function in-process via LLVM 18 ORC JIT (`O0`/`O2`/`O3`, `cpu`, multi-threaded `spawn`/`join` + `mutex`/`atomic` safe) with captured `stdout` |
| `telos_build_native` | Verify and compile AOT (`O0`/`O2`/`O3`, `cpu`, `-pthread`) to native ELF executable, `.ll`, `.o`, and/or C ABI `.h` |
| `telos_inspect_graph` | Lower to `InsightGraph` and return node/edge counts, symbols, branches, and verification metrics |
| `telos_run_tests` | Verify ($T \models S$ + contracts/loops) and run declared tests via LLVM 18 ORC JIT (`O0`/`O2`/`O3`, `cpu`) with captured `stdout` and Z3 path-coverage report |
| `telos_synth_tests` | Synthesize missing Z3 CFG path-complete test cases via ORC JIT (`O0`/`O2`/`O3`, `cpu`), verify the patched module, and return updated coverage and source |
| `telos_mutate_audit` | Run stdout-isolated semantic AST mutation auditing with Z3 equivalence filtering, contract-kill checks, ORC JIT witness evaluation, and `SpecAmbiguity` escalation |
| `telos_ws_status` | Inspect warm multi-module workspace DAG, stored symbols, hashes, `l3kvg` epoch, and proof/`.o` cache counts (optional `rebuild: true`) |
| `telos_ws_verify` | Run incremental whole-workspace verification reusing the warm `l3kvg` Z3 proof cache across turns (all strictness flags supported) |
| `telos_ws_patch` | Apply a transactional `WorkspacePatch` with `SDGSlicer` blast radius, optional `dry_run`, and atomic commit / zero-mutation rollback |
| `telos_ws_build` | Incrementally compile `.o` cache misses (or whole-workspace LLVM LTO via `lto: true`) via LLVM 18, emit ELF / `.a` / unified `.h` / optional GCC/Ninja `.d` `depfile`, and optionally run multi-module ORC LLJIT tests (`run_tests: true`) with captured `stdout` |
| `telos_ws_refactor` | Run graph-native transactional refactoring (`rename_symbol`, `move_symbol`, `extract_function`, `inline_function`, `dead_code_elimination`, or advisory `modref_cluster`) with optional `dry_run` |
| `telos_ws_run` | Verify workspace (reusing warm `l3kvg` proof cache) and execute an entry function (`entry_module` optional, `entry_fn` default `main`) in-process via multi-module LLVM 18 ORC LLJIT with POSIX-isolated captured `stdout` |
| `telos_ws_lock` | Atomically write (`check: false`) or verify (`check: true`) deterministic `telos.lock` dependency SHA-256 & `interface_sha256` digests across workspace boundaries |

---

## Portable Antigravity SDLC Plugin (`plugin/telos/`)

Project Telos ships a self-contained, portable Antigravity plugin under `plugin/telos/` that wires the 17-tool `telos` MCP server, mandatory workspace rules, and 5 actionable SDLC skills into any Antigravity environment without mutating any Git-tracked file:

```text
plugin/
├── install.sh                    # Symlinks plugin/telos -> ~/.gemini/config/plugins/telos & build/telos -> ~/.local/bin/telos
└── telos/
    ├── plugin.json               # Plugin manifest
    ├── mcp_config.json           # Registers `telos mcp --stdio --allow-unkeyed`
    ├── rules/AGENTS.md           # Mandatory invariants (Git .telos source of truth, never edit .telos_ws/, transactional mutations)
    └── skills/
        ├── telos-spec-first/SKILL.md          # Contract-first multi-module v0.5 design
        ├── telos-repair-loop/SKILL.md         # Structured RepairDiagnostic + Z3 witness / borrow / deadlock repair loop
        ├── telos-completeness-gate/SKILL.md   # Pre-ship verify + path-complete tests + zero-SpecAmbiguity gate
        ├── telos-workspace-refactor/SKILL.md  # modref_cluster -> move_symbol / extract / inline / rename / DCE
        └── telos-cpp-migration/SKILL.md       # 5-phase strangler-fig legacy C++ -> verified Telos migration runbook
```

Install (or uninstall) after building `build/telos`:

```bash
./plugin/install.sh
# To remove symlinks cleanly:
./plugin/install.sh --uninstall
```

---

## Mandatory 3-Layer Clang-18 vs. Telos Bit-for-Bit Parity Gate

Milestone 1 is gated by `test_clang_vs_telos_parity` in [tests/test_telos_llvm.cpp](tests/test_telos_llvm.cpp), which compiles two `Hello, World!` programs side-by-side:

- **Baseline (`clang-18`)**:
  ```cpp
  extern "C" int puts(const char*);
  int main() { puts("Hello, World!"); return 0; }
  ```
  Compiled with `clang-18 -O2 -fPIC -fno-exceptions -fno-rtti -fno-asynchronous-unwind-tables -c`.
- **Candidate (`telos`)**:
  Pure `TelosModule` S-expression (zero C/C++ source files), verified by `TelosTypeChecker` + `InsightGraph` + IFDS + Z3 + `GraphStatsAnalyzer`, and compiled with `TelosLlvmBackend::emit_object(..., OptLevel::O2)`.

### Verified Parity Results (`x86_64-pc-linux-gnu`, LLVM 18.1.3)

1. **Layer 1 — Runtime Parity**: Both native ELF binaries produce byte-for-byte identical `stdout` (`"Hello, World!\n"`, 14 bytes), empty `stderr`, and exit status `0`.
2. **Layer 2 — Machine-Code (`.text`) & Read-Only Data (`.rodata.str1.1`) Bit-for-Bit Parity**:
   ```text
   [PARITY GATE] .text   clang-18 (17 bytes) sha256=d1330a8b4375df41bf96f8c6e91b50bf2e8eb15419842fbf6c84e9b1808f81cd
   [PARITY GATE] .text   telos    (17 bytes) sha256=d1330a8b4375df41bf96f8c6e91b50bf2e8eb15419842fbf6c84e9b1808f81cd
   [PARITY GATE] .rodata clang-18 (14 bytes) sha256=219942bb7cfa570c0c492bf7af990a33c0c3da45dcaa69b3c300cbd5ac03f40a
   [PARITY GATE] .rodata telos    (14 bytes) sha256=219942bb7cfa570c0c492bf7af990a33c0c3da45dcaa69b3c300cbd5ac03f40a
   ```
3. **Layer 3 — Zero-Human-Review Proof Advantage**: Alongside identical machine code, Telos automatically produces a verified `InsightGraph` report (`0` uninitialized-variable warnings, `0` dead branches, `0` unreferenced internal symbols), a Z3 `Proven` certificate, and an HMAC-SHA256 sealed `ExecutableBundle`.

---

## Performance Shootout: Telos `v0.6.0` vs. Clang-18 `-O3` (`x86_64`, AVX2/AVX-512)

Full methodology, LLVM IR vectorization audit, and end-to-end Morphe (`LITE3CPP_USE_TELOS=ON` vs `OFF`) measurements are published in [docs/benchmarks/2026-12-23-telos-v0.6.0-perf-shootout.md](docs/benchmarks/2026-12-23-telos-v0.6.0-perf-shootout.md):

| Workload (`bench_telos_vs_clang`) | Telos (`-O3 --cpu native`) | Clang-18 raw (`-O3 -march=native`) | Clang-18 checked (`-O3 -march=native`) | Telos BW | vs Raw C++ | vs Checked C++ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `djb2_hash` (64 B) | **49.0 ns** | 49.3 ns | 63.0 ns | 1.31 GB/s | **1.01x** | **1.29x** |
| `djb2_hash` (1024 B) | **862.1 ns** | 862.9 ns | 1122.4 ns | 1.19 GB/s | **1.00x** | **1.30x** |
| `sum_slice_u8` (4096 B) | **384.3 ns** | 375.6 ns | 2272.1 ns | **10.66 GB/s** | **0.98x** | **5.91x** |
| `generic_clamp_sum<i64>` (8 KB) | **204.6 ns** | 197.6 ns | 1172.8 ns | **40.05 GB/s** | **0.97x** | **5.73x** |

Z3 statically discharges every slice bounds check and signed-overflow obligation (`0` bounds traps in emitted LLVM IR), allowing LLVM 18 to inline monomorphized `ir_version 6` generics (`clamp_t<i64>`) and auto-vectorize to 4x unrolled `<4 x i64>` SIMD lanes. Run locally with `cmake -S . -B build -DTELOS_BUILD_BENCHMARKS=ON && cmake --build build --target bench_telos_vs_clang && ./build/bench_telos_vs_clang`.

---

## Repository Persistence & Workspace Model (Milestone 5)

Telos separates **Git-committed formal source of truth** from **local derived graph & proof acceleration**, so multi-module repositories remain cleanly diffable, mergeable, and reproducible without committing binary databases:

- **Committed to Git (Formal Source of Truth)**:
  - Canonical deterministic `.telos` (bijective S-expression) or `.telos.json` files—one file per verified module—guaranteeing readable `git diff`s, standard Git merges, and zero binary WAL bloat.
  - A `telos.workspace.json` manifest describing the module dependency graph, cross-module imports, and `LegacyOrigin` provenance metadata.
  - Optional cryptographically signed `.l3b` release bundles for tamper-evident distribution.
- **Local Working Store (`.telos_ws/` — Git-Ignored `l3kvg` DB)**:
  - Zero-copy memory-mapped `l3kvg` graph engine hosting the persistent cross-module `InsightGraph` and `SDGSlicer` blast-radius index.
  - Transactional speculative `TelosPatch` storage with instant rollback on failed verification.
  - Content-addressed per-function Z3 proof cache and incremental `.o` object cache—100% derived and rebuildable from Git at any commit.
- **Legacy C++ Migration (`telos` Branches)**:
  - Starting with `lite3-cpp`, each target repository receives a dedicated `telos` branch holding its verified Telos implementation alongside the original legacy C++ test suite used directly as a differential equivalence oracle during incremental strangler-fig migration.

---

## Roadmap

- **Milestone 0 (`project_insight`) — Delivered**: Factor `insight_graph` and `insight_analysis` out of monolithic `insight_core` with `INSIGHT_ANALYSIS_ONLY=ON` (zero Clang/LLVM/L3KVG dependency) while preserving 100% backward compatibility.
- **Milestone 1 (`project_telos` v0.1) — Delivered**: `TelosIR` v0.1 (`JSON` / `Lite3` / bijective S-expr), `TelosTypeChecker`, `InsightGraph` CFG+DFG lowering, IFDS + Z3 + GraphStats pre-commit barrier, speculative `TelosPatch` + `SDGSlicer`, `telos.ir.v1` sealed bundles, LLVM 18 ORC JIT & AOT native ELF / C ABI `.h` backend, `telos` CLI + `--stdio` MCP server, and the passing 3-Layer Clang-18 Bit-for-Bit Parity Gate.
- **Milestone 2 (`project_telos` v0.2) — Delivered**: First-class modular Z3 bitvector (`bv32`/`bv64`/`bv8`) `requires`/`ensures` contract proofs & overflow/div-by-zero safety with counterexample witnesses, verified inductive `while` loops (`invariant`/`decreases`) with LLVM 18 lowering, test-to-contract soundness ($T \models S$), Z3 CFG path-completeness test synthesis, `telos test` & `telos synth-tests` CLI subcommands, and the 9-tool `--stdio` MCP server.
- **Milestone 3 (`project_telos` v0.3.0) — Delivered**: Additive `TelosIR` v0.3 algebraic `struct`/`enum`/`result<T,E>`, bounds-tracked `slice<T>`, lexical affine ownership & scoped borrowing (`TelosBorrowChecker`), Z3 aggregate & `SliceOutOfBounds` VCs, `insight_analysis` IFDS Taint & IDE Typestate enforcement, proof-powered LLVM 18 lowering (`noalias`/`nsw`/`inbounds`/`willreturn`, `-O3`/`--cpu`, full C ABI `.h` parity), semantic AST mutation engine with Z3 equivalence filtering and `SpecAmbiguity` escalation, `telos mutate` CLI subcommand, and the 10-tool `--stdio` MCP server (`telos_mutate_audit`).
- **Milestone 4 (`project_telos` v0.4.0) — Delivered**: Systems & concurrency completeness—`TelosIR` v0.4 (`u32`/`u64` wrapping unsigned arithmetic, IEEE-754 `f32`/`f64`, bitwise/shift/rem/`cast`, `mut_slice<T>`/`box<T>`/`buf<T>` with deterministic LIFO RAII drops, `GlobalDecl`, `mutex<T>`/`atomic<T>`/`thread_handle<R>`, `with_lock`/`spawn`/`join`, `LegacyOrigin` provenance), Z3 shift/float-cast/FP/mutable-buffer VCs, Stage 3c `insight::ConcurrencyAnalyzer` (`DeadlockCycle`/`DoubleLock`/`DataRaceHazard`), inline LLVM 18 hardware atomics & zero-malloc `pthread` stack trampolines (`-pthread`, zero custom runtime), CLI `--no-strict-concurrency` & MCP `strict_concurrency` parity, and 11/11 passing CTest suites.
- **Milestone 5a (`project_telos` v0.5.0) — Delivered**: Multi-module `TelosIR` v0.5 (`ImportDecl`, `Visibility`, qualified `"alias::..."` references, `interface_sha256` & DAG sorting), persistent content-addressed `l3kvg` workspace engine (`telos_workspace` with `.telos_ws/` Z3 proof cache, incremental `.o` cache, transactional `WorkspacePatch` atomic commit/rollback, and `SDGSlicer` blast radius), graph-native transactional refactoring (`telos_refactor`: `rename_symbol`, `move_symbol`, `extract_function`, `inline_function`, `dead_code_elimination`, `modref_cluster`), incremental multi-module LLVM 18 `.o`/ELF/`.a`/unified `.h` & multi-module ORC LLJIT, `telos ws` CLI (8 actions), warm 15-tool `--stdio` MCP server, portable Antigravity plugin (`plugin/telos/` + `plugin/install.sh`), and 13/13 passing CTest suites.
- **Milestone 5b (`project_telos` v0.5.1) — Delivered**: Pure-Telos multi-module runner (`telos ws run` CLI + MCP tool #16 `telos_ws_run` with POSIX stdout capture), atomic GCC/Ninja Makefile depfile emission (`telos ws build --depfile <path.d>`), reusable CMake/Ninja integration (`cmake/TelosMacros.cmake`: `telos_add_library` & `telos_add_executable` with `DEPFILE`), uniform `AtomicCas` global-shadow IFDS taint propagation, and the 5th Antigravity plugin skill (`plugin/telos/skills/telos-cpp-migration/SKILL.md`) pairing with `project_insight`'s C++ migration bridge for `lite3-cpp` strangler-fig migration.
- **Milestone 5c (`project_telos` v0.5.2) — Delivered**: Zero-copy, Z3-verified byte-manipulation primitives added backward-compatibly to `TelosIR` v5 across IR/JSON/Lite3/S-expr codecs, `TelosTypeChecker`, `TelosBorrowChecker`, `GraphLowerer`, `TelosVcProver`, `TelosTestEngine`, `TelosMutator`, `TelosRefactorEngine`, and LLVM 18 codegen:
  - `(bitcast <type> <expr>)` (`Expr::BitCast`): Exact IEEE-754 bit-preserving reinterpretation for `f64 <-> u64` and `f32 <-> u32` (`InvalidBitCast` on all other pairs), modeled via Z3 `Z3_mk_fpa_to_ieee_bv`/`Z3_mk_fpa_to_fp_bv` and lowered to LLVM `bitcast`.
  - `(subslice <slice> <start> <len>)` (`Expr::SubSlice`): Zero-copy sub-view of `slice<u8>` or `mut_slice<u8>` with Z3-proved overflow-free `0 <= start && 0 <= len && len <= slice_len(s) && start <= slice_len(s) - len` (`SubSliceOutOfBounds`), exact length/offset propagation, and null-safe branchless GEP lowering.
  - `(slice_copy <dst> <dst_ofs> <src> <src_ofs> <len>)` (`Stmt::SliceCopy`): Bulk byte copy requiring `read_mem` + `write_mem` (`EffectViolation`) with Z3-proved 5-way overflow-free bounds (`SliceCopyOutOfBounds`), `len > 0`-guarded lowering to `llvm.memcpy` (`slice<u8>` non-aliasing src) or `llvm.memmove` (`mut_slice<u8>` intra-buffer overlap-safe src).
- **Milestone 6a (`project_telos` v0.5.3) — Delivered**: Cross-workspace `dependencies` in `telos.workspace.json` (DFS cycle detection, diamond DAG support, module collision rejection, read-only dependency patch safety, `--depfile` prerequisite propagation), deterministic `telos.lock` & `telos ws lock [--check]` CLI + MCP tool #17 `telos_ws_lock`, and 2-step fresh-clone onboarding via `CMakePresets.json` (v6) & executable `./bootstrap.sh`.
- **Milestone 6 (`project_telos` v0.6.0) — Delivered**: Zero-overhead monomorphized generics (`TelosIR` v6: `TypeKind::TypeParam`, `TypeKind::TypeApp`, `type_params` on structs & functions, `type_args` on `Call` & `StructInit`, deterministic owner-scoped cross-module monomorphizer with canonical specialization identities, injective length-prefixed mangling, fail-closed depth/type-size/instantiation caps, `GenericExportCNotAllowed` guard, and private internal-linkage concrete specializations for conflict-free multi-module linking), native host CPU + feature resolution for `--cpu native` in LLVM 18 codegen, and the head-to-head Telos vs. Clang-18 `-O3` & Morphe performance shootout ([docs/benchmarks/2026-12-23-telos-v0.6.0-perf-shootout.md](docs/benchmarks/2026-12-23-telos-v0.6.0-perf-shootout.md)).
- **Milestone 7 (`project_telos` v0.7.0) — Delivered**: Whole-workspace LLVM LTO cross-module inlining (`TelosLlvmBackend::emit_workspace_lto_object`, `llvm::Linker` module merging + post-link internalization of all non-`export_c` definitions, content-addressed `.telos_ws/` LTO `.o` caching via `compute_workspace_lto_cache_key`, `--lto`/`--no-lto` CLI flags, manifest `build.lto`, MCP `telos_ws_build` `lto` parameter, and `TelosMacros.cmake` `LTO` keyword). Delivered **1.26x–1.49x end-to-end speedup** across Morphe's 8-module verified B-tree library with **0 cross-module calls** remaining inside `lite3_telos_find_key` and **0 leaked internal symbols**.
- **Milestone 8 (`project_telos` v0.8.0) — Delivered**: Zero-copy memory & resource safety (`TelosIR` v7): stack-allocated zero-initialized `stack_buf<T,N>`, deterministic bump `arena` (`arena_create`/`arena_alloc`/`arena_used`/`arena_cap`/`arena_reset`), struct/field `(align N)` cache-line alignment, linear resources (`linear_handle`, `(linear true)` structs), and `test_telos_memory`.
- **Milestone 9 (`project_telos` v0.9.0) — Delivered**: Systems concurrency & live CDC (`TelosIR` v8): function pointers (`fn_ptr`, `fn_addr`, `call_indirect`), `condvar` (`condvar_new`/`wait`/`wait_timeout`/`notify`), `rwlock<T>` (`with_read_lock`/`with_write_lock`), atomic `arc<T>` (`arc_new`/`clone`/`deref`/`strong_count`), monotonic/realtime clocks, live MorpheKVG ZMQ CDC workspace graph publishing (`L0`/`L1`/`L2` AST blocks), and `test_telos_m9_runtime`.
- **Milestone 10 (`project_telos` v0.10.0) — Delivered**: Self-hosted runtime primitives (`TelosIR` v9): growable `vec<T>` (`vec_new`/`len`/`cap`/`push`/`pop`/`get`/`borrow`/`borrow_mut`/`set`/`remove`/`clear`/`as_slice`/`as_mut_slice`), `arc_new_with_drop` & raw Arc handles (`arc_into_raw`/`from_raw`/`borrow_raw`/`clone_raw`), `atomic_fetch_sub`/`atomic_swap`, `raw_ptr_as_slice`/`raw_ptr_as_mut_slice`/`slice_as_raw_ptr`, `aligned_alloc_bytes`/`aligned_free_bytes`, `os_errno_get/set`, `cpu_count`, `thread_yield`, scoped exclusive reborrowing across calls, and `test_telos_m10_runtime`—enabling the **100% pure-Telos `libconveyor` runtime (9 verified modules, zero C++ core)**.
- **Milestone 11 (`project_telos` v0.11.0) — Delivered**: Byte/slice/Vec/endian ergonomics, bounded recursion, & verified `stdlib/` (`TelosIR` v10): `strz_as_slice`, `slice_cmp`, `slice_eq`, `slice_find_byte`, `slice_fill`, `vec_reserve`, `vec_extend_slice`, `vec_truncate`, `slice_load/store_u32/u64_be`, `slice_load/store_u16_le/be`, `thread_sleep_ns`, recursive function `decreases` termination proofs, bundled verified `stdlib/` (`telos_bytes`, `telos_hashmap`, `telos_btree` — **236 Z3 VCs, 0 diagnostics**), and `test_telos_m11_runtime`.
- **Milestone 12 (`project_telos` v1.0.0 GA) — Delivered**: Production General Availability (`TelosIR` v11): external C-library linking (`-l`, `-L` + `-Wl,-rpath`, `--pkg-config`, `--link-obj`), shared library emission (`--emit-shared <.so>`), ORC JIT `dlopen` external library loading, manifest `build.link_*` persistence, C-FFI out-params & struct layout (`(repr c)`, `var_addr_mut` with Z3 havoc soundness, `raw_ptr_offset`, `raw_ptr_load/store_ptr/u32/u64`, `sizeof_type`), zero-config bundled `stdlib/` auto-resolution, `cmake/TelosConfig.cmake` + CMake install rules + `bootstrap.sh --install`, and `test_telos_m12_ga` (**18/18 CTests passing**, verified end-to-end against real host OpenSSL `libcrypto`, `zlib`, and `liberasurecode`-style shared libraries).
- **Pure-Telos Self-Hosting & Stage-3 Triple Fixed Point (`self/`, Track E1) — Delivered**: The entire production `telos` compiler, Z3 verifier, `explain` analyzer, workspace engine, and LLVM 18 backend are written in **52 pure-Telos modules** (every module `< 85,000` B, max `84,584` B) with **`11,040 / 11,040` Z3 VCs passed** (`707` loops proved, `1,500` slice bounds proved, `0` failures) and a bit-identical **Stage-3 triple fixed point**:
  - `stage0.ll == stage2.ll == stage3.ll` SHA-256: `e79348941df0d2b9e2dc4628881e26ac2ad77a6c8d068030c9f84fea177c9a8a`
  - `stage2.o == stage3.o` SHA-256: `fb2d033a598c5ce7a9036d35703f56051f212fb1aec64bbe570d8cd01a041320`
  - `build/telos == telos_stage3` SHA-256: `85c0609debd5d2b29483bc3bbc5d0f31233bb85850c7faec983f3191d23412ba`
- **SMT Arrays & Ghost Quantifiers (Track G1) — Delivered**: Full `QF_ABV` / `AUFBV` / `ALL` Z3 array modeling for `slice<u8>` / `mut_slice<u8>` content proofs alongside ghost `(forall (i i64) (range lo hi) <pred>)` and `(old <expr>)` framing contracts—enabling mathematically complete byte-slice matching (`csv_find_token`, `redact_range`, `write_morphe_header`) with zero runtime overhead.
- **FFI & Higher-Order Callback Soundness + Transitive TCB Auditing (Track G2) — Delivered**:
  - Optional `(requires ...)` / `(ensures ...)` contracts on `(extern ...)` and named/contracted `(fn_ptr ...)` declarations (`IrFnPtrSpec`, `IrFnPtrCoercion`, pure `read_mem`-only `spec_mode` contract typechecking, lossless S-expr & JSON round-trip).
  - **`telos_sh_vc_ffi.telos`**: Z3 `SAT(requires && ensures)` consistency guards (blocking contradictory/vacuous axioms), Z3 behavioral subtyping on `(fn_addr ...)` coercions (contravariant `requires`, covariant `ensures`), and static `fn_addr` SCC cycle rejection (`loop_term`) closing Landin's knot indirect recursion.
  - **`telos_sh_explain_tcb.telos`**: Direct and transitive Trusted Computing Base (TCB) assumption auditing (`tcb_direct`, `tcb_transitive`, `tcb_uncontracted_count`) emitted by `telos explain --json` and `telos ws explain --json`, surfaced live in `project_prisma` Studio and used to certify zero-TCB (`0/0/0`) downstream policy proofs in [`project_lithos/docs/formal_policy_proofs.md`](../project_lithos/docs/formal_policy_proofs.md).
  - Verified across the entire ecosystem on the Stage-3 compiler: **`11,040/11,040` self-host VCs + `7,967/7,967` VCs across all 5 sibling workspaces (`0` failures)**, plus permanent `[G2]` soundness regression suite in [`tests/test_telos_self_host.sh`](tests/test_telos_self_host.sh).
