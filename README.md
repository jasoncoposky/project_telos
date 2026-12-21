# Project Telos

**Zero-Human-Review AST-to-LLVM Synthesis Compiler**

Project Telos is a proof-carrying compiler and agent synthesis runtime that replaces flat text source files with a typed, graph-native Intermediate Representation (**IR**) compiled directly to native machine code via LLVM 18—with **zero C/C++ text source files and zero Clang dependency** in the compiler itself.

---

## Operating Thesis

Traditional text-based programming languages force humans and AI agents to collaborate through flat UTF-8 text files—creating syntax toil, merge conflicts, fragile line-based diffs, and a human code-review bottleneck that caps engineering velocity.

Project Telos separates **intent** from **implementation**:

1. **Humans and AI collaborate on contracts and effects** (static types, effect capabilities, symbol interfaces, and—in upcoming milestones—formal preconditions/postconditions and invariants).
2. **Implementation is synthesized directly as a canonical Abstract Syntax Tree (AST)** (`TelosModule`), represented losslessly in Draft-2020-12 JSON, compact bijective S-expressions, and binary Lite3 buffers.
3. **Every module passes a type-enforced pre-commit verification barrier before code generation**:
   - `TelosTypeChecker` validates scopes, types, definite returns, literal divide-by-zero, and transitive effect containment (`callee.effects ⊆ caller.effects`), emitting machine-actionable `RepairDiagnostic`s with JSONPath locations and edit-distance candidates.
   - `GraphLowerer` deterministically lowers `TelosModule` into `project_insight`'s coupled **Control Flow Graph (CFG)** + **Data Flow Graph (DFG)** (`InsightGraph`).
   - `insight_analysis` runs **Interprocedural Finite Distributive Subset (IFDS)** uninitialized-variable tracking, **Satisfiability Modulo Theories (SMT)** branch-feasibility proofs via the **Z3** theorem prover, and whole-graph dead-code analysis.
   - Only passing modules can construct a `VerifiedTelosModule` (enforced at C++ compile time via private constructor + `friend class TelosVerifier`) and receive a cryptographically sealed `ExecutableBundle` (HMAC-SHA256 by default).
4. **Only `VerifiedTelosModule` instances reach LLVM 18**, which compiles them straight to in-process **On-Request Compilation Just-In-Time (ORC JIT)** execution, **Ahead-of-Time (AOT)** native **Executable and Linkable Format (ELF)** binaries, relocatable `.o` objects, LLVM IR (`.ll`), and C Application Binary Interface (ABI) headers (`.h`).
5. **Every code modification is a speculative `TelosPatch`**, analyzed with **System Dependence Graph (SDG)** forward/backward slicing (`SDGSlicer`) for blast-radius containment and rolled back automatically on any verification failure.

---

## Architecture

```mermaid
flowchart TB
    AGENT["AI Agent / Human<br/>(JSON-Schema AST or Bijective S-Expr)"]

    subgraph Telos["project_telos (Zero Clang Dependency)"]
        IR["telos_ir<br/>• TelosModule, TypeTable, EffectBits, TelosPatch<br/>• Canonical Lite3 / JSON + Bijective S-Expr Codecs<br/>• TelosTypeChecker (Types, Scope, Definite-Return, Transitive Effects)"]
        VER["telos_verify<br/>• GraphLowerer: TelosModule → InsightGraph (CFG + DFG)<br/>• Pre-Commit Barrier: IFDS Uninit + Z3 SMTPathVerifier + GraphStats + SDGSlicer<br/>• Speculative apply_and_verify_patch() (Zero-Regression Rollback)<br/>• dendron_synth CustomEnvelope Profile ('telos.ir.v1') + Sealed Bundle"]
        LLVM["telos_llvm (LLVM 18.1)<br/>• Type-Enforced Barrier: Accepts ONLY VerifiedTelosModule<br/>• LLVM 18 IR + !telos.node_id Metadata + O0/O2 PassBuilder<br/>• ORC LLJIT · AOT Native .o / ELF Binary · C ABI .h Header"]
        CLI["telos CLI & --stdio MCP JSON-RPC 2.0 Server"]

        IR --> VER --> LLVM --> CLI
    end

    subgraph Deps["Shared Ecosystem Libraries"]
        DENDRON["project_dendron<br/>dendron_synth + dendron_smt_z3 + lite3-cpp"]
        INSIGHT["project_insight (INSIGHT_ANALYSIS_ONLY=ON)<br/>insight_graph + insight_analysis (Zero Clang / LLVM / L3KVG)"]
        LLVM18["LLVM 18.1<br/>Core · Support · Target · Native · OrcJIT · Passes"]
    end

    AGENT <--> CLI
    DENDRON --> IR
    DENDRON --> VER
    INSIGHT --> VER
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
- Optional (only for the parity test in `test_telos_llvm`): `clang-18` and `objcopy`

### Configure, Build, and Test

```bash
cmake -S . -B build
cmake --build build -j"$(nproc)"
ctest --test-dir build --output-on-failure
```

Custom sibling paths can be passed via `-DDENDRON_DIR=/path/to/project_dendron` and `-DINSIGHT_DIR=/path/to/project_insight`.

### Test Suites (`ctest`)

| Test Target | Coverage |
|---|---|
| `test_telos_ir` | Bijective JSON ↔ Lite3 ↔ S-expr round-trips, nesting depth bounds, `TelosTypeChecker` error matrix & edit-distance candidates |
| `test_telos_verify` | `InsightGraph` CFG+DFG lowering, IFDS uninitialized variable tracking, Z3 SMT dead-branch detection with SSA versioning, `GraphStatsAnalyzer` dead-code gate, speculative `TelosPatch` rollback + `SDGSlicer` blast radius + O(1) rename, `telos.ir.v1` sealed bundle round-trip |
| `test_telos_llvm` | LLVM 18 IR verification, ORC JIT execution, AOT `.o` + C ABI `.h` integration, and the **3-Layer Clang-18 vs. Telos Bit-for-Bit Parity Gate** |
| `test_telos_e2e` | `telos` Command-Line Interface (**CLI**) subcommands, fail-closed keyed sealing policy, and persistent `--stdio` Model Context Protocol (**MCP**) agent self-repair session |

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

## `telos` CLI Quickstart

All CLI commands enforce strict exit-code semantics: `0` = success, `2` = structured repairable diagnostics (`RepairDiagnostic` JSON), `1` = usage / I/O / sealing / toolchain error.

### Keyed Sealing Policy (Fail-Closed by Default)

Sealing (`telos verify`) and unpacking `.l3b` bundles (`telos run` / `telos build`) **fail closed** unless you supply a secret key via `--key-file <path>` (or the `TELOS_HMAC_KEY` environment variable) for HMAC-SHA256 authentication, or explicitly opt into unkeyed SHA-256 integrity sealing with `--allow-unkeyed`. Passing both `--key-file` and `--allow-unkeyed` is rejected.

### Subcommands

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
3. **`telos verify`** — Run type/effect checking, IFDS, Z3 SMT, and GraphStats verification, and seal an `ExecutableBundle` (`.l3b`):
   ```bash
   printf 'my-secret-signing-key\n' > telos.key
   ./build/telos verify --input hello.telos --author agent:demo --key-file telos.key --out hello.l3b
   ```
   Optional relaxation flags: `--no-strict-dead-branches`, `--no-strict-dead-code`.
4. **`telos patch`** — Apply a speculative `TelosPatch` JSON, report `SDGSlicer` blast radius, and emit the verified updated module:
   ```bash
   ./build/telos patch --base hello.telos --patch add_fn.json --to sexpr --out patched.telos
   ```
5. **`telos run`** — Verify and execute natively in-process via LLVM 18 ORC JIT (accepts source files or sealed `.l3b` bundles):
   ```bash
   ./build/telos run --input hello.telos --fn main -O2
   ./build/telos run --input hello.l3b --key-file telos.key
   ```
6. **`telos build`** — Verify and compile AOT via LLVM 18 to a native ELF executable, LLVM IR, object file, and/or C ABI header:
   ```bash
   ./build/telos build --input hello.l3b --key-file telos.key -O2 \
     --out ./hello --emit-ir hello.ll --emit-obj hello.o --emit-header hello.h
   ./hello
   ```

---

## `--stdio` MCP JSON-RPC 2.0 Server

Start the persistent MCP server over `stdin`/`stdout` (1 MiB bounded line framing; JSON-RPC 2.0 strictly on `stdout`; JIT `stdout` captured safely via POSIX pipe redirection so protocol framing is never corrupted):

```bash
./build/telos --stdio --key-file telos.key
# or for local unkeyed development:
./build/telos --stdio --allow-unkeyed
```

### MCP Resources

| URI | MIME Type | Description |
|---|---|---|
| `telos://schema` | `application/schema+json` | Canonical Draft-2020-12 JSON Schema for `TelosModule` (`telos.ir.v1`) |
| `telos://sexpr-grammar` | `text/plain` | Canonical lossless bijective S-expression grammar specification |

### MCP Tools

| Tool | Purpose |
|---|---|
| `telos_get_schema` | Retrieve JSON Schema (`json-schema`) or S-expression grammar (`sexpr-spec`) |
| `telos_convert_format` | Convert between `json`, `sexpr`, and `lite3_base64` |
| `telos_verify` | Run full verification barrier and seal an `ExecutableBundle` (`bundle_base64`, `report`, `certificate`, `diagnostics`) |
| `telos_patch_and_verify` | Speculatively apply a `TelosPatch`, compute `SDGSlicer` blast radius, and verify before returning the updated module |
| `telos_run_jit` | Verify and run a function in-process via LLVM 18 ORC JIT with captured `stdout` |
| `telos_build_native` | Verify and compile AOT to native ELF executable, `.ll`, `.o`, and/or C ABI `.h` |
| `telos_inspect_graph` | Lower to `InsightGraph` and return node/edge counts, symbols, branches, and verification metrics |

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

## Roadmap

- **Milestone 0 (`project_insight`) — Complete**: Factor `insight_graph` and `insight_analysis` out of monolithic `insight_core` with `INSIGHT_ANALYSIS_ONLY=ON` (zero Clang/LLVM/L3KVG dependency) while preserving 100% backward compatibility.
- **Milestone 1 (`project_telos` v0.1) — Complete**: `TelosIR` v0.1 (`JSON` / `Lite3` / bijective S-expr), `TelosTypeChecker`, `InsightGraph` CFG+DFG lowering, IFDS + Z3 + GraphStats pre-commit barrier, speculative `TelosPatch` + `SDGSlicer`, `telos.ir.v1` sealed bundles, LLVM 18 ORC JIT & AOT native ELF / C ABI `.h` backend, `telos` CLI + `--stdio` MCP server, and the passing 3-Layer Clang-18 Bit-for-Bit Parity Gate.
- **Milestone 2 (`project_telos` v0.2) — Planned**: First-class Z3 `requires`/`ensures` contract proofs, `while` loops with `invariant`/`decreases`, test-to-contract soundness ($T \models S$), and Z3 CFG path-completeness test synthesis.
- **Milestone 3 (`project_telos` v0.3) — Planned**: Algebraic `struct`/`enum`/`result<T,E>`, bounds-tracked `slice<T>`, ownership/borrowing (`own`/`ref`/`mut_ref`), IFDS taint & typestate enforcement, and semantic AST mutation with `SpecAmbiguity` escalation.
- **Milestone 4 (`project_telos` v0.4) — Planned**: Persistent content-addressed `l3kvg` multi-module workspace, graph-native refactoring (`extract_function`, `inline_function`, `dead_code_elimination`, `modref_cluster`), `with_lock` concurrency proofs, and the `project_insight` legacy C/C++ → Telos strangler-fig bridge.
