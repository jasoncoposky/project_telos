# Track C — Milestone C1: Self-Hosting Phase 2A Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Expand the pure-Telos self-hosted compiler (`project_telos/self/`) so `telos_stage2` preserves a bit-for-bit Stage-2 == Stage-3 fixed point AND natively verifies, executes `ws test` (112 tests), and compiles 4/6 production ecosystem repos (`project_lithos`, `project_dendron`, `project_morphekvg`, `project_morphe`) with 100% CTest parity.

**Architecture:** Split `telos_sh_parser.telos` cleanly into `telos_sh_parser_expr.telos` + `telos_sh_parser.telos`; add `telos_sh_ct.telos` (pure-Telos constant-time verifier), `telos_sh_abi.telos` (SysV x86_64 layout & eightbyte classifier), and `telos_sh_header.telos` (Stage-0-compatible C11/C++20 header emitter); emit thin LLVM C-ABI wrapper thunks for `(export_c true)` functions; add ~30 LOC to `self/shim/telos_host_shim.c` (`cpu`, `run_exe`, `unlink`).

**Architecture Diagram:**

```mermaid
graph TD
    SHIM["telos_host_shim.c (+30 LOC C11)"] --> M1["telos_sh_shim..lexer"]
    M1 --> P1["telos_sh_parser_expr"] --> P2["telos_sh_parser"]
    P2 --> TC["telos_sh_typecheck"]
    P2 --> BR["telos_sh_borrow"]
    TC --> CT["telos_sh_ct (Constant-Time)"]
    TC --> VC["telos_sh_vc_smt -> telos_sh_vc"]
    BR --> VC
    TC --> ABI["telos_sh_abi (SysV x86_64)"]
    ABI --> HDR["telos_sh_header (.h)"]
    ABI --> CG["telos_sh_codegen_ty -> expr -> codegen"]
    HDR --> CG
    VC --> CG
    CT --> MAIN["telos_sh_main (CLI + ws test)"]
    CG --> MAIN
```

**Tech Stack:** Pure Z3-verified Telos (`ir_version 10` inside `self/modules/*.telos` so Stage-0 AND Stage-1/2 compile it!), C11 host shim (`libLLVM-18.so`, `libz3.so`), CMake/CTest.

## Global Constraints
- **Zero new C++20 compiler code**: All compiler passes live in Z3-verified `project_telos/self/modules/*.telos` (except the ~30 LOC C11 shim delta in `self/shim/telos_host_shim.c`, compiled with `cc -std=c11 -O2 -Wall -Wextra -Werror`).
- **Per-module wire cap**: Keep every `self/modules/*.telos` file well under `80 KB` so Stage-0's 1 MiB Lite3 wire limit is never approached.
- **Stage-0 self-closure**: Every module in `self/modules/` must stay valid `ir_version 10` Telos-SH so Stage-0 compiles Stage-1 cleanly AND Stage-1/2/3 self-verify and compile themselves with bit-for-bit `stage2.ll == stage3.ll` and `stage2.o == stage3.o`.
- **Zero regressions**: All existing 21 non-self-host `project_telos` CTests remain 100% green; never disturb running daemons (`lithos_server` :8080, `morphe_cdc_relay` :8090/:5558, Prisma Studio :4174).

---

### Task C1.1: Split `telos_sh_parser` + Extend C11 Shim & CMake CLI Parity

**Files:**
- Modify: `/home/darkfell/dev/project_telos/self/shim/telos_host_shim.c`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_shim.telos`
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_parser_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_parser.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_main.telos`
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json`

**Interfaces:**
- Produces: `telos_sh_llvm_emit_object_ex`, `telos_sh_run_exe`, `telos_sh_unlink`; modular `< 65 KB` `telos_sh_parser_expr.telos` + `telos_sh_parser.telos`; CLI flags `--lto`, `--depfile`, `--cpu`, `--emit-archive`, `--emit-shared`, `--allow-unkeyed`, `--no-strict-dead-branches`, `--no-strict-dead-code`, `--entry-module`, `--entry-fn`.

- [ ] **Step 1: Extend `self/shim/telos_host_shim.c` and `telos_sh_shim.telos`**
  Add `telos_sh_llvm_emit_object_ex` (passing `cpu_ptr, cpu_len`; if `"native"`, query `LLVMGetHostCPUName()` + `LLVMGetHostCPUFeatures()`, else use cpu string with empty features; keep `telos_sh_llvm_emit_object` forwarding with `"generic"`), `telos_sh_run_exe(path_ptr, path_len)` (direct `fork`/`execv`/`waitpid` returning exit code), and `telos_sh_unlink(path_ptr, path_len)` (`unlink(path)`). Verify compiles with `cc -std=c11 -O2 -Wall -Wextra -Werror`.
- [ ] **Step 2: Split `telos_sh_parser.telos` into `telos_sh_parser_expr.telos` + `telos_sh_parser.telos`**
  Move type/expr/stmt parsing helpers cleanly into `telos_sh_parser_expr.telos` and register it in `self/telos.workspace.json` before `telos_sh_parser`. Both files must be `< 65 KB` and pass Stage-0 Z3 verification.
- [ ] **Step 3: Wire CMake CLI parity flags in `telos_sh_main.telos`**
  Parse `--lto`, `--depfile <path>` (write `<primary_out>: <manifest> <mod1> ...`), `--cpu <name>`, `--emit-archive <path>` (alias for `--emit-lib`), `--emit-shared <path>` (link `.o` with `cc -shared`), `--allow-unkeyed`, `--no-strict-dead-branches`, `--no-strict-dead-code`, `--entry-module`, `--entry-fn`.
- [ ] **Step 4: Verify Stage-0 -> Stage-1 -> Stage-2 -> Stage-3 fixed point**
  Run `/home/darkfell/dev/project_telos/tests/test_telos_self_host.sh /home/darkfell/dev/project_telos/build/telos /home/darkfell/dev/project_telos/self /home/darkfell/dev/project_telos/build/self_host` and verify bit-for-bit fixed point passes!
- [ ] **Step 5: Commit Task C1.1**
  Commit in `/home/darkfell/dev/project_telos` (`feat(self): split parser module and add CMake CLI/shim parity`).

---

### Task C1.2: Tier 1 (`project_lithos` Unlock) — `(rem ...)`, `(test ...)`, `(constant_time true)` + `telos_sh_ct`, `telos_sh_abi`, `telos_sh_header`, C-ABI Thunks & Native `ws test`

**Files:**
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_ir.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_parser_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_parser.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_typecheck.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc.telos`
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_ct.telos`
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_abi.telos`
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_header.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_codegen_ty.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_codegen.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_main.telos`
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json`

**Interfaces:**
- Produces: Pure-Telos constant-time verification barrier (`telos_sh_ct`), SysV x86_64 layout/classifier (`telos_sh_abi`), Stage-0-compatible C11/C++20 `.h` emitter (`telos_sh_header`), thin `export_c` C-ABI wrapper thunks, native `ws test` execution, and full `project_lithos` compilation!

- [ ] **Step 1: Add `(rem ...)`, `(test ...)`, `(origin ...)`, `(constant_time true)`, `(secret true)` to IR, parser, and typecheck**
  - Accept `(ir_version 1..13)`.
  - Parse `(rem a b)` as `OP_MOD`.
  - Parse `(test "<id>" (target "...") (args ...) (expect ...)?)` into `ws.tests` (`IrTest` arena) and typecheck each test.
  - Parse & skip `(origin ...)` metadata on `(fn ...)`.
  - Parse `(constant_time true|false)` on `(fn ...)` and optional `(secret true|false)` in param tuples.
- [ ] **Step 2: Create pure-Telos `telos_sh_ct.telos` constant-time verifier**
  Implement secret seeding (`constant_time` fn params + explicit `secret` params), `slice_len`/`vec_len` public metadata exception, fixed-point secret propagation across locals & helper calls, and fail-closed rejection of secret branches/loops/matches/indices/`div`/`rem`/externs. Wire into verification barrier before `VerifiedToken`!
- [ ] **Step 3: Create `telos_sh_abi.telos` + `telos_sh_header.telos` + thin `export_c` C-ABI thunks in `telos_sh_codegen.telos`**
  - Compute exact C struct/slice/result `(size, align, field_offsets)` and SysV x86_64 eightbyte classes (`INTEGER`, `SSE`, `MEMORY`).
  - Emit Stage-0-compatible headers (`TELOS_RESTRICT`, `TELOS_ALIGNAS`, `typedef struct ...`, guarded `telos_slice_<T>` / `telos_mut_slice_<T>` with `data`/`len` fields, `telos_result_*`, `extern "C"` prototypes).
  - Emit internal Telos functions as `@__telos_m_<mod>__<fn>` and thin C-ABI thunks `@<c_name>` for `(export_c true)` functions (except `main`).
- [ ] **Step 4: Implement native `telos_stage2 ws test` in `telos_sh_codegen.telos` & `telos_sh_main.telos`**
  Emit a `@main()` harness calling every `IrTest` in the workspace, comparing actual vs expected, printing `PASS`/`FAIL`, compiling to a temp exe, running via `telos_sh_run_exe`, unlinking temp artifacts, and exiting `0` iff all pass!
- [ ] **Step 5: Verify Tier 1 Exit Gate (`project_lithos` + 3-stage fixed point)**
  1. Run `test_telos_self_host.sh` -> bit-for-bit `stage2 == stage3`.
  2. Run `telos_stage2 ws test --dir /home/darkfell/dev/project_lithos/telos` -> **11/11 PASS** (with `lithos_sigv4_ct_eq` & `lithos_digest_ct_eq` certified constant-time!).
  3. Build `project_lithos` in a clean build dir `/tmp/build_lithos_stage2` (or rebuild `liblithos_telos.a` using `-DTELOS_EXECUTABLE=/home/darkfell/dev/project_telos/build/self_host/telos_stage2`) and run `ctest` -> **57/57 PASS**!
- [ ] **Step 6: Commit Task C1.2**
  Commit in `/home/darkfell/dev/project_telos` (`feat(self): add constant-time gate, SysV C-ABI header/thunks, native ws test — unlocks project_lithos`).

---

### Task C1.3: Tier 2 (`project_dendron` Unlock) — `u16`, `f32`/`f64`, Float Literals, `bitcast`, and Endian `slice_{load,store}`

**Files:**
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_lexer.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_ir.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_parser_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_typecheck.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_borrow.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_abi.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_header.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_codegen_ty.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_codegen_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_codegen.telos`

**Interfaces:**
- Produces: Full `u16`/`f32`/`f64` + `(bitcast ...)` + `slice_{load,store}_{u16,u32,u64}_{le,be}` support with Z3 `0 <= off && off + width <= slice_len(s)` bounds proofs and LLVM unaligned/bswap lowering; full `project_dendron` compilation!

- [ ] **Step 1: Add `TOK_FLOAT` lexing + `TY_U16`/`TY_F32`/`TY_F64` + `EX_FLOAT_LIT`/`EX_BITCAST`/`EX_SLICE_LOAD`/`EX_SLICE_STORE` in IR & parser**
- [ ] **Step 2: Add typecheck, borrow, and Z3 `QF_BV` bounds checks (`0 <= off && off + width <= len`) for `slice_load_*`/`slice_store_*` and `u16`/`f32`/`f64`/`bitcast`**
  (Also update `telos_sh_ct.telos` to propagate secret taint through `bitcast`/`slice_load_*`/`slice_store_*` and reject secret offsets!)
- [ ] **Step 3: Add LLVM 18 lowering (`float`/`double`, `fadd`/`fsub`/`fmul`/`fdiv`/`fcmp`, float casts, `bitcast`, `load`/`store align 1` + `@llvm.bswap.i16/i32/i64`) + `u16`/`float`/`double` C-ABI layout/header support**
  (Note: emit float literals in LLVM 18 IR using exact IEEE-754 hex or decimal formatting accepted by `LLVMParseIRInContext` — e.g. `0x...` or valid LLVM decimal float syntax!)
- [ ] **Step 4: Verify Tier 2 Exit Gate (`project_dendron`)**
  1. Rebuild Stage-1 -> Stage-2 (`telos_stage2`).
  2. Run `telos_stage2 ws test --dir /home/darkfell/dev/project_dendron/telos` -> **36/36 PASS**.
  3. Build `project_dendron` using `telos_stage2` (in `/tmp/build_dendron_stage2`) and run `ctest` -> **100% PASS**!
- [ ] **Step 5: Commit Task C1.3**
  Commit in `/home/darkfell/dev/project_telos` (`feat(self): add f32/f64, u16, bitcast, and endian slice_load/store — unlocks project_dendron`).

---

### Task C1.4: Tier 3 (`project_morphekvg` Unlock) — `slice_copy` & By-Value Struct SysV x86_64 C-ABI Parity

**Files:**
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_ir.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_parser_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_typecheck.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_borrow.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_ct.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_abi.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_header.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_codegen_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_codegen.telos`

**Interfaces:**
- Produces: Z3-verified `slice_copy` (`@llvm.memmove.p0.p0.i64`), full SysV x86_64 by-value `struct` return/param coercion (`sret` for `>16B` like `MorphekvgLabelEntry`/`MorphekvgAggAcc`, register pairs for `<=16B`), topological `typedef struct` C headers, and full `project_morphekvg` compilation!

- [ ] **Step 1: Implement `EX_SLICE_COPY` across IR, parser, typecheck, borrow, `telos_sh_ct`, Z3 VC (`0 <= len && dst_off + len <= dst_len && src_off + len <= src_len`), and LLVM `@llvm.memmove.p0.p0.i64`**
- [ ] **Step 2: Complete by-value struct C-ABI wrapper thunks (`sret`/`byval`/`INTEGER`/`SSE` register pairs) & `typedef struct` emission in `telos_sh_abi`, `telos_sh_header`, and `telos_sh_codegen`**
- [ ] **Step 3: Verify Tier 3 Exit Gate (`project_morphekvg`)**
  1. Rebuild `telos_stage2`.
  2. Run `telos_stage2 ws test --dir /home/darkfell/dev/project_morphekvg/telos` -> **32/32 PASS**.
  3. Build `project_morphekvg` using `telos_stage2` (in `/tmp/build_morphekvg_stage2`) and run `ctest` -> **100% PASS**!
- [ ] **Step 4: Commit Task C1.4**
  Commit in `/home/darkfell/dev/project_telos` (`feat(self): add Z3-verified slice_copy and SysV struct C-ABI thunks — unlocks project_morphekvg`).

---

### Task C1.5: Tier 4 (`project_morphe` Unlock) — `(match <result> ...)` + `telos_result_*` C-ABI Parity

**Files:**
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_ir.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_parser_expr.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_typecheck.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_borrow.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_ct.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_abi.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_header.telos`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_codegen.telos`

**Interfaces:**
- Produces: Full `(match <result> (arm "Ok" ...) (arm "Err" ...))` statement support (typecheck, affine borrow/drop, path-sensitive Z3 VC, LLVM CFG lowering), exact `telos_result_<Ok>_<Err>` C-ABI layout/header/thunks (`<=16B` register pairs + `>16B` `sret`), and full `project_morphe` compilation!

- [ ] **Step 1: Implement `ST_MATCH_RESULT` across IR, parser, typecheck, borrow, `telos_sh_ct`, Z3 VC (path-sensitive Ok/Err assumptions), and LLVM codegen**
- [ ] **Step 2: Complete `telos_result_*` SysV x86_64 layout/naming (`telos_result_u64_i32`, `telos_result_S19_MorpheKeyTagDecoded_i32`, etc.) in `telos_sh_abi`, `telos_sh_header`, and `telos_sh_codegen`**
- [ ] **Step 3: Verify Tier 4 Exit Gate (`project_morphe`)**
  1. Rebuild `telos_stage2`.
  2. Run `telos_stage2 ws test --dir /home/darkfell/dev/project_morphe/telos` -> **33/33 PASS** (verifying all 2,629 VCs natively in `telos_stage2`!).
  3. Build `project_morphe` using `telos_stage2` (in `/tmp/build_morphe_stage2`) and run `ctest` -> **100% PASS**!
- [ ] **Step 4: Commit Task C1.5**
  Commit in `/home/darkfell/dev/project_telos` (`feat(self): add result match and telos_result C-ABI thunks — unlocks project_morphe`).

---

### Task C1.6: Full 3-Stage Bit-for-Bit Fixed Point + C1 Regression Suite + Push

**Files:**
- Modify: `/home/darkfell/dev/project_telos/tests/test_telos_self_host.sh`

**Interfaces:**
- Produces: End-to-end Milestone C1 certification (`stage2.ll == stage3.ll`, `stage2.o == stage3.o`, expanded negative & differential C-ABI tests, 112/112 `ws test` across 4 ecosystem repos, 100% CTest parity across all 4 repos + 22/22 `project_telos` CTests including `test_telos_self_host`).

- [ ] **Step 1: Expand `tests/test_telos_self_host.sh` with C1 tests**
  Add fail-closed rejections for: (a) `ConstantTimeViolation` (secret branch in `constant_time` fn), (b) `SliceLoadOutOfBounds`, (c) `SliceCopyOutOfBounds`; add differential execution test covering `f64`/`bitcast`, `slice_load_u64_le`/`slice_store_u64_le`, `slice_copy`, `(match <result> ...)`, and `telos_stage2 ws test`!
- [ ] **Step 2: Run full 3-stage fixed point (`ctest -R test_telos_self_host`) + all 21 non-self-host CTests**
  Verify `sha256(stage2.ll) == sha256(stage3.ll)` and `sha256(stage2.o) == sha256(stage3.o)` AND 22/22 `project_telos` CTests PASS!
- [ ] **Step 3: Clean temp `/tmp/build_*_stage2` dirs, commit `tests/test_telos_self_host.sh`, and push `origin/main`**
