# Project Telos Self-Hosting Compiler (Phase 1) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Build a true, standalone, Z3-verified self-hosting Telos compiler in `project_telos/self/` that compiles itself through Stage-0 (C++) → Stage-1 → Stage-2 → Stage-3 and passes a bit-for-bit fixed-point gate on both emitted LLVM 18 `.ll` IR and native ELF `.o` objects.

**Architecture:** All compiler intelligence lives in 10 acyclic Z3-verified Telos 1.0 (`ir_version 10`) modules using flat arena-indexed IR (`vec<T>` + `i32` handles) and deterministic textual intermediates: SMT-LIB2 (`QF_BV`) passed in-process to `libz3.so` for formal verification, and merged whole-workspace LLVM 18 `.ll` passed in-process to `libLLVM-18.so` for `-O0`/`-O2`/`-O3` optimization and `.o` emission. A ~150-LOC C11 host shim (`self/shim/telos_host_shim.c`) bridges only OS/library C-ABI boundaries (`argv`, POSIX file I/O, Z3-C check, LLVM-C emit, `cc`/`ar` link).

**Architecture Diagram:**

```mermaid
graph TD
    subgraph "Host Boundary (~150 LOC C11)"
        SHIM_C["self/shim/telos_host_shim.c"]
    end
    subgraph "project_telos/self/ (10 Z3-Verified Telos Modules)"
        M1["telos_sh_shim"]
        M2["telos_sh_buf"]
        M3["telos_sh_ir"]
        M4["telos_sh_lexer"]
        M5["telos_sh_parser"]
        M6["telos_sh_typecheck"]
        M7["telos_sh_borrow"]
        M8["telos_sh_vc (SMT-LIB2 -> Z3-C)"]
        M9["telos_sh_codegen (LLVM 18 .ll -> LLVM-C)"]
        M10["telos_sh_main (CLI Driver)"]
    end
    SHIM_C --> M1
    M1 --> M2
    M2 --> M3
    M3 --> M4
    M4 --> M5
    M5 --> M6
    M5 --> M7
    M6 --> M8
    M7 --> M8
    M8 -- "VerifiedToken (0 failed VCs)" --> M9
    M9 --> M10
```

**Tech Stack:** Telos 1.0.0 GA (`project_telos/build/telos` Stage-0), LLVM 18.1 C API (`libLLVM-18.so`, `/usr/lib/llvm-18/include/llvm-c/`), Z3 C API (`libz3.so`, `/usr/include/z3.h`), C11 (`cc`), CMake 3.25+ / Ninja / CTest.

## Global Constraints

- **Self-closure invariant:** Every `.telos` module in `project_telos/self/modules/` MUST use only `Telos-SH` constructs (Section 3 of [2026-12-26-telos-self-hosting-design.md](file:///home/darkfell/dev/project_telos/docs/superpowers/specs/2026-12-26-telos-self-hosting-design.md)) and MUST pass Stage-0 `telos ws verify` with `0` diagnostics before moving to the next task.
- **Exact Telos 1.0 S-expr grammar:** `(module "<name>" (ir_version 10) ...)`, `(import "<mod>" (as "<alias>"))`, `(extern "<id>" (c_name "<sym>") ...)`, `(struct "<Name>" (vis public|private) (field <f> <T>) ...)`, `(handle "RawBuf")` for opaque C pointers, `(strz_as_slice (str_z "..."))` for byte slices.
- **Exact Stage-0 LLVM ABI:** `slice<u8>` = `{ ptr, i64 }` (16B), `vec<T>` = `{ ptr, i64, i64 }` (24B: `data`, `len`, `cap`), `result<T,E>` = `{ i32, payload }` (`tag=0` Ok, `tag=1` Err).
- **Zero Clang dependency, zero subprocesses for IR/SMT:** All LLVM optimization/object emission runs in-process via `libLLVM-18.so`; all Z3 solving runs in-process via `libz3.so`. Only final `.a` (`ar`) and ELF (`cc`) linking invoke system linkers via `fork`/`execvp`.
- **Fixed-point determinism:** No wall-clock timestamps, pointer addresses, or randomized hashes in emitted `.ll` or `.o`. `sha256(stage2.ll) == sha256(stage3.ll)` and `sha256(stage2.o) == sha256(stage3.o)`.

---

## File Map

| File | Responsibility |
| :--- | :--- |
| [self/telos.workspace.json](file:///home/darkfell/dev/project_telos/self/telos.workspace.json) | Self-hosting workspace manifest listing all 10 modules |
| [self/shim/telos_host_shim.c](file:///home/darkfell/dev/project_telos/self/shim/telos_host_shim.c) | ~150-LOC C11 shim: `argv`, file I/O, stdout/stderr, Z3-C check, LLVM-C emit, `ar`/`cc` link |
| [self/modules/telos_sh_shim.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_shim.telos) | `extern` C-FFI bindings + safe slice/vec wrappers over `telos_host_shim.c` |
| [self/modules/telos_sh_buf.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_buf.telos) | `ByteBuf` / `StringPool` / integer & hex formatting / FNV-1a / span equality |
| [self/modules/telos_sh_ir.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_ir.telos) | Arena-indexed IR types (`IrType`, `IrExpr`, `IrStmt`, `IrFn`, `IrModule`, `WorkspaceIr`, `Diag`) |
| [self/modules/telos_sh_lexer.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_lexer.telos) | Zero-copy S-expr tokenizer (`Token`, line/col tracking, comments, string escapes) |
| [self/modules/telos_sh_parser.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_parser.telos) | S-expr module parser, `telos.workspace.json` loader, Kahn topological sort |
| [self/modules/telos_sh_typecheck.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_typecheck.telos) | Cross-module symbol resolution, visibility, type checking, effects, definite returns |
| [self/modules/telos_sh_borrow.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_borrow.telos) | Lexical affine ownership, borrow checker, deterministic LIFO `vec<T>` drop schedule |
| [self/modules/telos_sh_vc.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_vc.telos) | Deterministic `QF_BV` SMT-LIB2 VC generator + Z3-C barrier returning `VerifiedToken` |
| [self/modules/telos_sh_codegen.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_codegen.telos) | Deterministic whole-workspace LLVM 18 `.ll` + C11/C++20 `.h` emitter |
| [self/modules/telos_sh_main.telos](file:///home/darkfell/dev/project_telos/self/modules/telos_sh_main.telos) | `main(argc, argv)` CLI driver (`--version`, `verify`, `build`, `ws build`) |
| [tests/test_telos_self_host.sh](file:///home/darkfell/dev/project_telos/tests/test_telos_self_host.sh) | Automated Stage-0→1→2→3 fixed-point + differential test harness |
| [CMakeLists.txt](file:///home/darkfell/dev/project_telos/CMakeLists.txt) | Opt-in `TELOS_BUILD_SELF_HOST` target + `test_telos_self_host` CTest registration |

---

### Task 1: C11 Host Shim, Workspace Scaffold & `telos_sh_shim.telos` (Wave 1a)

**Files:**
- Create: `/home/darkfell/dev/project_telos/self/telos.workspace.json`
- Create: `/home/darkfell/dev/project_telos/self/shim/telos_host_shim.c`
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_shim.telos`
- Create: `/home/darkfell/dev/project_telos/tests/test_sh_wave1_shim.c`

**Interfaces:**
- Consumes: `libLLVM-18.so` (`llvm-c/Core.h`, `llvm-c/IRReader.h`, `llvm-c/Analysis.h`, `llvm-c/Target.h`, `llvm-c/TargetMachine.h`, `llvm-c/Transforms/PassBuilder.h`), `libz3.so` (`z3.h`), POSIX libc.
- Produces: 11 `extern` C11 functions (`telos_sh_set_argv`, `telos_sh_argc`, `telos_sh_argv_copy`, `telos_sh_read_file`, `telos_sh_write_file`, `telos_sh_stdout_write`, `telos_sh_stderr_write`, `telos_sh_z3_check_smt2`, `telos_sh_llvm_emit_object`, `telos_sh_link_archive`, `telos_sh_link_exe`) and their typed Telos wrappers in `telos_sh_shim.telos`.

- [ ] **Step 1: Write failing C unit test for the host shim (`tests/test_sh_wave1_shim.c`)**

```c
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern void telos_sh_set_argv(int32_t argc, void* argv);
extern int32_t telos_sh_argc(void);
extern int64_t telos_sh_argv_copy(int32_t idx, void* out, int64_t cap);
extern int64_t telos_sh_read_file(const void* path, int64_t plen, void* out, int64_t cap);
extern int32_t telos_sh_write_file(const void* path, int64_t plen, const void* data, int64_t dlen);
extern int32_t telos_sh_z3_check_smt2(const void* smt, int64_t slen, int32_t timeout_ms,
                                      void* model, int64_t mcap, int64_t* mlen_out);
extern int32_t telos_sh_llvm_emit_object(const void* ll, int64_t llen, int32_t opt_level,
                                         const void* out_path, int64_t olen,
                                         void* err, int64_t ecap);

int main(int argc, char** argv) {
    telos_sh_set_argv(argc, argv);
    assert(telos_sh_argc() == argc);

    // 1. File write + size probe + read round-trip
    const char* p = "/tmp/telos_sh_shim_test.txt";
    const char* msg = "hello-self-host";
    assert(telos_sh_write_file(p, (int64_t)strlen(p), msg, (int64_t)strlen(msg)) == 0);
    int64_t sz = telos_sh_read_file(p, (int64_t)strlen(p), NULL, 0);
    assert(sz == (int64_t)strlen(msg));
    char buf[64];
    assert(telos_sh_read_file(p, (int64_t)strlen(p), buf, sizeof(buf)) == sz);
    assert(memcmp(buf, msg, (size_t)sz) == 0);

    // 2. Z3-C UNSAT (proved) and SAT (counterexample model)
    const char* unsat_q = "(set-logic QF_BV)(declare-const x (_ BitVec 64))(assert (and (bvsgt x #x0000000000000000) (bvslt x #x0000000000000000)))";
    char model[512];
    int64_t mlen = 0;
    assert(telos_sh_z3_check_smt2(unsat_q, (int64_t)strlen(unsat_q), 5000, model, sizeof(model), &mlen) == 0);

    const char* sat_q = "(set-logic QF_BV)(declare-const x (_ BitVec 64))(assert (= x #x000000000000002a))";
    assert(telos_sh_z3_check_smt2(sat_q, (int64_t)strlen(sat_q), 5000, model, sizeof(model), &mlen) == 1);
    assert(mlen > 0);

    // 3. LLVM-C IR parse -> verify -> -O2 -> emit .o
    const char* ll =
        "target triple = \"x86_64-unknown-linux-gnu\"\n"
        "define i32 @add42(i32 %x) { %r = add nsw i32 %x, 42 ret i32 %r }\n";
    const char* obj = "/tmp/telos_sh_shim_test.o";
    char err[512];
    assert(telos_sh_llvm_emit_object(ll, (int64_t)strlen(ll), 2, obj, (int64_t)strlen(obj), err, sizeof(err)) == 0);
    assert(telos_sh_read_file(obj, (int64_t)strlen(obj), NULL, 0) > 128);
    printf("test_sh_wave1_shim PASSED\n");
    return 0;
}
```

- [ ] **Step 2: Run test to verify it fails before shim exists**

Run: `cc -O2 /home/darkfell/dev/project_telos/tests/test_sh_wave1_shim.c -o /tmp/test_sh_shim`
Expected: FAIL with undefined reference to `telos_sh_set_argv`, `telos_sh_z3_check_smt2`, `telos_sh_llvm_emit_object`.

- [ ] **Step 3: Implement `self/shim/telos_host_shim.c` (~170 LOC C11)**

Implement all 11 functions cleanly:
- `telos_sh_set_argv`, `telos_sh_argc`, `telos_sh_argv_copy`: static `(g_argc, g_argv)`, bounds-checked copy.
- `telos_sh_read_file` / `telos_sh_write_file`: NUL-terminate path into stack/heap buffer, `fopen`/`fseek`/`fread`/`fwrite`/`fclose`.
- `telos_sh_stdout_write` / `telos_sh_stderr_write`: direct `fwrite` + `fflush`.
- `telos_sh_z3_check_smt2`: `Z3_mk_config` + `Z3_set_param_value(cfg, "timeout", ...)` + `Z3_mk_context` + `Z3_mk_solver` + `Z3_solver_from_string` + `Z3_solver_check` (`Z3_L_FALSE` → `0`, `Z3_L_TRUE` → copy `Z3_model_to_string` into `model_ptr` and return `1`, `Z3_L_UNDEF` → `2`), always calling `Z3_solver_dec_ref`, `Z3_del_context`, `Z3_del_config`.
- `telos_sh_llvm_emit_object`: one-time `LLVMInitializeNativeTarget` + `LLVMInitializeNativeAsmPrinter` + `LLVMInitializeNativeAsmParser`, `LLVMContextCreate`, `LLVMCreateMemoryBufferWithMemoryRangeCopy`, `LLVMParseIRInContext`, `LLVMVerifyModule`, `LLVMCreateTargetMachine` (`LLVMRelocPIC`, `LLVMCodeModelDefault`), `LLVMCreatePassBuilderOptions` + `LLVMRunPasses(mod, "default<O0|O2|O3>", tm, opts)`, `LLVMTargetMachineEmitToFile(tm, mod, path, LLVMObjectFile, &err)`, full cleanup.
- `telos_sh_link_archive` (`ar rcs <out.a> <in.o>`) and `telos_sh_link_exe` (`fork`/`execvp("cc", argv)` parsing NUL-delimited `args_buf`, waiting with `waitpid`).

- [ ] **Step 4: Verify `test_sh_wave1_shim` compiles and passes**

Run:
```bash
cc -O2 -Wall -Wextra -I/usr/lib/llvm-18/include -c /home/darkfell/dev/project_telos/self/shim/telos_host_shim.c -o /tmp/telos_host_shim.o && \
cc -O2 /home/darkfell/dev/project_telos/tests/test_sh_wave1_shim.c /tmp/telos_host_shim.o -L/usr/lib/llvm-18/lib -lLLVM-18 -lz3 -Wl,-rpath,/usr/lib/llvm-18/lib -o /tmp/test_sh_shim && \
/tmp/test_sh_shim
```
Expected: `test_sh_wave1_shim PASSED` (exit 0).

- [ ] **Step 5: Create `self/telos.workspace.json` and `self/modules/telos_sh_shim.telos`, then Z3-verify via Stage-0**

Create `self/telos.workspace.json`:
```json
{
  "schema_version": 1,
  "workspace_name": "telos_self",
  "default_format": "sexpr",
  "modules": [
    { "name": "telos_sh_shim", "path": "modules/telos_sh_shim.telos" }
  ]
}
```
Create `self/modules/telos_sh_shim.telos` declaring all 11 `(extern "ext:..." (c_name "...") ...)` bindings plus safe public helpers `sh_read_file_vec`, `sh_write_file_slice`, `sh_argv_get_vec`, `sh_stderr_str`, `sh_stdout_str`, `sh_z3_check`, `sh_llvm_emit_obj`.

Run: `/home/darkfell/dev/project_telos/build/telos ws verify --dir /home/darkfell/dev/project_telos/self`
Expected: `"ok": true`, `"diagnostics": []`.

- [ ] **Step 6: Commit Task 1**

```bash
cd /home/darkfell/dev/project_telos && \
git add self/telos.workspace.json self/shim/telos_host_shim.c self/modules/telos_sh_shim.telos tests/test_sh_wave1_shim.c && \
git commit -m "feat(self): add C11 host shim (LLVM-C, Z3-C, POSIX) and telos_sh_shim module"
```

---

### Task 2: `telos_sh_buf.telos` & Arena-Indexed `telos_sh_ir.telos` (Wave 1b)

**Files:**
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_buf.telos`
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_ir.telos`
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json` (register `telos_sh_buf`, `telos_sh_ir`)

**Interfaces:**
- Consumes: `telos_sh_shim` (none required for pure buffer/IR ops).
- Produces:
  - `telos_sh_buf`: `StrSpan { off: i32, len: i32 }`, `buf_push_u8`, `buf_push_slice`, `buf_push_i64_dec`, `buf_push_u64_dec`, `buf_push_u64_hex16`, `buf_push_u32_hex8`, `buf_push_u8_hex2`, `pool_intern`, `pool_slice`, `span_eq_slice`, `span_eq_span`, `bytes_hash_fnv64`, `parse_i64_slice`.
  - `telos_sh_ir`: Tag constants (`TY_I32..TY_RESULT`, `EX_INT..EX_VAR_ADDR_MUT`, `ST_LET..ST_EXPR`, `EFF_READ_MEM..EFF_ALLOC`, `DIAG_PARSE..DIAG_VC`), flat arena structs (`IrType`, `IrExpr`, `IrStmt`, `IrParam`, `IrField`, `IrStruct`, `IrExtern`, `IrFn`, `IrImport`, `IrModule`, `Diag`, `VerifiedToken`, `WorkspaceIr`), and checked constructors (`ws_new`, `ws_add_type`, `ws_add_expr`, `ws_add_stmt`, `ws_add_diag`).

- [ ] **Step 1: Author `self/modules/telos_sh_buf.telos` with Z3-verified loops & bounds**

Every loop includes explicit `(invariant ...)` and `(decreases ...)`, and `pool_slice(pool, span)` proves `0 <= off <= off + len <= vec_len(pool)` before returning `subslice(...)`. Include a self-test function `test_sh_buf_all() -> i64` verifying `buf_push_i64_dec` (negative, zero, `INT64_MIN` edge, positive), `buf_push_u64_hex16`, `pool_intern` round-trip, and `parse_i64_slice`.

- [ ] **Step 2: Author `self/modules/telos_sh_ir.telos` defining all flat arenas and tag constants**

Define `WorkspaceIr` holding:
- `pool: (vec u8)` (shared string pool across all modules)
- `types: (vec (struct "IrType"))`
- `exprs: (vec (struct "IrExpr"))`
- `stmts: (vec (struct "IrStmt"))`
- `idx_list: (vec i32)` (contiguous child-index slices)
- `params: (vec (struct "IrParam"))`
- `fields: (vec (struct "IrField"))`
- `structs: (vec (struct "IrStruct"))`
- `externs: (vec (struct "IrExtern"))`
- `fns: (vec (struct "IrFn"))`
- `imports: (vec (struct "IrImport"))`
- `modules: (vec (struct "IrModule"))`
- `topo_order: (vec i32)`
- `diags: (vec (struct "Diag"))`

Include a self-test function `test_sh_ir_all() -> i64` that builds a synthetic `WorkspaceIr` with types, expressions, statements, and diagnostics and verifies arena indices and counts.

- [ ] **Step 3: Register modules in `self/telos.workspace.json`, verify with Z3, and execute self-tests via Stage-0 `telos ws run`**

Run:
```bash
/home/darkfell/dev/project_telos/build/telos ws verify --dir /home/darkfell/dev/project_telos/self && \
/home/darkfell/dev/project_telos/build/telos ws run --dir /home/darkfell/dev/project_telos/self --module telos_sh_buf --fn test_sh_buf_all && \
/home/darkfell/dev/project_telos/build/telos ws run --dir /home/darkfell/dev/project_telos/self --module telos_sh_ir --fn test_sh_ir_all
```
Expected: `0` diagnostics; both self-tests return `0` (pass).

- [ ] **Step 4: Commit Task 2**

```bash
cd /home/darkfell/dev/project_telos && \
git add self/telos.workspace.json self/modules/telos_sh_buf.telos self/modules/telos_sh_ir.telos && \
git commit -m "feat(self): add Z3-verified telos_sh_buf and flat arena telos_sh_ir"
```

---

### Task 3: S-Expr Lexer & Parser + Workspace Manifest Loader (Wave 1c)

**Files:**
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_lexer.telos`
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_parser.telos`
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json` (register `telos_sh_lexer`, `telos_sh_parser`)

**Interfaces:**
- Consumes: `telos_sh_shim`, `telos_sh_buf`, `telos_sh_ir`.
- Produces:
  - `telos_sh_lexer`: `Token { kind: i32, off: i32, len: i32, line: i32, col: i32 }`, `lex_sexpr(src: (slice u8), toks: (mut_ref (vec (struct "Token"))), pool: (mut_ref (vec u8)), diags: (mut_ref (vec (struct "Diag")))) -> i32`.
  - `telos_sh_parser`: `parse_module_bytes(ws: (mut_ref (struct "WorkspaceIr")), src: (slice u8)) -> i32` (returns module index or `-1`), `load_workspace_dir(ws: (mut_ref (struct "WorkspaceIr")), dir_path: (slice u8)) -> i32` (parses `telos.workspace.json`, loads every `.telos` file via `telos_sh_shim`, computes deterministic Kahn topological order in `ws.topo_order`, rejects import cycles).

- [ ] **Step 1: Author `self/modules/telos_sh_lexer.telos`**

Single-pass scanner with `(decreases (sub n pos))` proving termination on every input:
- Skips ASCII whitespace (`' '`, `'\t'`, `'\r'`, `'\n'`, updating `line`/`col`) and `; ... \n` comments.
- Emits `TOK_LPAREN` (`(`), `TOK_RPAREN` (`)`), `TOK_STRING` (unescaping `\"`, `\\`, `\n`, `\t`, `\r` into `pool` and storing resolved `StrSpan`), `TOK_INT` (optional `-` + digits), `TOK_IDENT` (symbols including `:`, `_`, `<`, `>`, `&`, `|`, `^`, `%`, `!`), and `TOK_EOF`.
- Records `DIAG_PARSE` on unterminated string literal.

- [ ] **Step 2: Author `self/modules/telos_sh_parser.telos`**

Parses every `Telos-SH` S-expr form into `WorkspaceIr` arenas:
- Top-level `(module "<name>" (ir_version N) decls...)` where decls are `(import ...)`, `(struct ...)`, `(extern ...)`, `(fn ...)`.
- All `Telos-SH` types (`i32`, `i64`, `u8`, `u32`, `u64`, `bool`, `void`, `(handle "RawBuf")`, `(slice u8)`, `(mut_slice u8)`, `(stack_buf u8 N)`, `(vec T)`, `(struct "Name")`, `(ref T)`, `(mut_ref T)`, `(result T E)`).
- All `Telos-SH` expressions and statements (including nested `if`/`while`/`let`/`set`/`ret`, `invariant`, `decreases`, `requires`, `ensures`, `effects`, `vis`, `export_c`, `c_name`, `vec_*`, `slice_*`, `str_z`/`strz_as_slice`, `var_addr_mut`).
- Minimal deterministic JSON extractor for `telos.workspace.json` (`"modules"` array of `{ "name": "...", "path": "..." }`) + Kahn's topological sort over `(import ...)` edges (deterministic tie-break by manifest index; emits `ImportCycle` diagnostic if `topo_order.len < modules.len`).
- Include self-test `test_sh_parser_self_parse() -> i64` that loads and parses `/home/darkfell/dev/project_telos/self` itself (all 5 Wave 1 modules!) AND asserts malformed S-expr fails closed with a diagnostic.

- [ ] **Step 3: Verify with Stage-0 Z3 and run parser self-test**

Run:
```bash
/home/darkfell/dev/project_telos/build/telos ws verify --dir /home/darkfell/dev/project_telos/self && \
/home/darkfell/dev/project_telos/build/telos ws build --dir /home/darkfell/dev/project_telos/self \
  --emit-lib /tmp/libtelos_sh_w1.a && \
/home/darkfell/dev/project_telos/build/telos ws run --dir /home/darkfell/dev/project_telos/self \
  --module telos_sh_lexer --fn test_sh_lexer_all
```
Expected: `0` diagnostics, `test_sh_lexer_all` returns `0`, and `test_sh_parser_self_parse` parses all Wave 1 `.telos` files with `0` errors.

- [ ] **Step 4: Commit Task 3**

```bash
cd /home/darkfell/dev/project_telos && \
git add self/telos.workspace.json self/modules/telos_sh_lexer.telos self/modules/telos_sh_parser.telos && \
git commit -m "feat(self): add Z3-verified S-expr lexer, parser, and workspace manifest loader"
```

---

### Task 4: Cross-Module Type & Effect Checker (`telos_sh_typecheck.telos` — Wave 2a)

**Files:**
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_typecheck.telos`
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json`

**Interfaces:**
- Consumes: `telos_sh_buf`, `telos_sh_ir`.
- Produces: `typecheck_workspace(ws: (mut_ref (struct "WorkspaceIr"))) -> i32` (returns `0` on success, non-zero with populated `ws.diags` on any error; populates resolved `type_id`, `callee_mod`, `callee_idx`, and `struct_mod`/`struct_idx` directly on IR nodes).

- [ ] **Step 1: Author `self/modules/telos_sh_typecheck.telos`**

Implements 3 clean passes over `ws.topo_order`:
1. **Symbol Resolution:** Resolves every `(struct "Name")` / `(struct "alias::Name")` reference and validates `(vis public)` for cross-module references (`VisibilityError` if accessing a `private` struct or function from another module).
2. **Expression & Statement Type Checking:** Maintains lexical scope stack (`ScopeVar { name_span, type_id, depth }`); checks all operators, casts, `struct_init` field count & types, `(field e fname)`, `(deref e)`, `(ref x)` / `(mut_ref x)`, `slice_*`, `vec_*`, `ok`/`err`/`is_ok`/`unwrap_ok`/`unwrap_err`, `(call ...)` arg counts & types, `(ret ...)` matching function return type, and definite return on all non-`void` control-flow paths.
3. **Contract & Effect Checking:** Typechecks `(requires ...)`, `(ensures ...)` (binding `result` to return type), `(invariant ...)` (`bool`), `(decreases ...)` (`i64`), and enforces transitive effect containment (`callee.effects ⊆ caller.effects`, plus `read_mem`/`write_mem`/`alloc`/`ffi` rules for `deref`, `vec_*`, `extern` calls).

- [ ] **Step 2: Add positive + negative differential tests in `telos_sh_typecheck.telos`**

Include `test_sh_typecheck_all() -> i64` verifying:
- Valid multi-module program passes (`0` diags).
- Type mismatch (`i32` vs `i64`), private symbol access across import, effect violation (calling `alloc` fn from `pure` fn), and missing return path are all rejected fail-closed with distinct error codes.

- [ ] **Step 3: Verify with Stage-0 Z3 and run `test_sh_typecheck_all`**

Run:
```bash
/home/darkfell/dev/project_telos/build/telos ws verify --dir /home/darkfell/dev/project_telos/self && \
/home/darkfell/dev/project_telos/build/telos ws run --dir /home/darkfell/dev/project_telos/self --module telos_sh_typecheck --fn test_sh_typecheck_all
```
Expected: `0` diagnostics, `test_sh_typecheck_all` returns `0`.

- [ ] **Step 4: Commit Task 4**

```bash
cd /home/darkfell/dev/project_telos && \
git add self/telos.workspace.json self/modules/telos_sh_typecheck.telos && \
git commit -m "feat(self): add cross-module type, visibility, and effect checker"
```

---

### Task 5: Lexical Affine Borrow Checker & LIFO Drop Scheduler (`telos_sh_borrow.telos` — Wave 2b)

**Files:**
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_borrow.telos`
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json`
- Modify: `/home/darkfell/dev/project_telos/self/modules/telos_sh_ir.telos` (if needed: `DropSite { fn_idx, stmt_idx, local_slot }` table on `WorkspaceIr`)

**Interfaces:**
- Consumes: `telos_sh_buf`, `telos_sh_ir`.
- Produces: `borrowcheck_workspace(ws: (mut_ref (struct "WorkspaceIr"))) -> i32` (validates affine ownership & borrows across all modules and populates deterministic LIFO `vec<T>` drop schedules for `telos_sh_codegen`).

- [ ] **Step 1: Author `self/modules/telos_sh_borrow.telos`**

For each function in `ws.topo_order`:
- Classifies types as `Copy` (scalars, `slice`, `mut_slice`, `raw_ptr`, `ref`, structs whose fields are all `Copy`) vs `Owned/Move` (`vec<T>`, structs containing `vec<T>`).
- Tracks per-local state (`STATE_LIVE`, `STATE_MOVED`, `immut_borrows: i32`, `mut_borrowed: bool`, `scope_depth: i32`).
- Rejects:
  - `UseAfterMove`: reading, borrowing, or moving an already-moved non-Copy local.
  - `UseAfterMoveInLoop`: moving an outer-scope non-Copy local inside a `while` body.
  - `BorrowConflict`: taking `mut_ref` while any `ref`/`mut_ref` is active, or `ref` while `mut_ref` is active.
  - `MoveOutOfBorrow`: moving a local while borrowed.
  - `EscapingBorrow`: returning a `ref`/`mut_ref`/`slice` derived from a local variable.
- Records deterministic LIFO drop list for every still-`LIVE` owned local when leaving a block or executing `(ret ...)` (skipping the returned variable itself, which moves ownership to the caller).

- [ ] **Step 2: Verify with Stage-0 Z3 and run `test_sh_borrow_all`**

`test_sh_borrow_all` checks: valid move-into-ret, valid scoped borrow + later move, `UseAfterMove` rejection, `UseAfterMoveInLoop` rejection, `BorrowConflict` rejection, `EscapingBorrow` rejection, and LIFO drop-order count.

Run:
```bash
/home/darkfell/dev/project_telos/build/telos ws verify --dir /home/darkfell/dev/project_telos/self && \
/home/darkfell/dev/project_telos/build/telos ws run --dir /home/darkfell/dev/project_telos/self --module telos_sh_borrow --fn test_sh_borrow_all
```
Expected: `0` diagnostics, `test_sh_borrow_all` returns `0`.

- [ ] **Step 3: Commit Task 5**

```bash
cd /home/darkfell/dev/project_telos && \
git add self/telos.workspace.json self/modules/telos_sh_ir.telos self/modules/telos_sh_borrow.telos && \
git commit -m "feat(self): add lexical affine borrow checker and LIFO vec drop scheduler"
```

---

### Task 6: Deterministic SMT-LIB2 VC Prover & Z3-C Barrier (`telos_sh_vc.telos` — Wave 3)

**Files:**
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_vc.telos`
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json`

**Interfaces:**
- Consumes: `telos_sh_shim`, `telos_sh_buf`, `telos_sh_ir`.
- Produces: `verify_workspace_vcs(ws: (mut_ref (struct "WorkspaceIr")), timeout_ms: i32) -> (struct "VerifiedToken")` (`ok == true` ONLY if every VC across all modules returns `UNSAT` from `libz3.so`).

- [ ] **Step 1: Author SMT-LIB2 `QF_BV` expression translator & SSA environment in `telos_sh_vc.telos`**

- Maps types to SMT-LIB2 sorts: `i64`/`u64` → `(_ BitVec 64)`, `i32`/`u32` → `(_ BitVec 32)`, `u8` → `(_ BitVec 8)`, `bool` → `Bool`.
- Models `slice<u8>` and `vec<T>` lengths as symbolic `(_ BitVec 64)` variables (`len_v`) constrained with `(bvsge len_v #x0000000000000000)`; updates `len_v'` on `vec_push` (`bvadd len_v #x0000000000000001`), `vec_extend_slice`, `vec_clear` (`#x0000000000000000`), `vec_new` (`#x0000000000000000`).
- Maintains path condition stack (`path_conds: vec<StrSpan>`) and per-variable SSA version counters so `if`/`else` branches and `set` assignments emit sound, deterministic SSA constants `v_<slot>_<ver>`.

- [ ] **Step 2: Author VC discharge engine calling `telos_sh_z3_check_smt2` in-process**

For every function in `ws.topo_order`:
1. Assume parameter non-negative length axioms and `(requires ...)` clauses.
2. Walk statements emitting negated VC checks (`(assert (and <path_cond> (not <goal>)))`) and discharging via `sh_z3_check`:
   - **Signed overflow:** 65-bit / 33-bit sign-extended equivalence for signed `add`/`sub`/`mul` (emitting `SignedOverflow` + Z3 counterexample model on `SAT`).
   - **Div/Mod-by-zero:** divisor `!= 0` and signed `!(lhs == INT_MIN && rhs == -1)` (`DivByZero`).
   - **Bounds:** `0 <= idx < len` for `slice_index`, `slice_set`, `vec_borrow`, `vec_borrow_mut`, `vec_set`, and `0 <= off && 0 <= sublen && off + sublen <= len` for `subslice` (`SliceOutOfBounds`).
   - **Modular calls:** prove callee `(requires ...)` at call site (`ContractViolation`); assume callee `(ensures ...)` on fresh symbolic return value (and havoc mutated `mut_ref` targets).
   - **Inductive `while` loops:** (a) prove `invariant` holds on entry; (b) havoc loop-modified vars, assume `invariant ∧ cond`, prove `decreases >= 0`, walk loop body, prove `invariant'` and `decreases' < decreases` (`LoopInvariantViolation` / `LoopTerminationFailure`); (c) after loop, havoc modified vars and assume `invariant ∧ (not cond)`.
   - **Postconditions:** at every `(ret expr)`, bind `result` and prove `(ensures ...)` (`ContractViolation`).
3. Populate `VerifiedToken { ok, vc_passed, loops_proved, bounds_proved, overflow_proved }`. Mark per-function `overflow_proved` flag on `IrFn` so `telos_sh_codegen` emits `nsw` only when formally proved.

- [ ] **Step 3: Build & run differential Z3 VC tests (linking `telos_host_shim.o -lz3`)**

Run a native test binary compiled by Stage-0 linking `telos_host_shim.o -lLLVM-18 -lz3` that runs `verify_workspace_vcs` on:
- Valid contract + inductive loop + bounds-checked slice loop → `VerifiedToken.ok == true`, `vc_passed > 0`, `loops_proved >= 1`.
- Buggy signed overflow, divide-by-zero, slice out-of-bounds, broken postcondition, and non-decreasing loop → each returns `VerifiedToken.ok == false` with the exact diagnostic code and non-empty Z3 counterexample model!
- All existing `self/modules/*.telos` modules (Waves 1–3) → `VerifiedToken.ok == true`!

- [ ] **Step 4: Commit Task 6**

```bash
cd /home/darkfell/dev/project_telos && \
git add self/telos.workspace.json self/modules/telos_sh_vc.telos && \
git commit -m "feat(self): add deterministic SMT-LIB2 VC prover and Z3-C verification barrier"
```

---

### Task 7: Deterministic LLVM 18 `.ll` & C Header Codegen (`telos_sh_codegen.telos` — Wave 4a)

**Files:**
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_codegen.telos`
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json`

**Interfaces:**
- Consumes: `telos_sh_buf`, `telos_sh_ir`.
- Produces:
  - `emit_workspace_llvm_ir(ws: (ref (struct "WorkspaceIr")), tok: (ref (struct "VerifiedToken")), out_ll: (mut_ref (vec u8))) -> i32` (fail-closed: immediately returns `-1` if `tok.ok == false`!).
  - `emit_workspace_c_header(ws: (ref (struct "WorkspaceIr")), tok: (ref (struct "VerifiedToken")), out_h: (mut_ref (vec u8))) -> i32`.

- [ ] **Step 1: Author LLVM 18 type, string-constant, and declaration emitter**

- Header: `target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"` and `target triple = "x86_64-unknown-linux-gnu"`.
- Deterministic type declarations in topological order:
  - `%telos.slice.u8 = type { ptr, i64 }`
  - `%telos.vec.<id> = type { ptr, i64, i64 }`
  - `%struct.<mod>__<Name> = type { <field_tys...> }`
  - `%telos.result.<id> = type { i32, [<N> x i64] }` (aligned payload matching Stage-0 `build_tagged_union_type`)
- Private unnamed_addr global constants `@.str.<k>` for all `(str_z "...")` literals in deterministic AST traversal order.
- Standard `declare` lines for `malloc`, `realloc`, `free`, `memcpy`, `memcmp`, `memset`, `abort` + every `(extern ...)` in workspace.
- Internal helper routines emitted once per workspace: `@__telos_vec_grow(ptr %v, i64 %elem_sz, i64 %min_cap)` (exact `realloc` doubling growth with `abort()` on OOM).

- [ ] **Step 2: Author proof-powered function body & statement/expression `.ll` emitter**

- Function headers:
  - `(export_c true)` → `define <ret> @<name>(...)` with SysV C-ABI parameter lowering (`ref<T>` → `ptr readonly nonnull`, `mut_ref<T>` → `ptr noalias nonnull`).
  - `(export_c false)` → `define internal <ret> @__telos_<mod>__<name>(...)`.
  - Pure functions (`effects == 0`) annotated with `nounwind willreturn memory(none)`.
- All locals allocated in entry basic block (`alloca`) with sequential deterministic SSA names `%t0`, `%t1`, ... and deterministic block labels `bb0`, `bb1`, ...
- Proof-powered instructions: `add nsw`/`sub nsw`/`mul nsw` when `fn.overflow_proved == true`; `getelementptr inbounds` on verified slices/vecs; `slice_eq` via length check + `memcmp`; `vec_push` / `vec_extend_slice` via `@__telos_vec_grow` + `memcpy`; LIFO `free()` drops emitted from `telos_sh_borrow`'s drop table on block exit and before every `ret`.
- `emit_workspace_c_header`: emits `#pragma once`, `#include <stdint.h>`, `#include <stdbool.h>`, `#include <stddef.h>`, `extern "C"` guards, C struct typedefs, and C prototypes for all `(export_c true)` functions.

- [ ] **Step 3: Verify with Stage-0 Z3 and run differential execution parity test**

Compile a multi-module `Telos-SH` test program (using structs, `vec<T>`, `slice<u8>`, loops, imports, and `extern`) with BOTH Stage-0 `telos` AND `emit_workspace_llvm_ir` + `telos_sh_llvm_emit_object` + `cc`; verify LLVM IR passes `LLVMVerifyModule` cleanly and native binary produces bit-for-bit identical exit code and output!

- [ ] **Step 4: Commit Task 7**

```bash
cd /home/darkfell/dev/project_telos && \
git add self/telos.workspace.json self/modules/telos_sh_codegen.telos && \
git commit -m "feat(self): add deterministic LLVM 18 .ll and C ABI header codegen"
```

---

### Task 8: CLI Driver (`telos_sh_main.telos`), CMake Wiring & Stage-0→1→2→3 Fixed-Point Gate (Wave 4b)

**Files:**
- Create: `/home/darkfell/dev/project_telos/self/modules/telos_sh_main.telos`
- Create: `/home/darkfell/dev/project_telos/tests/test_telos_self_host.sh`
- Modify: `/home/darkfell/dev/project_telos/self/telos.workspace.json`
- Modify: `/home/darkfell/dev/project_telos/CMakeLists.txt` (add `option(TELOS_BUILD_SELF_HOST ...)` and `test_telos_self_host`)

**Interfaces:**
- Consumes: all 9 prior `telos_sh_*` modules.
- Produces: standalone native ELF compiler binaries `telos_stage1`, `telos_stage2`, `telos_stage3` supporting `--version`, `verify --dir <ws>|--input <file>`, `build`, and `ws build --dir <ws> [-O0|-O2|-O3] [--emit-ir <ll>] [--emit-obj <o>] [--emit-lib <a>] [--emit-header <h>] [--emit-exe <exe>] [--link-obj <o>] [-L<dir>] [-l<lib>]`.

- [ ] **Step 1: Author `self/modules/telos_sh_main.telos`**

- Entry point:
  ```lisp
  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params (argc i32) (argv (handle "RawBuf")))
    (ret i32)
    (effects ffi io read_mem write_mem alloc)
    (body
      (call "shim::sh_set_argv" (var argc) (var argv))
      (ret (call "run_cli"))))
  ```
- Parses CLI args via `shim::sh_argc` / `shim::sh_argv_get_vec`.
- Orchestrates `load_workspace_dir` (or `parse_module_bytes` for `--input`) → `typecheck_workspace` → `borrowcheck_workspace` → `verify_workspace_vcs` → `emit_workspace_llvm_ir` → optional `sh_write_file_slice` (`.ll` / `.h`) → `sh_llvm_emit_object` (`.o`) → `sh_link_archive` (`.a`) → `sh_link_exe` (`cc ... -o <exe>`).
- Prints structured diagnostics to stderr on any failure and returns non-zero (`1` parse/type/borrow/IO, `2` Z3 VC failure).

- [ ] **Step 2: Author `tests/test_telos_self_host.sh` (the Ultimate 3-Stage Fixed-Point & Differential Gate)**

```bash
#!/usr/bin/env bash
set -euo pipefail
TELOS_STAGE0="$1"
SELF_DIR="$2"
OUT_DIR="$3"
mkdir -p "$OUT_DIR"

# 0. Compile C11 host shim
cc -O2 -Wall -Wextra -I/usr/lib/llvm-18/include \
  -c "$SELF_DIR/shim/telos_host_shim.c" -o "$OUT_DIR/telos_host_shim.o"

# 1. Stage-0 (C++) -> Stage-1 (Telos)
"$TELOS_STAGE0" ws build --dir "$SELF_DIR" -O2 \
  --emit-exe "$OUT_DIR/telos_stage1" \
  --link-obj "$OUT_DIR/telos_host_shim.o" \
  -L/usr/lib/llvm-18/lib -lLLVM-18 -lz3

# 2. Stage-1 (Telos) -> Stage-2 (Telos) [self-verifies all 10 modules via Z3-C!]
"$OUT_DIR/telos_stage1" ws build --dir "$SELF_DIR" -O2 \
  --emit-ir  "$OUT_DIR/stage2.ll" \
  --emit-obj "$OUT_DIR/stage2.o" \
  --emit-exe "$OUT_DIR/telos_stage2" \
  --link-obj "$OUT_DIR/telos_host_shim.o" \
  -L/usr/lib/llvm-18/lib -lLLVM-18 -lz3

# 3. Stage-2 (Telos) -> Stage-3 (Telos) [fixed-point self-compilation!]
"$OUT_DIR/telos_stage2" ws build --dir "$SELF_DIR" -O2 \
  --emit-ir  "$OUT_DIR/stage3.ll" \
  --emit-obj "$OUT_DIR/stage3.o" \
  --emit-exe "$OUT_DIR/telos_stage3" \
  --link-obj "$OUT_DIR/telos_host_shim.o" \
  -L/usr/lib/llvm-18/lib -lLLVM-18 -lz3

# 4. Hard bit-for-bit fixed-point assertions
H_LL2=$(sha256sum "$OUT_DIR/stage2.ll" | awk '{print $1}')
H_LL3=$(sha256sum "$OUT_DIR/stage3.ll" | awk '{print $1}')
H_O2=$(sha256sum "$OUT_DIR/stage2.o"  | awk '{print $1}')
H_O3=$(sha256sum "$OUT_DIR/stage3.o"  | awk '{print $1}')
echo "stage2.ll sha256: $H_LL2"
echo "stage3.ll sha256: $H_LL3"
echo "stage2.o  sha256: $H_O2"
echo "stage3.o  sha256: $H_O3"
test "$H_LL2" = "$H_LL3"
test "$H_O2"  = "$H_O3"

# 5. Differential fail-closed rejection checks (Stage-2 rejects invalid programs)
#   - signed overflow, div-by-zero, slice OOB, use-after-move, type mismatch
"$OUT_DIR/telos_stage2" --version
echo "SELF-HOST FIXED POINT VERIFIED: Stage-2 == Stage-3 (IR + ELF .o bit-for-bit identical)"
```
*(Expand Step 5 in the actual script with concrete temp `.telos` fixtures asserting non-zero exit codes for overflow, div-by-zero, slice OOB, use-after-move, and type mismatch, plus zero exit & matching return value for a valid multi-module fixture!)*

- [ ] **Step 3: Wire `TELOS_BUILD_SELF_HOST` into `project_telos/CMakeLists.txt`**

```cmake
option(TELOS_BUILD_SELF_HOST "Build and verify 3-stage self-hosting Telos compiler (project_telos/self)" OFF)
if(TELOS_BUILD_SELF_HOST)
    add_test(NAME test_telos_self_host
        COMMAND "${CMAKE_CURRENT_SOURCE_DIR}/tests/test_telos_self_host.sh"
                "$<TARGET_FILE:telos>"
                "${CMAKE_CURRENT_SOURCE_DIR}/self"
                "${CMAKE_CURRENT_BINARY_DIR}/self_host"
    )
endif()
```

- [ ] **Step 4: Run full 3-stage self-host CTest gate AND full Stage-0 CTest suite**

Run:
```bash
cmake -S /home/darkfell/dev/project_telos -B /home/darkfell/dev/project_telos/build -DTELOS_BUILD_SELF_HOST=ON && \
cmake --build /home/darkfell/dev/project_telos/build -j$(nproc) && \
ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure -j4
```
Expected: **19/19 CTests PASS (100%)**, including `test_telos_self_host` printing identical `sha256` hashes for `stage2.ll == stage3.ll` and `stage2.o == stage3.o`!

- [ ] **Step 5: Commit Task 8 & push to `origin/main`**

```bash
cd /home/darkfell/dev/project_telos && \
git add self/telos.workspace.json self/modules/telos_sh_main.telos tests/test_telos_self_host.sh CMakeLists.txt && \
git commit -m "feat(self): achieve Stage-0->1->2->3 bit-for-bit self-hosting Telos compiler" && \
git push origin main
```
