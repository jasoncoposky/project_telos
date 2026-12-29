# Milestone C3C Design Spec — Zero-C-Shim Direct FFI, Cold-Clone Bootstrap & Pure-Telos `main` Cutover

**Date:** 2026-12-29
**Status:** Approved by user
**Predecessor:** Milestone C3B (`8390e15` on `origin/main` — pure-Telos JSON, `fmt`, `explain`, 11-tool MCP server, 22/22 CTests, 3-stage fixed point, live Prisma verified)

## 1. Objective

Complete Track C (Self-Hosting Phase 3 Cutover) for `project_telos`:
1. **Eliminate `self/shim/telos_host_shim.c` 100%** by replacing all 22 C shim functions with Z3-verified pure-Telos direct FFI modules binding `libc`, `libz3`, and `libLLVM-18` (zero `.c` files linked).
2. **Archive the complete C++20 Stage-0 compiler** intact on branch `cpp` (+ annotated tag `v1.0.0-cpp-stage0`), pushed to `origin`.
3. **Cut over `main` to 100% pure-Telos** (removing `src/`, `include/`, `tests/*.cpp`, `tests/test_sh_wave1_shim.c`, and `self/shim/`) with a fast, auditable cold-clone bootstrap via compressed fixed-point LLVM 18 IR (`bootstrap/telos_stage0.ll.xz`, ~480 KB) plus a `--from-cpp` diverse-double-compiling verification mode.
4. **Verify full ecosystem & live Prisma compatibility** across all 6 sibling repositories (`project_lithos`, `project_dendron`, `project_morphekvg`, `project_morphe`, `project_morphekv`, `libconveyor`) and live Prisma Studio Bridge (`:4174`).

## 2. Architecture

```mermaid
graph TD
    subgraph "Pure-Telos Compiler (self/)"
        SHIM["telos_sh_shim.telos (stable facade)"]
        POSIX["telos_sh_posix.telos (libc POSIX FFI)"]
        Z3["telos_sh_z3_ffi.telos (libz3 C API)"]
        LLVM["telos_sh_llvm_ffi.telos (libLLVM-18 C API)"]
        SHIM --> POSIX
        SHIM --> Z3
        SHIM --> LLVM
        Z3 --> POSIX
        LLVM --> POSIX
    end

    subgraph "Cold-Clone Bootstrap (main)"
        SEED["bootstrap/telos_stage0.ll.xz (~480 KB)"]
        LLC["xz -dc | llc-18 -O2 + cc -lLLVM-18 -lz3"]
        S0["stage0/telos_stage0"]
        S1["stage1/telos_stage1"]
        S2["build/telos (Stage-2)"]
        SEED --> LLC --> S0 --> S1 --> S2
    end

    subgraph "Diverse Double-Compiling Fallback"
        CPP["branch: cpp (v1.0.0-cpp-stage0)"]
        WT["temp git worktree + C++20 Stage-0"]
        CMP["cmp stage2.ll == seed.ll"]
        CPP --> WT --> CMP
    end
```

### 2.1 Zero-C-Shim Direct FFI Layer

- **`self/modules/telos_sh_shim.telos`** retains its exact 23 public `sh_*` function signatures and effect sets (`sh_set_argv`, `sh_argc`, `sh_argv_get_vec`, `sh_read_file_vec`, `sh_read_file_vec_capped`, `sh_write_file_slice`, `sh_stdout_slice`, `sh_stderr_slice`, `sh_z3_check`, `sh_llvm_emit_obj`, `sh_llvm_emit_obj_ex`, `sh_link_archive`, `sh_link_exe`, `sh_run_exe`, `sh_run_exe_capture`, `sh_unlink`, `sh_getpid`, `sh_mkdir_p`, `sh_rename`, `sh_append_file_slice`, `sh_file_exists`, `sh_read_stdin_vec`, `sh_read_line_stdin_vec`), eliminating signature churn across all 38 other modules.
- **No duplicate C symbols:** Each C symbol `c_name` is declared in at most one module across the entire `self/` workspace.
- **Opaque handle strategy:** All C opaque pointers (`Z3_config`, `Z3_context`, `Z3_solver`, `Z3_model`, `LLVMContextRef`, `LLVMModuleRef`, `LLVMTargetRef`, `LLVMTargetMachineRef`, `LLVMMemoryBufferRef`, `LLVMTargetDataRef`, `LLVMPassBuilderOptionsRef`, `LLVMErrorRef`, `char*` returns) are represented as copyable `u64` values (SysV x86-64 ABI-identical to `void*`), converted on demand to affine `(handle "RawBuf")` via `posix::u64_to_raw` (`memcpy` 8 bytes) and back via `posix::raw_to_u64` when needed. Pointer-to-pointer C out-parameters (`LLVMModuleRef*`, `char**`, `LLVMTargetRef*`) use `(var_addr_mut ...)` of `u64` locals.

#### Module 1: `self/modules/telos_sh_posix.telos` (Zero imports, `< 45 KB`)
Direct `libc` POSIX bindings (`syscall`, `read`, `write`, `close`, `lseek`, `fsync`, `unlink`, `rename`, `mkdir`, `access`, `fork`, `execv`, `execvp`, `waitpid`, `dup2`, `getpid`, `_exit`, `strlen`, `memcpy`, `malloc`, `__errno_location`):
- **Linux x86-64 verified constants:** `SYS_openat=257`, `AT_FDCWD=-100`, `O_RDONLY=0`, `O_WRONLY=1`, `O_CREAT=64`, `O_EXCL=128`, `O_TRUNC=512`, `O_APPEND=1024`, `O_DIRECTORY=65536`, `O_NOFOLLOW=131072`, `SEEK_SET=0`, `SEEK_END=2`, `R_OK=4`, `EINTR=4`, `ENOENT=2`, `EEXIST=17`, `EINVAL=22`, `EROFS=30`.
- **Stage-0 IFDS compatibility:** File opens use `syscall(257, AT_FDCWD, path, flags, mode)` so Stage-0 Insight IFDS typestate analysis reports `0` violations across error-return paths while executing the exact `openat(2)` Linux kernel syscall.
- **Process argv storage:** `(global "g:sh_argc" ... (atomic i64) (i64 0))` and `(global "g:sh_argv" ... (atomic u64) (u64 0))`; `posix_argv_get_vec` loads `argv[idx]` via bounds-proved `slice_load_u64_le` + `strlen`.
- **Raw fd I/O (zero `FILE*`):**
  - `posix_stdout_write` / `posix_stderr_write`: loop on `write(1/2, ...)` retrying `EINTR` until all bytes written.
  - `posix_read_file_vec` / `posix_read_file_vec_capped`: validate path (non-empty, zero embedded NUL), reject directories via `openat(..., O_RDONLY | O_DIRECTORY)`, open `O_RDONLY`, stream 4096-byte chunks with `EINTR` retry directly into `out`, close fd. For capped reads, probe 1 extra byte beyond `max_bytes` to return exact `0` (complete) vs `1` (truncated).
  - `posix_write_file_slice`: open `O_WRONLY | O_CREAT | O_TRUNC` (`0644`), write all bytes with `EINTR` retry, close fd.
  - `posix_append_file_slice`: open `O_WRONLY | O_CREAT | O_APPEND` (`0644`), write all bytes with `EINTR` retry, `fsync` (ignoring `EINVAL`/`EROFS`), close fd.
  - `posix_read_stdin_vec` & `posix_read_line_stdin_vec`: backed by a lazily `malloc(4096)`-allocated global buffer (`g_stdin_buf: atomic u64`, `g_stdin_pos: atomic i64`, `g_stdin_len: atomic i64`) so both bulk reads and line-delimited JSON-RPC MCP reads (including >4 MiB oversize drain returning `-2`) run in milliseconds with zero `FILE*` buffering.
- **Filesystem & Process helpers:**
  - `posix_file_exists`: `access(path, R_OK) == 0` AND `openat(AT_FDCWD, path, O_RDONLY | O_DIRECTORY, 0) < 0` (readable non-directory, zero `struct stat` ABI dependency).
  - `posix_unlink`: `unlink(path) == 0 || errno == ENOENT`.
  - `posix_rename`: `rename(old_path, new_path) == 0`.
  - `posix_mkdir_p`: strips trailing `/`, handles `/` root, iterates components calling `mkdir(dir, 0755)` and accepting existing directories via `openat(..., O_RDONLY | O_DIRECTORY) >= 0`.
  - `posix_run_exec(prog, argv_ptrs)`: `fork()`, child redirects `STDIN -> /dev/null` and `STDOUT -> STDERR` using `EINTR`-retrying `dup2`, calls `execvp(prog, argv)`, `_exit(127)`; parent waits with `EINTR`-retrying `waitpid`, returning `0` iff `WIFEXITED && WEXITSTATUS == 0`.
  - `posix_link_archive`: builds `["ar", "rcs", out_a, obj_path, NULL]` as `(vec u64)` and invokes `posix_run_exec`.
  - `posix_link_exe`: parses NUL-delimited `args_buf` into `(vec u64)` starting with `"cc"` and ending with `0`, invokes `posix_run_exec`.
  - `posix_run_exe`: `fork()` + `execv(path, [path, NULL])` + `waitpid`, returning `WEXITSTATUS` or `128 + WTERMSIG`.
  - `posix_run_exe_capture`: `fork()`, child redirects `STDIN -> /dev/null`, opens `out_path` with `O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW` (`0600`), dups to `STDOUT` and `STDERR`, `execv(path, [path, NULL])`; parent waits and decodes status.

#### Module 2: `self/modules/telos_sh_z3_ffi.telos` (Imports `telos_sh_posix`, `< 15 KB`)
Direct `libz3` C API:
- Externs: `Z3_mk_config`, `Z3_set_param_value`, `Z3_mk_context`, `Z3_del_config`, `Z3_set_error_handler`, `Z3_mk_solver`, `Z3_solver_inc_ref`, `Z3_solver_from_string`, `Z3_get_error_code`, `Z3_solver_check`, `Z3_solver_get_model`, `Z3_model_inc_ref`, `Z3_model_to_string`, `Z3_model_dec_ref`, `Z3_solver_dec_ref`, `Z3_del_context`.
- Exported C callback `(fn "fn:z3_noop_err" ... (export_c true) (params (c u64) (e i32)) (ret void) (effects) (body (ret)))` registered via `(fn_addr "fn:z3_noop_err")`.
- Formats positive `timeout_ms` to ASCII decimal in a 32-byte `stack_buf` and passes `"timeout"` param.
- Exact return codes: `0` = UNSAT (`Z3_L_FALSE=-1`), `1` = SAT (`Z3_L_TRUE=1`, appends up to 4096 bytes of `Z3_model_to_string` to `model_out`), `2` = UNKNOWN, `-1`/`-2`/`-3` = error.

#### Module 3: `self/modules/telos_sh_llvm_ffi.telos` (Imports `telos_sh_posix`, `< 25 KB`)
Direct `libLLVM-18` C API:
- Externs: `LLVMInitializeX86TargetInfo`, `LLVMInitializeX86Target`, `LLVMInitializeX86TargetMC`, `LLVMInitializeX86AsmPrinter`, `LLVMInitializeX86AsmParser`, `LLVMContextCreate`, `LLVMCreateMemoryBufferWithMemoryRangeCopy`, `LLVMParseIRInContext`, `LLVMVerifyModule`, `LLVMGetDefaultTargetTriple`, `LLVMGetTargetFromTriple`, `LLVMGetHostCPUName`, `LLVMGetHostCPUFeatures`, `LLVMCreateTargetMachine`, `LLVMGetTarget`, `LLVMSetTarget`, `LLVMGetDataLayoutStr`, `LLVMCreateTargetDataLayout`, `LLVMSetModuleDataLayout`, `LLVMDisposeTargetData`, `LLVMCreatePassBuilderOptions`, `LLVMRunPasses`, `LLVMDisposePassBuilderOptions`, `LLVMGetErrorMessage`, `LLVMDisposeErrorMessage`, `LLVMTargetMachineEmitToFile`, `LLVMDisposeMessage`, `LLVMDisposeTargetMachine`, `LLVMDisposeModule`, `LLVMContextDispose`.
- Thread-safe one-time target init via `(global "g:sh_llvm_init" "g_telos_sh_llvm_init" (atomic i64) (i64 0))` + `atomic_cas`.
- Maps `opt_level` (`<=0` → `"default<O0>"`/0, `1` → `"default<O1>"`/1, `2` → `"default<O2>"`/2, `>=3` → `"default<O3>"`/3), `cpu` (`""`/`"generic"` → `"generic"`/`""`, `"native"` → `LLVMGetHostCPUName()`/`LLVMGetHostCPUFeatures()`, custom → NUL-terminated copy/`""`), emits PIC ELF object (`LLVMRelocPIC=2`, `LLVMCodeModelDefault=0`, `LLVMObjectFile=1`), guarantees complete cleanup of all LLVM resources on every error/success path, and appends human-readable error messages to `err_out`.

### 2.2 Archive Branch `cpp` & Pure-Telos `main` Cutover

1. **Pre-Archive Gate (on `main` before deleting C++20):**
   - `self/shim/telos_host_shim.c` deleted; `tests/test_telos_self_host.sh` links zero `.c`/`.o` files.
   - Stage-0 `ws verify --dir self` passes with `0` diagnostics.
   - Stage-0 → Stage-1 → Stage-2 → Stage-3 `--no-cache` passes bit-for-bit (`stage2.ll == stage3.ll`, `stage2.o == stage3.o`).
   - All **22/22 `project_telos` CTests PASS**.
2. **Archive Branch `cpp`:**
   - Create branch `cpp` and annotated tag `v1.0.0-cpp-stage0` at the verified zero-C-shim commit.
   - Push `origin/cpp` and `origin/v1.0.0-cpp-stage0`.
3. **Seed Generation:**
   - Compress verified `stage2.ll` with `xz -9` → `bootstrap/telos_stage0.ll.xz` (~480 KB) and record `sha256sum` in `bootstrap/telos_stage0.ll.xz.sha256`.
4. **Pure-Telos `main` Layout:**
   - Remove `src/`, `include/`, `tests/*.cpp`, `tests/test_sh_wave1_shim.c`, and `self/shim/`.
   - Keep `self/`, `bootstrap/`, `cmake/`, `stdlib/`, `docs/`, `benchmarks/`, `plugin/`, `tests/test_telos_self_host.sh`, `CMakeLists.txt`, `CMakePresets.json`, `bootstrap.sh`, `README.md`, `LICENSE`.
   - Zero compiler `.c`/`.cpp`/`.h`/`.hpp` files on `main`.
5. **Pure-Telos `CMakeLists.txt`:**
   - Uses `project(telos VERSION 1.0.0 LANGUAGES C)` (only for `cc` linker discovery; zero `g++`, zero `nlohmann-json`, zero Clang).
   - Discovers `xz`, `llc-18` (fallback `llc`), `cc`, `libLLVM-18` (`/usr/lib/llvm-18/lib`), and `libz3`.
   - Builds `${CMAKE_BINARY_DIR}/stage0/telos_stage0` from `bootstrap/telos_stage0.ll.xz` (~2s).
   - Builds `${CMAKE_BINARY_DIR}/stage1/telos_stage1` from `self/` using `telos_stage0` (re-triggers whenever any `self/modules/*.telos` or `self/telos.workspace.json` changes).
   - Builds `${CMAKE_BINARY_DIR}/telos` (Stage-2, default `ALL` target) from `self/` using `telos_stage1` with `--no-cache`.
   - Preserves `cmake --install` (`bin/telos`, `share/telos/stdlib`, `lib/cmake/Telos/TelosConfig.cmake`, `TelosMacros.cmake`).
   - Registers CTests: `telos_self_host_fixed_point` (`tests/test_telos_self_host.sh ${CMAKE_BINARY_DIR}/stage0/telos_stage0 ${CMAKE_SOURCE_DIR}/self ${CMAKE_BINARY_DIR}/self_host`) and `telos_stdlib_verify` (`${CMAKE_BINARY_DIR}/telos ws verify --dir ${CMAKE_SOURCE_DIR}/stdlib`).
6. **Upgraded `bootstrap.sh`:**
   - Default mode: checks `cmake`, `ninja`, `xz`, `llc-18`, `cc`, `libLLVM-18`, `libz3`; supports `--build-dir`, `--test`, `--install`, `--prefix`.
   - `--from-cpp` mode: creates a temporary `git worktree` at branch `cpp` (or tag `v1.0.0-cpp-stage0`), builds C++20 Stage-0, compiles `self/` Stage-1 → Stage-2 → Stage-3, and verifies `stage2.ll` matches `xz -dc bootstrap/telos_stage0.ll.xz` bit-for-bit!
   - `--update-seed` mode: runs a verified 3-stage `--no-cache` build from the current `self/`, confirms `stage2.ll == stage3.ll` and `stage2.o == stage3.o`, and updates `bootstrap/telos_stage0.ll.xz` + `.sha256`.

### 2.3 Ecosystem & Live Prisma Cutover Verification

1. Build primary `/home/darkfell/dev/project_telos/build/telos` cleanly from pure-Telos `main` via CMake (`rm -rf build && cmake -S . -B build -G Ninja && cmake --build build && ctest --test-dir build --output-on-failure`).
2. Cold-clone test in `/tmp/telos_cold_clone_test` (`git clone file:///home/darkfell/dev/project_telos ... && ./bootstrap.sh --build-dir build --test` AND `./bootstrap.sh --from-cpp`).
3. Re-verify all 6 sibling repos (`project_lithos`, `project_dendron`, `project_morphekvg`, `project_morphe`, `project_morphekv`, `libconveyor`) using the new zero-C-shim pure-Telos `/home/darkfell/dev/project_telos/build/telos`.
4. Restart live **Prisma Studio Bridge** (`:4174`) onto `/home/darkfell/dev/project_telos/build/telos` and verify live HTTP 200 on `/api/studio/health`, `/api/workspace/open`, `/api/workspace/verify`, `/api/explain`, and `/api/format`.
5. Push `origin/cpp`, `origin/v1.0.0-cpp-stage0`, and `origin/main`.

## 3. Global Constraints & Invariants

- Every `self/modules/*.telos` strictly `< 85,000` bytes (`wc -c`).
- Zero edits to `src/` or `include/` prior to archiving branch `cpp`.
- Every task passes parallel **Spec Compliance Review** + **Code Quality Review** (`PASS`) before moving on.
- Zero compiler `.c`/`.cpp`/`.h`/`.hpp` source files remaining on `main` after cutover.
- `project_telos/build/telos` remains at the exact path expected by `cmake/TelosMacros.cmake`, all 6 sibling repos, and `project_prisma/server/studio-bridge.mjs`.
