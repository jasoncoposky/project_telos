# Milestone C3C Implementation Plan — Zero-C-Shim Direct FFI, Cold-Clone Bootstrap & Pure-Telos `main` Cutover

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Eliminate `self/shim/telos_host_shim.c` 100% via pure-Telos direct FFI (`libc`, `libz3`, `libLLVM-18`), archive the C++20 compiler intact on branch `cpp` (+ tag `v1.0.0-cpp-stage0`), cut over `main` to 100% pure-Telos with compressed fixed-point LLVM IR cold-clone bootstrap + `--from-cpp` verification, and verify all 6 ecosystem repos plus live Prisma Studio Bridge (`:4174`).

**Architecture:** Split direct FFI cleanly into `telos_sh_posix.telos` (raw POSIX fd I/O, process exec, filesystem, argv), `telos_sh_z3_ffi.telos` (`libz3` C API), and `telos_sh_llvm_ffi.telos` (`libLLVM-18` C API), behind the unchanged public facade `telos_sh_shim.telos`. After passing the full 22/22 CTest + 3-stage fixed-point gate with zero `.c` files linked, archive branch `cpp`, generate `bootstrap/telos_stage0.ll.xz`, rewrite `CMakeLists.txt` and `bootstrap.sh` for pure-Telos `main`, and verify cold-clone bootstrap, all 6 sibling repos, and live Prisma Studio Bridge.

**Architecture Diagram:**

```mermaid
graph TD
    subgraph "Task C3C.1 & C3C.2: Zero-C-Shim Direct FFI"
        SHIM["telos_sh_shim.telos"]
        POSIX["telos_sh_posix.telos"]
        Z3["telos_sh_z3_ffi.telos"]
        LLVM["telos_sh_llvm_ffi.telos"]
        SHIM --> POSIX
        SHIM --> Z3
        SHIM --> LLVM
        Z3 --> POSIX
        LLVM --> POSIX
    end

    subgraph "Task C3C.3: Archive cpp & Pure-Telos main"
        CPP["git branch cpp + tag v1.0.0-cpp-stage0"]
        SEED["bootstrap/telos_stage0.ll.xz + .sha256"]
        CMAKE["CMakeLists.txt + bootstrap.sh (pure-Telos)"]
        CPP --> SEED --> CMAKE
    end

    subgraph "Task C3C.4: Ecosystem & Live Prisma Cutover"
        COLD["Cold-clone + --from-cpp verification"]
        ECOSYS["6 sibling repos (136 ws test + 101 CTests)"]
        PRISMA["Prisma Studio Bridge (:4174) live cutover"]
        CMAKE --> COLD --> ECOSYS --> PRISMA
    end
```

**Tech Stack:** Telos IR v10 (Z3-verified self-hosting compiler), Linux x86-64 POSIX `libc`, `libz3`, `libLLVM-18`, `llc-18`, `xz`, `cc`, CMake + Ninja, bash, Python 3.

## Global Constraints

- Every `self/modules/*.telos` strictly `< 85,000` bytes (`wc -c`).
- Zero edits to `src/` or `include/` before creating branch `cpp` (`v1.0.0-cpp-stage0`).
- Zero duplicate `c_name` across `(extern ...)` declarations in `self/modules/*.telos`.
- Stage-0 `ws verify --dir self` MUST report `0` diagnostics (`0` typestate violations) before archiving `cpp`.
- Every task requires parallel Spec Compliance Review + Code Quality Review (`PASS`) before proceeding.

---

### Task C3C.1: Pure-Telos POSIX Direct FFI (`telos_sh_posix.telos`)

**Files:**
- Create: `self/modules/telos_sh_posix.telos`
- Modify: `self/telos.workspace.json` (register `telos_sh_posix` before `telos_sh_shim`)
- Modify: `self/modules/telos_sh_shim.telos` (switch all POSIX/argv/fs/stdio/proc functions from `ext:telos_sh_*` to `posix::fn:*`, leaving only Z3 and LLVM externs temporarily for C3C.2)

**Interfaces:**
- Consumes: Direct `libc` symbols (`syscall`, `read`, `write`, `close`, `lseek`, `fsync`, `unlink`, `rename`, `mkdir`, `access`, `fork`, `execv`, `execvp`, `waitpid`, `dup2`, `getpid`, `_exit`, `strlen`, `memcpy`, `malloc`, `__errno_location`).
- Produces:
  - Low-level pointer/C-string utilities for `telos_sh_z3_ffi` and `telos_sh_llvm_ffi`:
    - `u64_to_raw(addr: u64) -> (handle "RawBuf")`
    - `raw_to_u64(h: (handle "RawBuf")) -> u64`
    - `c_strlen(p: (handle "RawBuf")) -> i64`
    - `copy_cstr_u64_to_vec(addr: u64, max_bytes: i64, out: (mut_ref (vec u8))) -> i64`
    - `make_cstr_vec(s: (slice u8), reject_nul: bool, out: (mut_ref (vec u8))) -> i32`
    - `slice_ptr_u64(s: (slice u8)) -> u64`
  - All POSIX host functions backing `telos_sh_shim`:
    - `posix_set_argv`, `posix_argc`, `posix_argv_get_vec`
    - `posix_read_file_vec`, `posix_read_file_vec_capped`, `posix_write_file_slice`, `posix_append_file_slice`
    - `posix_stdout_slice`, `posix_stderr_slice`, `posix_read_stdin_vec`, `posix_read_line_stdin_vec`
    - `posix_unlink`, `posix_getpid`, `posix_mkdir_p`, `posix_rename`, `posix_file_exists`
    - `posix_link_archive`, `posix_link_exe`, `posix_run_exe`, `posix_run_exe_capture`

- [ ] **Step 1:** Implement `self/modules/telos_sh_posix.telos` (< 45 KB) with exact Linux x86-64 POSIX constants (`SYS_openat=257`, `AT_FDCWD=-100`, `O_RDONLY=0`, `O_WRONLY=1`, `O_CREAT=64`, `O_EXCL=128`, `O_TRUNC=512`, `O_APPEND=1024`, `O_DIRECTORY=65536`, `O_NOFOLLOW=131072`, `R_OK=4`, `EINTR=4`, `ENOENT=2`, `EINVAL=22`, `EROFS=30`), `EINTR`-retrying `read`/`write`/`dup2`/`waitpid`/`fsync`, NUL-byte rejection on all paths, `O_CREAT | O_EXCL | O_NOFOLLOW` (`0600`) for `posix_run_exe_capture`, `STDIN -> /dev/null` and `STDOUT -> STDERR` in `posix_run_exec`, `g_stdin_buf`/`g_stdin_pos`/`g_stdin_len` buffered stdin supporting both bulk reads and exact `1`/`0`/`-2`/`-1` line-reading semantics with `\r\n` stripping and >4 MiB oversize drain.
- [ ] **Step 2:** Register `telos_sh_posix` first in `self/telos.workspace.json` and update `self/modules/telos_sh_shim.telos` to delegate all 20 POSIX `sh_*` functions to `posix::fn:*` (removing the 19 POSIX `ext:telos_sh_*` declarations from `telos_sh_shim.telos`).
- [ ] **Step 3:** Verify Stage-0 `ws verify --dir self` (`0` diagnostics, `0` typestate violations), `wc -c self/modules/*.telos` (all `< 85,000` B), and run full `tests/test_telos_self_host.sh` (3-stage `--no-cache` fixed point + all C1/C2/C3A/C3B regressions including stdin/MCP/capture/fsync/mkdir_p).
- [ ] **Step 4:** Parallel Spec + Code Review (`PASS`), fix any findings, commit.

---

### Task C3C.2: Pure-Telos Z3 & LLVM 18 Direct FFI + Delete `telos_host_shim.c`

**Files:**
- Create: `self/modules/telos_sh_z3_ffi.telos`
- Create: `self/modules/telos_sh_llvm_ffi.telos`
- Modify: `self/telos.workspace.json` (register `telos_sh_z3_ffi` and `telos_sh_llvm_ffi` before `telos_sh_shim`)
- Modify: `self/modules/telos_sh_shim.telos` (delegate `sh_z3_check`, `sh_llvm_emit_obj`, `sh_llvm_emit_obj_ex` to `z3ffi::fn:*` and `llvmffi::fn:*`; zero `(extern ...)` remaining in `telos_sh_shim.telos`)
- Delete: `self/shim/telos_host_shim.c`
- Modify: `tests/test_telos_self_host.sh` (remove `cc -c telos_host_shim.c` step and all `--link-obj "$OUT_DIR/telos_host_shim.o"` flags; verify `0` `.c` files linked)
- Modify: `CMakeLists.txt` (if any reference to `telos_host_shim.c` exists — verify clean)

**Interfaces:**
- Consumes: `telos_sh_posix` (`u64_to_raw`, `raw_to_u64`, `c_strlen`, `copy_cstr_u64_to_vec`, `make_cstr_vec`), `libz3` C API, `libLLVM-18` C API.
- Produces:
  - `z3ffi::z3_check_smt2(smt: (slice u8), timeout_ms: i32, model_out: (mut_ref (vec u8))) -> i32`
  - `llvmffi::llvm_emit_obj_ex(ll: (slice u8), opt_level: i32, cpu: (slice u8), out_path: (slice u8), err_out: (mut_ref (vec u8))) -> i32`
  - `llvmffi::llvm_emit_obj(ll: (slice u8), opt_level: i32, out_path: (slice u8), err_out: (mut_ref (vec u8))) -> i32`

- [ ] **Step 1:** Implement `self/modules/telos_sh_z3_ffi.telos` (< 15 KB) binding `libz3` directly with exported `z3_noop_err` callback (`fn_addr`), positive `timeout_ms` decimal formatting, `Z3_get_error_code` checks, exact `0`/`1`/`2`/`-1`/`-2`/`-3` return codes, and up to 4096-byte model extraction into `model_out`.
- [ ] **Step 2:** Implement `self/modules/telos_sh_llvm_ffi.telos` (< 25 KB) binding `libLLVM-18` directly with atomic `g_telos_sh_llvm_init` one-time X86 target initialization, `LLVMParseIRInContext`, `LLVMVerifyModule`, target triple/CPU (`generic`/`native`/custom), `default<O0|O1|O2|O3>`, `LLVMRunPasses`, `LLVMTargetMachineEmitToFile` (PIC ELF object), deterministic disposal on all paths, and error message capture into `err_out`.
- [ ] **Step 3:** Update `self/telos.workspace.json`, `self/modules/telos_sh_shim.telos`, delete `self/shim/telos_host_shim.c` (and remove empty `self/shim/`), and update `tests/test_telos_self_host.sh` to drop `telos_host_shim.c`/`.o` completely (and assert `test ! -e "$SELF_DIR/shim/telos_host_shim.c"`!).
- [ ] **Step 4:** Run full Pre-Archive Gate:
  - `git diff --stat src/ include/` is EMPTY (zero C++20 edits).
  - `wc -c self/modules/*.telos` — every module `< 85,000` B.
  - `./build/telos ws verify --dir self` — `0` diagnostics, `0` typestate violations.
  - `ctest --test-dir build --output-on-failure` — **22/22 CTests PASS** (including full 3-stage `--no-cache` fixed point with ZERO `.c` files linked!).
- [ ] **Step 5:** Parallel Spec + Code Review (`PASS`), fix any findings, commit.

---

### Task C3C.3: Archive Branch `cpp` + Cold-Clone Bootstrap Seed + Pure-Telos `main` Cutover

**Files:**
- Git refs: Create branch `cpp` + annotated tag `v1.0.0-cpp-stage0` at C3C.2 HEAD
- Create: `bootstrap/telos_stage0.ll.xz` (compressed verified fixed-point `stage2.ll`)
- Create: `bootstrap/telos_stage0.ll.xz.sha256`
- Delete on `main`: `src/`, `include/`, `tests/*.cpp`, `tests/test_sh_wave1_shim.c`
- Modify: `CMakeLists.txt` (pure-Telos build system: seed -> Stage-0 -> Stage-1 -> `${CMAKE_BINARY_DIR}/telos` Stage-2; install rules; `TelosConfig.cmake`/`TelosMacros.cmake`; CTests `telos_self_host_fixed_point` and `telos_stdlib_verify`)
- Modify: `bootstrap.sh` (pure-Telos default build + `--from-cpp` diverse-double-compiling verification + `--update-seed` seed refresh)
- Modify: `tests/test_telos_self_host.sh` (ensure Stage-0 argument works cleanly whether Stage-0 is seed-built pure-Telos or legacy C++20, e.g. `LD_LIBRARY_PATH` / RPATH handling and differential test compatibility)
- Audit: `cmake/TelosMacros.cmake`, `cmake/TelosConfig.cmake`, `CMakePresets.json`

- [ ] **Step 1:** Create branch `cpp` and annotated tag `v1.0.0-cpp-stage0` at the verified C3C.2 commit. Verify `git log -1 cpp` and `git show --stat v1.0.0-cpp-stage0`.
- [ ] **Step 2:** Generate `bootstrap/telos_stage0.ll.xz` via `xz -9 -c build/self_host/stage2.ll > bootstrap/telos_stage0.ll.xz` and `sha256sum bootstrap/telos_stage0.ll.xz > bootstrap/telos_stage0.ll.xz.sha256`.
- [ ] **Step 3:** Remove legacy C++20 compiler sources from `main` (`git rm -r src include tests/*.cpp tests/test_sh_wave1_shim.c`). Confirm `find self bootstrap cmake stdlib tests -name '*.c' -o -name '*.cpp' -o -name '*.h' -o -name '*.hpp'` returns ZERO files!
- [ ] **Step 4:** Rewrite `CMakeLists.txt` and `bootstrap.sh` (default pure-Telos build, `--from-cpp`, `--update-seed`, `--test`, `--install`, `--prefix`, `--build-dir`), and verify `cmake/TelosMacros.cmake` & `cmake/TelosConfig.cmake` preserve full sibling-repo compatibility.
- [ ] **Step 5:** Clean-rebuild primary `/home/darkfell/dev/project_telos/build/telos` via pure-Telos CMake (`rm -rf build && cmake -S . -B build -G Ninja && cmake --build build && ctest --test-dir build --output-on-failure`), verifying Stage-0 (seed) -> Stage-1 -> Stage-2 -> Stage-3 bit-for-bit fixed point matches `bootstrap/telos_stage0.ll.xz`!
- [ ] **Step 6:** Run fresh cold-clone test in `/tmp/telos_cold_clone_test` (both `./bootstrap.sh --build-dir build --test` AND `./bootstrap.sh --from-cpp`), then remove `/tmp/telos_cold_clone_test`.
- [ ] **Step 7:** Parallel Spec + Code Review (`PASS`), fix any findings, commit.

---

### Task C3C.4: 6-Repo Ecosystem Verification, Live Prisma Cutover & Push

**Files:**
- Verify: `project_lithos`, `project_dendron`, `project_morphekvg`, `project_morphe`, `project_morphekv`, `libconveyor` (against pure-Telos `/home/darkfell/dev/project_telos/build/telos`)
- Restart & Verify: Prisma Studio Bridge daemon (`:4174`, `task-13066`) running on pure-Telos `/home/darkfell/dev/project_telos/build/telos`
- Update: `.superpowers/sdd/progress.md`, `telos_track_c_task.md`
- Push: `origin/cpp`, `origin/v1.0.0-cpp-stage0`, `origin/main`

- [ ] **Step 1:** Rebuild and run native `ws test` + CTests across all 6 sibling repos against pure-Telos `/home/darkfell/dev/project_telos/build/telos`, verifying 100% pass rate (`136/136` native `ws test` + `101/101` CTests + `libconveyor` `ws verify`).
- [ ] **Step 2:** Restart live Prisma Studio Bridge daemon (`:4174`) so it runs the new pure-Telos `/home/darkfell/dev/project_telos/build/telos`, and verify HTTP 200 + live payloads on `/api/studio/health`, `/api/workspace/open`, `/api/workspace/verify`, `/api/explain`, and `/api/format`.
- [ ] **Step 3:** Update `.superpowers/sdd/progress.md` and `telos_track_c_task.md`, push `origin/cpp`, `origin/v1.0.0-cpp-stage0`, and `origin/main`, and verify clean `git status` and zero leftover temp dirs.
