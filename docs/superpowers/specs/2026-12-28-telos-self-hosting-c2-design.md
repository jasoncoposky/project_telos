# Track C — Milestone C2 Design Spec: Self-Hosting Phase 2B (6/6 Ecosystem Native Compilation)

**Date:** 2026-12-28
**Status:** Approved & In Execution
**Goal:** Extend the pure Z3-verified self-hosted Telos compiler (`project_telos/self/`, `ir_version 10`, zero new C++20 compiler code) so `telos_stage2` natively verifies, compiles, generates C11/C++20 headers & SysV x86_64 C-ABI thunks, and passes 100% of CTests/GTests for the final 2 of 6 ecosystem repositories:
- **Tier 5:** `project_morphekv` (15 modules, 5,877 LOC, 24 `(test ...)` blocks, 116 `export_c` functions)
- **Tier 6:** `libconveyor` (9 modules, 5,057 LOC, 58 `export_c` functions, full multi-threaded lock/condvar/arc/pool/pipeline runtime)

Completing Milestone C2 brings pure-Telos `telos_stage2` to **6/6 ecosystem repositories** (75 modules, 24,125 LOC, 136 native `(test ...)` blocks), clearing the path for Milestone C3 (MorpheKVG persistent workspace/cache, MCP parity, and promoting pure-Telos to `main` while archiving C++20 on branch `cpp`).

---

## 1. Ground-Truth Feature Audit (Zero Speculation)

Audited every S-expression form, type, effect, and Stage-0 C header (`morphekv_telos.h`, `conveyor_telos.h`) across `project_morphekv` and `libconveyor` against `self/modules/`:

| Category | Exact Features Required | Used By |
|---|---|---|
| **FFI / Globals / Layout** | `(extern "ext:..." (c_name "...") (params ...) (ret ...) (effects ...))`, `(global "g:..." "c_name" (atomic <T>) (<init>))`, struct & field `(align N)` (`TELOS_ALIGNAS(N)`), effects `lock`, `thread`, `ffi`, `io`, `pure` | Both |
| **Handles & Function Pointers** | `(handle "Name")`, `(linear_handle "Name")`, `(struct "..." (linear true))`, `handle_null`, `handle_is_null`, `bitcast` handle<->u64, `(fn_ptr (params ...) (ret ...) (effects ...))`, `fn_ptr_null`, `fn_ptr_is_null`, `fn_addr`, `call_indirect`, `telos_fn_FP<N>_...` C typedefs | Both |
| **Collections / Slices / Raw Ptrs / Arena** | `vec_pop`, `vec_clear`, `vec_reserve`, `vec_extend_slice`, `vec_remove`, `vec_borrow_mut`, `slice_eq`, `slice_cmp`, `slice_as_raw_ptr`, `raw_ptr_as_slice`, `raw_ptr_as_mut_slice`, `(arena)` (`telos_arena`), `(arena_alloc a T count (align N))` | Both |
| **Atomics, Mutex & Arc** | `(atomic <int>)`, `atomic_new`, `atomic_load`, `atomic_store`, `atomic_fetch_add`, `atomic_fetch_sub`, `atomic_cas`, `atomic_swap` (`relaxed`, `acquire`, `release`, `acq_rel`, `seq_cst`); `(mutex T)`, `mutex_new`, `(with_lock mtx guard body...)`; `(arc T)`, `arc_new`, `arc_new_with_drop`, `arc_clone`, `arc_deref`, `arc_into_raw`, `arc_from_raw`, `arc_borrow_raw`, `arc_clone_raw` | Both (unlocks `project_morphekv`!) |
| **Condvar, Threads & OS Intrinsics** | `(condvar)` (`telos_condvar { uint64_t _opaque[6]; }`), `condvar_new`, `condvar_wait`, `condvar_wait_timeout`, `condvar_notify_one`, `condvar_notify_all`; `(thread_handle T)`, `spawn`, `join`; `aligned_alloc_bytes`, `aligned_free_bytes`, `clock_monotonic_ns`, `cpu_count`, `os_errno_get`, `os_errno_set`, `thread_yield` | `libconveyor` (unlocks 6/6!) |

All runtime primitives lower directly to standard libc / libpthread symbols (`posix_memalign`, `free`, `pthread_mutex_*`, `pthread_cond_*`, `pthread_create`, `pthread_join`, `clock_gettime`, `sched_yield`, `sysconf`, `__errno_location`) — **zero new C++20 compiler code and zero new external runtime libraries**.

---

## 2. Modular Pure-Telos Architecture (Staying Safely Under 88 KB / Module)

`telos_sh_vc.telos` (86.9 KB) and `telos_sh_codegen_expr.telos` (86.5 KB) sit near the 88 KB hygiene cap (Stage-0 Lite3 wire safety margin). Task C2.1 proactively splits before adding C2 features:
- Split expression VC helpers out of `telos_sh_vc.telos` into `telos_sh_vc_expr.telos`.
- Add `telos_sh_codegen_conc.telos` for concurrency (`atomic_*`, `mutex_*`, `with_lock`, `arc_*`, `condvar_*`, `spawn`/`join`), `arena_alloc`, `call_indirect`, and OS intrinsics.
- If `telos_sh_borrow.telos` (83.9 KB) approaches 86 KB during C2.2–C2.4, extract concurrency/linear-handle borrow helpers cleanly into `telos_sh_borrow_conc.telos`.

---

## 3. Staged Task Breakdown & Exit Gates

| Task | Scope | Hard Exit Gate |
|---|---|---|
| **C2.1** | Proactive splits (`telos_sh_vc_expr`, `telos_sh_codegen_conc`), `extern`, `global`, `(align N)`, `handle`/`linear_handle`/`(linear true)`, `fn_ptr`/`fn_addr`/`call_indirect`, effects (`lock`/`thread`/`ffi`/`io`/`pure`), `telos_fn_FP*` header | Stage-0 `ws verify` (0 diags), 3-stage bit-for-bit fixed point, targeted positive + negative tests |
| **C2.2** | `vec_pop`/`clear`/`reserve`/`extend_slice`/`remove`/`borrow_mut`, `slice_eq`/`slice_cmp`/`slice_as_raw_ptr`, `raw_ptr_as_[mut_]slice`, `(arena)` + `arena_alloc` | Stage-0 `ws verify` (0 diags), 3-stage bit-for-bit fixed point, targeted positive + negative tests |
| **C2.3** | `atomic_*`, `mutex` + `with_lock`, `arc_*` (including `arc_new_with_drop`) — **Tier 5 Unlock** | Stage-0 `ws verify`, 3-stage fixed point, **`project_morphekv` 24/24 `ws test` PASS** + **100% `project_morphekv` CTests PASS** in `/tmp/build_morphekv_stage2`, Tier 1–4 regression |
| **C2.4** | `condvar_*`, `spawn`/`join`/`thread_handle`, `aligned_alloc/free_bytes`, `clock_monotonic_ns`, `cpu_count`, `os_errno_get/set`, `thread_yield` — **Tier 6 Unlock** | Stage-0 `ws verify`, 3-stage fixed point, **100% `libconveyor` CTests PASS** in `/tmp/build_conveyor_stage2`, `conveyor_telos.h` parity, Tier 1–5 regression |
| **C2.5** | Expand `tests/test_telos_self_host.sh` with C2 negative + `-O0`/`-O2` differential concurrency tests, full **22/22 `project_telos` CTests**, 6/6 ecosystem confirmation & push | 22/22 `project_telos` CTests PASS, 136/136 native `ws test` across 5 repos + 6/6 CTests, clean `git push origin main` |

---

## 4. Non-Negotiable Constraints
1. **Zero new C++20 compiler code**: `src/` remains strictly read-only reference.
2. **Exact C11/C++20 ABI & Header Parity**: `morphekv_telos.h` and `conveyor_telos.h` generated by `telos_stage2` must compile cleanly against every existing C++20 caller and pass 100% of CTests/GTests without modifying downstream repos.
3. **Fail-closed safety**: Linear handles/structs must be consumed once on every path; `with_lock` must unlock on every exit path (`ret`/`break`/`continue`/fallthrough) and require `lock` effect; `spawn`/`join` require `thread` effect; `extern`/raw-ptr ops require `ffi` effect; `vec_remove`/`slice_cmp`/`arena_alloc` enforce Z3 bounds & alignment VCs.
4. **Two-stage review on every task**: Spec Compliance + Code Quality & Soundness review before advancing.
