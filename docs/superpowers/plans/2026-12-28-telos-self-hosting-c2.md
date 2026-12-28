# Track C — Milestone C2 Implementation Plan: Self-Hosting Phase 2B (`project_morphekv` + `libconveyor`)

**Spec:** `docs/superpowers/specs/2026-12-28-telos-self-hosting-c2-design.md`
**Constraint:** Pure Z3-verified `ir_version 10` Telos in `self/modules/` (zero edits to `src/`). Every module stays safely below 88 KB.

---

## Task C2.1: Proactive Module Splits + `extern`, `global`, `(align N)`, `handle`/`linear`, `fn_ptr`/`call_indirect`
- **Module splits:**
  - Extract expression VC helpers from `self/modules/telos_sh_vc.telos` into `self/modules/telos_sh_vc_expr.telos`.
  - Add `self/modules/telos_sh_codegen_conc.telos` (registered in `self/telos.workspace.json`).
- **IR / Parser / Typecheck / Borrow / CT / VC / ABI / Header / Codegen:**
  - Effects bitmask: add `eff_lock`, `eff_thread`, `eff_ffi`, `eff_io` (and accept `pure` = `0`).
  - Top-level `(extern "ext:..." (c_name "...") (params ...) (ret ...) (effects ...))` — register in symbol table, emit LLVM `declare` with exact C-ABI types (including `mut_ref` -> `ptr`), enforce declared effects at callsites.
  - Top-level `(global "g:..." "c_name" (atomic <T>) (<init>))` — emit LLVM global `@c_name = internal global <T> <init>, align <al>` (or external linkage matching Stage-0), resolve `(var g:...)` / `(global_ref ...)` / bare identifier as atomic address.
  - Struct & field `(align N)`: store `align` on `IrStruct` and `IrField`; honor `max(natural_align, explicit_align)` in `telos_sh_abi.telos`, `telos_sh_codegen_ty.telos` (emitting explicit `[pad x i8]` or padded LLVM struct layout matching C11 `TELOS_ALIGNAS(N)` exact byte offsets!), and `telos_sh_header.telos` (`TELOS_ALIGNAS(N)`).
  - `(handle "Name")` & `(linear_handle "Name")` & `(struct "..." (linear true))`: opaque `ptr` (`void*` in C header `typedef void* Name;`), `handle_null`, `handle_is_null`, `bitcast` between `handle`/`u64`, and affine/linear must-consume tracking in `telos_sh_borrow.telos` (reject dropping an unconsumed linear value!).
  - `(fn_ptr (params ...) (ret ...) (effects ...))`: `fn_ptr_null`, `fn_ptr_is_null`, `fn_addr "fn:..."` (taking C-ABI wrapper thunk or internal fn pointer matching Stage-0!), `call_indirect`, and exact `telos_fn_FP<N>_...` C typedef mangling in `telos_sh_header.telos` (verify against `morphekv_telos.h` & `conveyor_telos.h`!).
- **Exit gates:** Stage-0 `ws verify --dir self` (0 diags), 3-stage bit-for-bit fixed point (`test_telos_self_host.sh`), positive + negative tests (unconsumed linear handle rejected, `call_indirect` arg/effect mismatch rejected, `align 64` `offsetof` C11 parity verified).

## Task C2.2: Vec/Slice/Raw-Ptr Extensions & `(arena)` / `arena_alloc`
- **Vec operations:** `vec_pop`, `vec_clear`, `vec_reserve`, `vec_extend_slice`, `vec_remove`, `vec_borrow_mut` across IR, parser, typecheck, borrow (mutable borrow + `alloc` effect where required + element `needs_drop` cleanup in `vec_clear` / `vec_pop` / `vec_remove`!), CT, VC (exact `0 <= idx < vec_len` for `vec_remove`/`vec_borrow_mut`, length transitions for `vec_clear`/`vec_pop`/`vec_extend_slice`/`vec_remove`), and LLVM 18 codegen (`memmove` shift in `vec_remove`, `realloc`/grow in `vec_reserve`/`vec_extend_slice`).
- **Slice & raw pointer operations:**
  - `slice_eq` (bool), `slice_cmp` (i32 lexicographic `<0 / 0 / >0`, matching Stage-0), `slice_as_raw_ptr` (`(handle "RawBuf")`), `raw_ptr_as_slice` (`(slice u8)`), `raw_ptr_as_mut_slice` (`(mut_slice u8)` — requires `ffi` effect and Z3 `len >= 0`).
- **Arena:**
  - `(arena)` type (`typedef struct telos_arena { uint8_t* base; int64_t cap; int64_t offset; } telos_arena;` in header/ABI/codegen) + `(arena_alloc a T count (align N))` returning `(result (mut_slice T) i32)` (aligned bump allocation with overflow/capacity check returning `Err` on OOM).
- **Exit gates:** Stage-0 `ws verify --dir self`, 3-stage bit-for-bit fixed point, positive + negative tests (`vec_remove` OOB rejected by Z3, `raw_ptr_as_mut_slice` without `ffi` rejected, `arena_alloc` alignment & OOM tested).

## Task C2.3: Atomics, `Mutex<T>` + `with_lock`, & `Arc<T>` — Unlocks `project_morphekv` (5/6 Repos!)
- **Atomics:** `(atomic <int>)` (`u32`/`i32`/`u64`/`i64`/`bool`/`u8`), `atomic_new`, `atomic_load`, `atomic_store`, `atomic_fetch_add`, `atomic_fetch_sub`, `atomic_cas` (returns `bool`), `atomic_swap` with memory orderings `relaxed`/`acquire`/`release`/`acq_rel`/`seq_cst` -> LLVM 18 `load atomic` / `store atomic` / `atomicrmw add|sub|xchg` / `cmpxchg`. (In C header, `(atomic T)` lowers to underlying scalar `T` with `TELOS_ALIGNAS` if specified — verify exact parity with `MorphekvHlcState`, `MorphekvCdcCounters`, `SegmentLayout`, `ConveyorState`!)
- **Mutex & `with_lock`:** `(mutex T)` (heap-allocated `{ pthread_mutex_t, T }` or matching Stage-0 layout — check `src/codegen/llvm_lower.cpp` and `conveyor_telos.h` where mutex fields appear as `void*`!), `mutex_new` (alloc + `pthread_mutex_init`), `pthread_mutex_destroy` + `free` on drop, `(with_lock <mtx> <guard> <body...>)` (`pthread_mutex_lock`, bind `guard: (mut_ref T)`, unlock on ALL exit paths including `ret`/`break`/`continue` BEFORE outer drops!), require `lock` effect.
- **Arc:** `(arc T)` (heap-allocated control block `{ atomic_u64 refcount, drop_fn_ptr, T payload }` matching Stage-0!), `arc_new`, `arc_new_with_drop`, `arc_clone`, `arc_deref` (`(ref T)`), `arc_into_raw`, `arc_from_raw`, `arc_borrow_raw` (`(ref T)` without refcount bump), `arc_clone_raw`, atomic `sub 1 acq_rel` + `acquire` fence + drop payload (or custom drop fn) + `free` on last drop.
- **Exit gates:**
  1. Stage-0 `ws verify --dir self` (0 diags) + 3-stage bit-for-bit fixed point.
  2. **`project_morphekv` native `ws test` with `telos_stage2`: 24/24 PASS!**
  3. Clean `/tmp/build_morphekv_stage2` CMake build with `telos_stage2` -> **100% `project_morphekv` CTests PASS** (verify `morphekv_telos.h` parity, remove `/tmp/build_morphekv_stage2`).
  4. Re-verify Tiers 1–4 (`project_lithos` 11/11, `project_dendron` 36/36, `project_morphekvg` 32/32, `project_morphe` 33/33).

## Task C2.4: `Condvar`, `spawn`/`join`/`thread_handle`, & OS/Memory Intrinsics — Unlocks `libconveyor` (6/6 Repos!)
- **Condvar:** `(condvar)` (`[6 x i64]` = 48B `pthread_cond_t`, `struct telos_condvar { uint64_t _opaque[6]; }` in C header), `condvar_new` (`pthread_cond_init`), `pthread_cond_destroy` on drop, `condvar_wait(cv, mtx_guard)` (`pthread_cond_wait`), `condvar_wait_timeout(cv, mtx_guard, timeout_ns)` (`clock_gettime` + `pthread_cond_timedwait` matching Stage-0 exact clock & return value!), `condvar_notify_one` (`pthread_cond_signal`), `condvar_notify_all` (`pthread_cond_broadcast`).
- **Threads:** `(thread_handle T)` (linear/owned `i64`/`pthread_t` handle), `(spawn "fn:..." args...)` (heap packet + private `@__telos_spawn_trampoline_<N>` + `pthread_create`, requires `thread` effect), `(join th)` (`pthread_join` + extract return value + free packet, consumes `th`).
- **OS & Aligned Memory Intrinsics:** `aligned_alloc_bytes` (`posix_memalign`), `aligned_free_bytes` (`free`), `clock_monotonic_ns` (`clock_gettime(CLOCK_MONOTONIC)`), `cpu_count` (`sysconf(_SC_NPROCESSORS_ONLN)`), `os_errno_get` / `os_errno_set` (`__errno_location`), `thread_yield` (`sched_yield`).
- **Exit gates:**
  1. Stage-0 `ws verify --dir self` (0 diags) + 3-stage bit-for-bit fixed point.
  2. Clean `/tmp/build_conveyor_stage2` CMake build with `telos_stage2` -> **100% `libconveyor` CTests PASS** (verify `conveyor_telos.h` exact parity with Stage-0, remove `/tmp/build_conveyor_stage2`).
  3. Re-verify `project_morphekv` 24/24 `ws test` + Tiers 1–4.

## Task C2.5: Full 6/6 Ecosystem Regression Suite, 22/22 `project_telos` CTests & Push
- Expand `tests/test_telos_self_host.sh` with C2 negative tests (linear handle leak, missing `lock`/`thread`/`ffi` effect, `vec_remove` OOB, `call_indirect` mismatch) + C2 runtime/concurrency `ws test` & `-O0`/`-O2` differential tests (`atomic_cas`, `with_lock`, `arc_new_with_drop`, `condvar`, `spawn`/`join`, `arena_alloc`, `align 64`).
- Run full `ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure` -> **22/22 PASS (100%)** with bit-for-bit `stage2.ll == stage3.ll` and `stage2.o == stage3.o`.
- Confirm **136/136 native `ws test`** across `project_lithos`/`project_dendron`/`project_morphekvg`/`project_morphe`/`project_morphekv` + **6/6 ecosystem repos** cleanly compiled and passing with `telos_stage2`.
- Spec + Code review clean, clean git status, push `project_telos` `main` to `origin/main`!
