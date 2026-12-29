# Milestone D1 Implementation Plan: P0 Soundness, Drop-Leak & `libconveyor` Fixes

**Spec:** [2026-12-29-telos-d1-soundness-design.md](file:///home/darkfell/dev/project_telos/docs/superpowers/specs/2026-12-29-telos-d1-soundness-design.md)  
**Order:** D1.1 → D1.2 → D1.3 → D1.4 (each task passes Spec + Code Review before commit).

---

## Task D1.1: Z3 VC Prover & LLVM Lowering Soundness (`project_telos`)
**Files:**
- `self/modules/telos_sh_vc_smt.telos`
- `self/modules/telos_sh_vc_expr.telos`
- `self/modules/telos_sh_vc.telos`
- `self/modules/telos_sh_codegen_expr.telos`
- `self/modules/telos_sh_codegen_ty.telos`

**Steps:**
1. Remove `check_fn_overflow != 0` gate in `check_div` (`telos_sh_vc_smt.telos:797`).
2. Add `check_shift` (`0 <= b < width`) in `telos_sh_vc_smt.telos` and invoke it in `eval_binop` for `op_shl` / `op_shr` when `chk != 0`.
3. Add `alias_slot` and `res_ok_ver` to `SsaVar` / `ExprRes` in `telos_sh_vc_smt.telos`; wire `mut_ref` alias mirroring in `telos_sh_vc.telos` (`st_let`, `st_deref_set`, `st_field_set`, `st_vec_clear`, `st_vec_truncate`) & `telos_sh_vc_expr.telos` (`ex_call` havoc); wire `ex_ok` / `ex_err` / `ex_is_ok` / `ex_unwrap_ok` / `ex_unwrap_err` tag VCs.
4. Reject `ex_fn_addr` on functions with `req_len > 0` (`telos_sh_vc_expr.telos`).
5. Add call-graph SCC recursion detection in `telos_sh_vc.telos` (require `(decreases ...)` on all cycle members; check `0 <= callee_dec < caller_dec` across all SCC-internal call edges in `telos_sh_vc_expr.telos`).
6. Add `requires` satisfiability (vacuity) check and reject literal `(ensures (bool true))` in `telos_sh_vc.telos`.
7. Lower float-to-int casts to `@llvm.fptosi.sat.*` / `@llvm.fptoui.sat.*` in `telos_sh_codegen_expr.telos` + declare intrinsics in `telos_sh_codegen_ty.telos`.
8. Check `< 85,000 B` on all modules, compile Stage-1 with current `build/telos`, verify `self/` + all 6 sibling repos pass `ws verify` (fixing any real missing shift bounds/contracts uncovered!), run adversarial VC probes `P1`–`P8`, pass Spec + Code Review, and commit.

---

## Task D1.2: Borrow Checker, Drop-Leak & Constant-Time Hardening (`project_telos`)
**Files:**
- `self/modules/telos_sh_borrow_conc.telos`
- `self/modules/telos_sh_borrow.telos`
- `self/modules/telos_sh_codegen_conc.telos`
- `self/modules/telos_sh_codegen.telos`
- `self/modules/telos_sh_ct.telos`
- `tests/test_telos_self_host.sh`

**Steps:**
1. Fix `st_set` borrow/lifetime tracking (`telos_sh_borrow.telos:343-366`): release old borrow, run `detect_let_borrow`, enforce `target.scope_depth <= lhs.scope_depth`, update `borrow_target` / `borrow_is_mut`.
2. Fix `merge_moved_or` (`telos_sh_borrow_conc.telos:455-479`, `telos_sh_borrow.telos:586,654`): emit `on_ret=5` (then/Ok) and `on_ret=6` (else/Err) compensation drops for outer owned vars moved in only one arm; handle `on_ret=5/6` (including `else_len == 0` synthetic `bb_el`) in `telos_sh_codegen.telos`.
3. Move `st_vec_truncate` codegen into `cgconc::fn:emit_vec_truncate_ir` (`telos_sh_codegen_conc.telos`), adding element drop loop for `[new_len..old_len)` when element type needs drop (keeping `telos_sh_codegen.telos` well under `85,000 B`).
4. Close struct-borrow / `ex_var_addr_mut` / global & `Arc` `with_lock` re-entrancy gaps in `telos_sh_borrow.telos` & `telos_sh_borrow_conc.telos`.
5. Harden `telos_sh_ct.telos`: reject secret `len` in `raw_ptr_as_slice`/`raw_ptr_as_mut_slice`/`st_vec_truncate`, enforce CT on all functions with `(secret true)` params, track `mut_ref` target taint, and fail closed on fixed-point non-convergence.
6. Add permanent red-team regression probes (`P1`–`P12` + `st_set` UAF/alias + `merge_moved_or` drop + CT laundering) to `tests/test_telos_self_host.sh`.
7. Check `< 85,000 B`, build Stage-1 & Stage-2, verify all probes fail/pass as expected, run Spec + Code Review, and commit.

---

## Task D1.3: `libconveyor` Concurrency, UAF & RSS Fixes (`/home/darkfell/dev/libconveyor`)
**Files:**
- `telos/modules/conveyor_pipeline.telos`
- `telos/modules/conveyor_pool.telos`
- `telos/modules/conveyor_threadpool.telos`
- `telos/modules/conveyor_api.telos`
- `test/conveyor_multi_thread_test.cpp`

**Steps:**
1. Fix `fast_active_seg` UAF race in `wp_worker_entry` (`conveyor_pipeline.telos:719-755`) by inspecting `active_seg` safely under `wp_rot_mtx` (or an owned `Arc<WriteSegment>` clone).
2. Remove `tp_parallel_for` call inside `prefault_slab` (`conveyor_pool.telos:159-171`) so `pool_acquire` under `rp_mtx` can NEVER self-deadlock the shared ThreadPool; add `rp_active_tasks` cap across `rp_invalidate_locked` in `conveyor_pipeline.telos`.
3. Compact `TpQueue::items` in `tp_worker_entry` (`conveyor_threadpool.telos:78-94`) when `head >= 256 && head * 2 >= len`.
4. Eliminate tight spin loops (`wp_worker_entry`, `wp_seal_active_locked`, `conveyor_read_impl`) and validate multi-reader wakeup offset/generation in `conveyor_api.telos:616-678`.
5. Fix `conveyor_multi_thread_test.cpp:132-180` to bound random `read_pos` to actual max file extent instead of unadjusted cumulative `total_bytes_written`.
6. Rebuild `libconveyor` using the hardened Stage-2 compiler, confirm `ws verify` (`0` diags), confirm via `objdump -d` that `Arc<WriteSegment>` drops are emitted in `conveyor_write_impl`, pass **11/11 CTests**, and pass a **50× consecutive soak of `conveyor_multi_thread_test`** with bounded RSS (`< 200 MB`) and `0` hangs. Pass Spec + Code Review and commit.

---

## Task D1.4: Seed Refresh, 3-Stage Fixed Point, 6-Repo Re-Verification & Push
1. Run `./bootstrap.sh --update-seed` in `/home/darkfell/dev/project_telos` (atomic 3-stage `--no-cache` fixed point + refreshed `bootstrap/telos_stage0.ll.xz` & `.sha256`).
2. Rebuild primary `build/telos`, pass `ctest --test-dir build` (including all new red-team regression probes!).
3. Install `~/.local/bin/telos`, rebuild & re-verify ALL 6 sibling repos (`project_morphe`, `project_morphekv`, `project_morphekvg`, `project_dendron`, `project_lithos`, `libconveyor`: `136/136 ws test` + `101/101 CTests`).
4. Update `.superpowers/sdd/progress.md` and push `project_telos` & `libconveyor`.
