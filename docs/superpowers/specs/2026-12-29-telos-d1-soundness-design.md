# Milestone D1 Design Spec: P0 Compiler Soundness, Memory Safety & `libconveyor` Concurrency Fixes

**Date:** 2026-12-29  
**Track:** Track D — Adversarial Gap Closure (Milestone D1 of D1 → D2 → D3)  
**Scope:** `/home/darkfell/dev/project_telos` (pure-Telos self-hosted compiler) and `/home/darkfell/dev/libconveyor`  
**Hard Constraints:**
- Every `self/modules/*.telos` strictly `< 85,000` bytes.
- Every task passes parallel Spec Compliance Review + Code Quality Review before commit.
- Verified 3-stage `--no-cache` fixed point + refreshed `bootstrap/telos_stage0.ll.xz` + all 6 sibling repos re-verified (`136/136 ws test`, `101/101 CTests`, plus `50×` `conveyor_multi_thread_test` soak).

---

## 1. Problem Statement

Our adversarial red-team audit (`telos_e2e_gap_efficacy_report.md`) demonstrated 9/12 soundness/memory-safety/CT bypass probes passing the pure-Telos compiler without diagnostics, an active `Arc<WriteSegment>` refcount leak in compiled `libconveyor` machine code caused by `merge_moved_or`, and 5 real concurrency/UAF/RSS defects in `libconveyor` (`conveyor_multi_thread_test` intermittent deadlock & 1.27 GB RSS blowup).

Milestone D1 closes every P0 soundness hole in the pure-Telos compiler and fixes every concurrency, UAF, and memory-growth defect in `libconveyor` before we move on to DX/Studio integration (D2) and compiler performance/static gates (D3).

---

## 2. Architecture & Design Decisions

### 2.1 Task D1.1 — Z3 VC Prover & LLVM Lowering Soundness

1. **Unconditional `INT_MIN / -1` and `INT_MIN % -1` Guard (`telos_sh_vc_smt.telos:797`):**
   - Remove the `check_fn_overflow != 0` gate inside `check_div` so signed division and remainder ALWAYS verify `!(a == INT_MIN && b == -1)` regardless of whether `strict_overflow` is enabled (matching raw LLVM `sdiv`/`srem` UB semantics).
2. **Mandatory Shift-Count Bounds Check (`telos_sh_vc_smt.telos:965-967`):**
   - Add `check_shift` called from `eval_binop` for `op_shl` and `op_shr` when `chk != 0`: verify `0 <= b < width` (`bvult b width` for unsigned, `bvsge b 0 && bvslt b width` for signed, with fast-path constant folding when `rr.is_const != 0`).
   - Prevents LLVM `poison` UB and eliminates the SMT `bvshl(..., 64) == 0` vs x86 masked-shift semantic mismatch.
3. **Safe Saturating Float-to-Int Lowering (`telos_sh_codegen_expr.telos:276-279`, `telos_sh_codegen_ty.telos`):**
   - Replace raw LLVM `fptosi`/`fptoui` (which returns `poison` UB on NaN, Inf, or out-of-range floats) with LLVM's defined saturating conversion intrinsics `@llvm.fptosi.sat.<dst>.<src>` and `@llvm.fptoui.sat.<dst>.<src>` (LLVM 18 guarantees defined saturation with `0` on NaN and `MIN`/`MAX` on overflow — zero UB on every possible bit pattern).
   - Declare only the needed `@llvm.fptosi.sat.*` / `@llvm.fptoui.sat.*` intrinsics cleanly in `telos_sh_codegen_ty.telos` / `telos_sh_codegen_expr.telos`.
4. **Call-Graph SCC Recursion Termination & Sound `willreturn` (`telos_sh_vc.telos`, `telos_sh_vc_expr.telos`, `telos_sh_codegen_ty.telos`):**
   - Build a workspace function call-graph reachability / cycle detector in `telos_sh_vc.telos` before per-function VC verification.
   - Any function participating in a direct OR mutual recursive cycle (length `>= 1` path back to itself via direct `ex_call`/`ex_spawn` edges) MUST declare `(decreases ...)`. Missing `(decreases ...)` on any cycle member emits `diag_loop_term` (rejecting `ex falso` proofs).
   - For every SCC-internal recursive call edge `caller -> callee` (including direct self-calls and mutual calls within the same SCC), `telos_sh_vc_expr.telos` verifies `0 <= callee.decreases(args) < caller.decreases(params)`!
   - Record per-function termination status in `IrFn` / `CgState` (or reject any non-terminating cycle before codegen — since all loops already require `(decreases ...)` and now all direct/mutual recursive cycles require proved `(decreases ...)`, every verified pure function with `effects == 0` is genuinely proved terminating!).
5. **Prevent `fn_addr` / `call_indirect` Precondition Bypass (`telos_sh_vc_expr.telos`):**
   - When evaluating `ex_fn_addr` with `chk != 0`, look up the target `IrFn`: if `cf.req_len > 0`, emit `diag_contract` ("cannot take fn_addr of function with requires contract"). All existing callbacks across the 7 repos (`z3_noop_err`, `tp_worker_entry`, `tp_drop_obj`, `wp_worker_entry`, `rp_worker_entry`, `write_seg_drop`, `read_seg_drop`, `prefault_worker`, `tp_parallel_chunk_tramp`) have zero `requires`, so zero ecosystem breakage.
6. **`mut_ref` Alias Tracking in VC (`telos_sh_vc_smt.telos`, `telos_sh_vc.telos`):**
   - Add `alias_slot i32` (default `-1`) to `SsaVar`.
   - When `st_let` binds a `mut_ref` variable from `ex_mut_ref` / `ex_var_addr_mut` (or another `mut_ref`), record `alias_slot` pointing to the underlying root slot (`resolve_slot(..., 1)`).
   - On `st_deref_set`, `st_field_set`, `st_vec_clear`, `st_vec_truncate`, and `ex_call` `mut_ref` havoc, also update/havoc the `alias_slot` (and its `fsyms`/`len_ver`) so `x` cannot retain stale pre-mutation values after mutation through `r`.
7. **`unwrap_ok` / `unwrap_err` Tag VC (`telos_sh_vc_smt.telos`, `telos_sh_vc_expr.telos`):**
   - Add `res_ok_ver i32` (default `-1`, bool symbol tracking `is_ok(v)`) to `SsaVar` and `ExprRes` (populated on `ex_ok` -> `true`, `ex_err` -> `false`, `ex_is_ok` -> `sym_sp(res_ok_ver)`).
   - On `ex_unwrap_ok` (`chk != 0`), verify VC `res_ok == true`; on `ex_unwrap_err` (`chk != 0`), verify VC `res_ok == false` (emitting `diag_contract`).
8. **Contract Vacuity & Literal Tautology Checks (`telos_sh_vc.telos`):**
   - After asserting a function's `(requires ...)` clauses (when `f.req_len > 0`), run a quick Z3 satisfiability check (`(check-sat)` without negating a goal): if `UNSAT`, emit `diag_contract` ("vacuous/unsatisfiable requires clause") so contradictory preconditions can never silently prove `(ensures false)`.
   - Reject literal `(ensures (bool true))` (AST expression `ex_bool` with `int_val != 0` directly as a top-level ensures clause) with `diag_contract` ("tautological ensures (bool true)"). Audited 0 occurrences across all 7 repos.

### 2.2 Task D1.2 — Borrow Checker, Drop-Leak & Constant-Time Hardening

1. **Close `st_set` Borrow & Lifetime Bypass (`telos_sh_borrow.telos:343-366`, `telos_sh_borrow_conc.telos`):**
   - When `st_set` assigns to a variable `lhs` (especially `ref`/`mut_ref`/`slice`/`mut_slice`), release `lhs`'s old `borrow_target` count (`var_adj_borrow(..., -1)`), run `detect_let_borrow` on the RHS `s.a`, verify `target.scope_depth <= lhs.scope_depth` (rejecting escaping stack references with `diag_borrow_conflict`), check borrow exclusivity against `target`, and update `lhs`'s `borrow_target` & `borrow_is_mut`!
2. **Fix `merge_moved_or` Active `Arc`/Owned Drop Leak (`telos_sh_borrow.telos`, `telos_sh_borrow_conc.telos`, `telos_sh_codegen.telos`):**
   - Extend `merge_moved_or` to accept `if_sid i32`, `emit_comp i32` (1 for `st_if` / `st_match_result`, 0 for `st_while` where moving an outer var in a loop is already handled/rejected), and iterate `i` in LIFO order (`lim - 1` down to `0`).
   - Whenever `m1 != m2` and `(vnd & 1) != 0` (needs drop, non-linear):
     - If `m1 == 0 && m2 != 0` (moved in else/Err, still live in then/Ok): emit `add_drop(ws, if_sid, v.name, v.tid, 5)` (then/Ok compensation drop).
     - If `m1 != 0 && m2 == 0` (moved in then/Ok, still live in else/Err): emit `add_drop(ws, if_sid, v.name, v.tid, 6)` (else/Err compensation drop).
   - In `telos_sh_codegen.telos`:
     - In `st_if` and `st_match_result`, at the end of `then`/`Ok` (when `!t_term`), call `emit_drops_for_site(ws, st, sid, 5, 0)` after branch-local drops and before `br bb_mg`.
     - At the end of `else`/`Err` (when `!e_term`), call `emit_drops_for_site(ws, st, sid, 6, 0)` after branch-local drops and before `br bb_mg`.
     - For `st_if` with `else_len == 0`, check `has_site_drops(ws, st, sid, 6)`: if true, allocate `bb_el`, emit `emit_drops_for_site(ws, st, sid, 6, 0)` + `br bb_mg`, and branch `cv ? bb_th : bb_el`!
3. **Drop Truncated Elements in `st_vec_truncate` (`telos_sh_codegen_conc.telos`, `telos_sh_codegen.telos`):**
   - Extract `st_vec_truncate` codegen into `cgconc::fn:emit_vec_truncate_ir` in `telos_sh_codegen_conc.telos` (also freeing ~2.2 KB in `telos_sh_codegen.telos`, keeping it well below 85 KB!).
   - When `cgty::fn:type_needs_drop(ws, el_t, 32)` is true and `0 <= new_len < old_len`, emit a drop loop calling `cgsync::fn:emit_drop_ptr` for each element `i` from `new_len` to `old_len - 1` before storing `new_len`.
4. **Borrow Tracking for Structs, Raw Pointer Slices & Global/`Arc` Locks (`telos_sh_borrow.telos`, `telos_sh_borrow_conc.telos`):**
   - Reject storing borrowed references (`ref`/`mut_ref`/`slice`/`mut_slice` derived from locals) into struct fields when the target borrow isn't tracked (or track/forbid escaping borrows in `ex_struct_init` if `has_borrow_type` — verify zero false positives across all 7 repos!).
   - Treat `ex_var_addr_mut` identically to `ex_mut_ref` for borrow exclusivity & `detect_let_borrow`.
   - In `st_with_lock`, detect global mutex re-entrancy (`ex_var` referencing a global mutex tracked by `name` span in `BorrowCtx.active_global_locks`) AND track `arc_clone` origin alias in `BorrowVar.borrow_target` so `canonical_lock_slot` catches re-locking an `Arc<Mutex<T>>` clone!
5. **Constant-Time Secret Laundering & Propagation Fixes (`telos_sh_ct.telos`):**
   - In `ex_raw_ptr_as_slice` / `ex_raw_ptr_as_mut_slice`: reject secret `len` argument (`ls != 0`) with diagnostic `"secret-dependent raw_ptr slice length"`.
   - In `st_vec_truncate`: reject secret `new_len` argument with diagnostic `"secret-dependent vec_truncate length"`.
   - Enforce CT checks on ANY function that declares a `(secret true)` parameter (not only functions marked `(constant_time true)`).
   - Propagate taint back through `mut_ref` bindings (record `mut_ref` origin in `CtVar` so `deref_set` / `field_set` taints the underlying variable).
   - Fail closed (emit CT diagnostic) if the interprocedural fixed-point loop reaches its iteration cap without converging (`changed != 0` at final iteration).

### 2.3 Task D1.3 — `libconveyor` Concurrency, UAF & RSS Fixes

1. **Fix `fast_active_seg` UAF Race (`conveyor_pipeline.telos:719-755`):**
   - **CRITICAL:** Previously masked ONLY by the compiler's `merge_moved_or` `Arc<WriteSegment>` leak! Once D1.2 fixes the leak, `wp_worker_entry` dereferencing `(arc_borrow_raw WriteSegment cur_fast).reserved_cursor` without holding `wp_rot_mtx` or an `Arc` clone would be a live Use-After-Free!
   - Fix: Read `active_seg[0]`'s `reserved_cursor` and identity (`data_addr`) safely by acquiring `wp_rot_mtx` (or holding an `Arc<WriteSegment>` clone taken under `wp_rot_mtx`) instead of raw-borrowing `fast_active_seg` lock-free.
2. **Eliminate `rp_mtx` + `prefault_slab` -> `tp_parallel_for` ThreadPool Deadlock (`conveyor_pool.telos:159-171`, `conveyor_pipeline.telos:922-1085`):**
   - Never call `tp_parallel_for` from inside `pool_acquire` when called under a lock (or remove the nested `tp_parallel_for` inside `prefault_slab`, using sequential inline page-touching which is already fast for 64 KB–2 MB slabs and CANNOT self-deadlock the shared ThreadPool!).
   - Add an atomic `rp_active_tasks` counter on `ConveyorState` (incremented on `rp_worker_entry` enqueue, decremented on worker exit) and cap total live `rp_worker_entry` tasks (`rp_active_tasks < max_par * 2`) so rapid `conveyor_lseek` invalidations cannot flood the shared ThreadPool with thousands of stale tasks.
3. **Fix `TpQueue::items` Unbounded Growth (`conveyor_threadpool.telos:78-94`):**
   - Compact `q.items` when `qhead >= 256` and `qhead * 2 >= qlen` (copy live tail `[qhead..qlen)` down to `[0..live)`, `vec_truncate(items, live)`, `head = 0`) so sustained non-empty traffic never leaks queue memory.
4. **Eliminate `wp_worker_entry` Spin & Tighten Yield Loops (`conveyor_pipeline.telos:589-598,699-773`, `conveyor_api.telos:737-748`):**
   - Replace `wp_worker_entry` idle polling with clean `wp_idle_cv` condvar wait when `active_seg` is present, and exit cleanly when no pending/active work exists; cap/yield responsibly in `wp_seal_active_locked` and `conveyor_read_impl`.
5. **Multi-Reader Wakeup Validation (`conveyor_api.telos:616-678`):**
   - Record `my_gen = rp.generation` and verify `rp.queue[0]` matches expected offset (`read_start + total_read`) upon waking from `rp_cv_consumer` (re-invalidating/adjusting cleanly if a concurrent reader or `lseek` shifted the queue).
6. **Fix `conveyor_multi_thread_test.cpp` Extent Tracking (`libconveyor/test/conveyor_multi_thread_test.cpp:132-180`):**
   - Track the actual maximum file extent written (or cap `read_pos` to actual file size via `conveyor_lseek(conv, 0, SEEK_END)` / atomic `max_file_offset`) instead of unbounded monotonic `total_bytes_written` across backwards seeks, eliminating the 1.27 GB `MockStorage::data.resize()` RSS blowup.

### 2.4 Task D1.4 — Red-Team Regression Suite, Bootstrap Seed Refresh & 6-Repo Verification

- Add permanent red-team probes (`P1`–`P12` + `st_set` UAF/alias + `merge_moved_or` drop check + `vec_truncate` drop check + CT laundering) to `tests/test_telos_self_host.sh`.
- Run `./bootstrap.sh --update-seed` to refresh `bootstrap/telos_stage0.ll.xz` + `.sha256` from the hardened 3-stage `--no-cache` fixed point.
- Rebuild `build/telos`, pass `ctest --test-dir build`, reinstall `~/.local/bin/telos`, re-verify all 6 sibling repos + 50× `conveyor_multi_thread_test` soak, verify `objdump -d` of `libconveyor_telos.a` shows `Arc<WriteSegment>` drops emitted, and push `project_telos` and `libconveyor`.
