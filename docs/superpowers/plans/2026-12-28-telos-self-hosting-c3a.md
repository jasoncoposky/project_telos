# Milestone C3A Implementation Plan
## Persistent MorpheKV-Format Workspace Store, Incremental Z3 Proof & Object Cache, and Workspace CLI

**Spec:** `docs/superpowers/specs/2026-12-28-telos-self-hosting-c3a-design.md`
**Constraint:** ZERO edits to `src/` or `include/`. All 28 `self/modules/*.telos` strictly `< 85,000` bytes. Every task gets two-stage Spec + Code review before moving on.

---

### Task C3A.1 — Host Shim POSIX Helpers + Pure-Telos SHA-256 & CRC32-IEEE (`telos_sh_hash.telos`)
- **Files:**
  - `self/shim/telos_host_shim.c`: add `telos_sh_mkdir_p`, `telos_sh_rename`, `telos_sh_append_file` (~35 LOC, `O_WRONLY|O_CREAT|O_APPEND` + short-write loop + `fsync`).
  - `self/modules/telos_sh_shim.telos`: declare externs + public wrappers `sh_mkdir_p`, `sh_rename`, `sh_append_file_slice`, `sh_file_exists`.
  - `self/modules/telos_sh_hash.telos` *(new module)*: pure Z3-verified `crc32_ieee_update`, `crc32_ieee_finalize`, `crc32_ieee`, `wal_record_crc32`, `sha256_bytes`, `sha256_hex`, `sha256_2_hex`.
  - `self/telos.workspace.json`: register `telos_sh_hash` right after `telos_sh_buf`.
- **Verification Gates:**
  1. `wc -c self/modules/*.telos` (all `< 85,000` B).
  2. Stage-0 `ws verify --dir self` (0 diagnostics).
  3. 3-stage bit-for-bit fixed point (`tests/test_telos_self_host.sh`).
  4. Native `telos_stage2 ws test` on NIST SHA-256 vectors (`""`, `"abc"`, `"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"`) + CRC32-IEEE `"123456789" == 0xCBF43926` + `wal_record_crc32` parity check against `morphekv_crc32_ieee`.
- **Commit:** `feat(self): add POSIX cache shim helpers and pure-Telos SHA-256 / CRC32-IEEE (telos_sh_hash)`

### Task C3A.2 — Self-Contained MorpheKV-Format WAL Store & Object Cache (`telos_sh_cache.telos`)
- **Files:**
  - `self/modules/telos_sh_cache.telos` *(new module)*:
    - `WalCache` struct + `wal_disabled`, `wal_open(ws_dir, read_only)`, `wal_has`, `wal_get`, `wal_put`, `wal_del`, `wal_flush`, `wal_compact`, `wal_count_prefix`.
    - Exact MorpheKV WAL wire format (`[crc32:u32 LE][op:u32 LE][key_len:u32 LE][val_len:u32 LE][key][val]`, `op=1 PUT`, `op=2 DEL`), crash-safe torn-tail & bad-CRC recovery, open-addressed power-of-two hash table (`load <= 0.65`, clean rehash), atomic compaction via `.tmp.<pid>` + `sh_rename`.
    - Object cache helpers: `obj_cache_key`, `obj_cache_try_copy`, `obj_cache_store` (verifying byte size + CRC32 on every read; fail-safe miss on corruption).
  - `self/telos.workspace.json`: register `telos_sh_cache` right after `telos_sh_hash`.
- **Verification Gates:**
  1. `wc -c self/modules/*.telos` (all `< 85,000` B).
  2. Stage-0 `ws verify --dir self` (0 diagnostics).
  3. 3-stage bit-for-bit fixed point (`tests/test_telos_self_host.sh`).
  4. Native `telos_stage2` integration tests exercising: PUT/GET/overwrite/DEL, reopen persistence, torn-tail truncation recovery, corrupted-byte CRC rejection, auto-compaction shrinking file size while preserving all live keys, and object cache store/hit/corrupt-file-miss.
- **Commit:** `feat(self): add MorpheKV-format CRC32 WAL workspace store and object cache (telos_sh_cache)`

### Task C3A.3 — Z3 Per-SMT-Query Proof Cache + LLVM `.o` Object Cache + `--no-cache`
- **Files:**
  - `self/modules/telos_sh_ir.telos`: add `proof_cache_hits: i64` and `proof_cache_misses: i64` to `VerifiedToken`.
  - `self/modules/telos_sh_vc_smt.telos` & `self/modules/telos_sh_vc.telos`: add `verify_workspace_vcs_cached(ws, timeout_ms, strict_overflow, emit_diags, cache)` caching `UNSAT` queries under `proof:<sha256("vc:v1:" || smt)>` (never caching `SAT`/`UNKNOWN`/errors), tracking hit/miss counts into `VerifiedToken`.
  - `self/modules/telos_sh_main.telos`:
    - Parse `--no-cache` CLI flag.
    - Open `WalCache` for workspace commands (`ws verify`, `ws build`, `ws test`) unless `--no-cache`.
    - Flush newly proved VCs on exit (even on partial failure, never caching failing queries).
    - In `run_build` (workspace mode, cache enabled): check `obj_cache_try_copy` before calling `sh_llvm_emit_obj_ex`; store on miss via `obj_cache_store`.
    - Include `proof_cache_hits`, `proof_cache_misses` (and `obj_cache_hit` in `build`) in JSON output.
  - `tests/test_telos_self_host.sh`: pass `--no-cache` on Stage-1 -> Stage-2 and Stage-2 -> Stage-3 fixed-point builds so fixed-point verification always proves & compiles from scratch.
- **Verification Gates:**
  1. `wc -c self/modules/*.telos` (all `< 85,000` B).
  2. Stage-0 `ws verify --dir self` (0 diagnostics).
  3. 3-stage bit-for-bit fixed point (`tests/test_telos_self_host.sh`).
  4. Warm vs. cold tests with `telos_stage2` on `project_lithos`, `project_morphekv`, and `self/`:
     - Cold `ws verify` populates `.telos_ws/cache.wal`; warm `ws verify` gets `proof_cache_misses == 0` and 100% hits in `< 1s`!
     - Cold (`--no-cache`) `.o` == Warm (`obj_cache_hit: true`) `.o` bit-for-bit SHA-256 match!
     - Failing VC (`SAT` / `slice_oob`) is NOT cached (second run still fails with exit `2`).
- **Commit:** `feat(self): integrate persistent Z3 proof cache, LLVM object cache, and --no-cache`

### Task C3A.4 — Workspace CLI Subcommands (`ws init`, `ws status`, `ws sync`, `ws lock`)
- **Files:**
  - `self/modules/telos_sh_ws_cli.telos` *(new module)*:
    - `run_ws_init(ws_dir, ws_name)`
    - `run_ws_status(ws_dir)`
    - `run_ws_sync(ws_dir, timeout_ms, strict_overflow, rebuild)`
    - `run_ws_lock(ws_dir, check_only)`
    - `update_ws_cache_records(ws, ws_dir, cache)` (shared helper updating `meta:workspace` + `mod:<name>` after verification).
  - `self/modules/telos_sh_main.telos`: dispatch `ws init`, `ws status`, `ws sync`, `ws lock` and parse `--name`, `--rebuild`, `--check`.
  - `self/telos.workspace.json`: register `telos_sh_ws_cli` right before `telos_sh_main`.
- **Verification Gates:**
  1. `wc -c self/modules/*.telos` (all `< 85,000` B).
  2. Stage-0 `ws verify --dir self` (0 diagnostics).
  3. 3-stage bit-for-bit fixed point (`tests/test_telos_self_host.sh`).
  4. End-to-end CLI test on `telos_stage2`: `ws init` (and fail-closed on existing manifest) -> `ws status` -> `ws sync` -> `ws status` (0 dirty) -> `ws lock` -> `ws lock --check` (exit 0) -> edit module -> `ws status` (1 dirty) -> `ws lock --check` (exit 1 drift) -> `ws sync --rebuild` -> `ws lock` -> `ws lock --check` (exit 0).
- **Commit:** `feat(self): add ws init, ws status, ws sync, and ws lock CLI commands (telos_sh_ws_cli)`

### Task C3A.5 — Permanent C3A Regression Suite, 22/22 CTests, 6/6 Ecosystem Sweep & Push
- **Files:**
  - `tests/test_telos_self_host.sh`: add `[C3A-1/3]` (crypto/WAL/object-cache/torn-tail recovery tests), `[C3A-2/3]` (warm vs. cold Z3 proof cache & bit-for-bit `.o` cache parity + fail-closed SAT non-caching), and `[C3A-3/3]` (`ws init` / `ws status` / `ws sync` / `ws lock` / `--check` drift tests).
- **Verification Gates:**
  1. Full `ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure` -> **22/22 PASS (100%)**.
  2. Final standalone `telos_stage2` sweep across all 6 ecosystem repos (`136/136` native `ws test` + `libconveyor` `952` VCs) verifying warm cache speedup + clean repo working trees (remove any generated `.telos_ws/cache.wal` from sibling repos if untracked or already gitignored — verify `git status` clean across all 6 sibling repos!).
  3. Two-stage Spec + Code review clean -> push `origin/main`.
- **Commit:** `test(self): add Milestone C3A cache, WAL recovery, and workspace CLI regressions`
