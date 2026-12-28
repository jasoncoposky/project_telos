# Project Telos Self-Hosting — Milestone C3A Design Specification
## Persistent MorpheKV-Format Workspace Store, Incremental Z3 Proof & Object Cache, and Workspace CLI

**Date:** 2026-12-28
**Status:** Approved
**Target Workspace:** `project_telos/self/` (Zero edits to C++20 `src/` or `include/`)
**Prerequisites:** Milestone C1 (`9271d49`) & Milestone C2 (`d0d4778`) — 6/6 ecosystem repos passing 100% on standalone `telos_stage2`, 22/22 `project_telos` CTests passing, 3-stage bit-for-bit fixed point verified.

---

## 1. Goal & Scope

Milestone C3 (Self-Hosting Phase 3 — Production Cutover) is decomposed into three focused sub-milestones:
- **C3A (This Spec):** Persistent MorpheKV-format workspace store (`.telos_ws/cache.wal` + `.telos_ws/obj/<sha256>.o`), zero-stale-proof per-SMT-query Z3 proof cache, content-addressed LLVM `.o` object cache, `--no-cache` flag, and workspace CLI subcommands (`ws init`, `ws status`, `ws sync`, `ws lock`).
- **C3B (Next):** Prisma Studio Bridge compatibility (`telos fmt --to json|sexpr`, `ws explain --json`) and core pure-Telos MCP server (`telos mcp --stdio`).
- **C3C (Final):** Cold-clone bootstrap story, archiving C++20 to branch `cpp`, promoting pure-Telos to primary `main`, and updating `CMakeLists.txt` / `bootstrap.sh` / `TelosMacros.cmake` / Prisma Studio Bridge.

### Non-Negotiable Constraints
1. **Zero C++20 Compiler Edits:** Never modify `project_telos/src/` or `project_telos/include/`.
2. **Zero Circular Dependency on Sibling Repos:** Pure-Telos `project_telos/self/` implements SHA-256, CRC32-IEEE, and the MorpheKV WAL wire format directly in Z3-verified `ir_version 10` Telos — requiring zero pre-built sibling archives (`libmorphekv_telos.a` / `libmorphekvg_telos.a`) and working identically in Stage-1/2/3 and on cold clones.
3. **Module Size Cap:** Every module under `self/modules/*.telos` stays strictly `< 85,000` bytes (`wc -c`).
4. **Fail-Closed Verification Soundness:** Only `UNSAT` (proved) SMT queries may be cached; `SAT`, `UNKNOWN`, and solver errors are never cached. Corrupted WAL tails or corrupted `.o` cache files fail safe (truncate torn tail / treat as cache miss and re-emit).
5. **Fixed-Point Determinism:** `stage2.ll == stage3.ll` and `stage2.o == stage3.o` remain bit-for-bit identical under `--no-cache`, AND warm cached `.o` artifacts are bit-for-bit identical to cold uncached `.o` artifacts.

---

## 2. Architecture & Acyclic Module Graph

Three new pure-Telos modules are added to `self/telos.workspace.json` (total: 28 modules), plus three minimal POSIX helpers in `self/shim/telos_host_shim.c`:

```mermaid
flowchart TD
    SHIM["telos_host_shim.c (+3 POSIX helpers)<br/>mkdir_p · rename · append_file"]
    M_SHIM["telos_sh_shim"]
    M_BUF["telos_sh_buf"]
    M_HASH["NEW: telos_sh_hash<br/>FIPS 180-4 SHA-256 · IEEE CRC32"]
    M_CACHE["NEW: telos_sh_cache<br/>MorpheKV WAL · Hash Index · Obj Cache"]
    M_VC["telos_sh_vc_smt / telos_sh_vc<br/>Per-SMT-Query Z3 Proof Cache"]
    M_WSCLI["NEW: telos_sh_ws_cli<br/>ws init · ws status · ws sync · ws lock"]
    M_MAIN["telos_sh_main<br/>CLI dispatch · --no-cache · Obj Cache"]

    SHIM --> M_SHIM
    M_BUF --> M_HASH
    M_SHIM --> M_CACHE
    M_BUF --> M_CACHE
    M_HASH --> M_CACHE
    M_HASH --> M_VC
    M_CACHE --> M_VC
    M_CACHE --> M_WSCLI
    M_VC --> M_WSCLI
    M_WSCLI --> M_MAIN
    M_CACHE --> M_MAIN
```

### 2.1 Minimal C11 Host Shim Additions (`self/shim/telos_host_shim.c`)
Three thin POSIX wrappers using the existing `(ptr, len)` flat-ABI convention:
1. `int32_t telos_sh_mkdir_p(const void* path_ptr, int64_t path_len)`: Creates directory and any missing parent components (`0755`, ignoring `EEXIST` when target is a directory; returns `0` on success, `-1` on error).
2. `int32_t telos_sh_rename(const void* old_ptr, int64_t old_len, const void* new_ptr, int64_t new_len)`: Atomic POSIX `rename(2)` (returns `0` on success, `-1` on error).
3. `int32_t telos_sh_append_file(const void* path_ptr, int64_t path_len, const void* data_ptr, int64_t data_len)`: Opens file with `O_WRONLY | O_CREAT | O_APPEND` (`0644`), writes all `data_len` bytes in a short-write loop, calls `fsync(fd)` + `close(fd)` (returns `0` on success, `-1` on error).

Corresponding public safe wrappers in `telos_sh_shim.telos`: `sh_mkdir_p`, `sh_rename`, `sh_append_file_slice`, plus `sh_file_exists(path: slice u8) -> bool` (implemented via `telos_sh_read_file(path, null, 0) >= 0`).

---

## 3. Pure-Telos Hashing (`telos_sh_hash.telos`)

- **`crc32_ieee_update(crc: u32, data: slice u8) -> u32`** & **`crc32_ieee_finalize(crc: u32) -> u32`** (polynomial `0xEDB88320`, init `0xFFFFFFFF`, final XOR `0xFFFFFFFF`).
- **`wal_record_crc32(op: u32, key: slice u8, val: slice u8) -> u32`**: Computes IEEE 802.3 CRC32 over `op` (4 bytes LE) || `key` || `val`, matching `project_morphekv`'s `morphekv_crc32_ieee` byte-for-byte.
- **`sha256_bytes(data: slice u8, out_32: mut_slice u8) -> void`** & **`sha256_hex(data: slice u8, out: mut_ref (vec u8)) -> void`**: Pure Z3-verified FIPS 180-4 SHA-256 supporting arbitrary multi-block messages and emitting lowercase 64-char hex directly into a `vec u8` buffer.
- **`sha256_2_hex(a: slice u8, b: slice u8, out: mut_ref (vec u8)) -> void`**: Streaming/concatenated SHA-256 helper for domain-separated cache keys (`domain || payload`) without redundant large copies.

---

## 4. MorpheKV-Format WAL Workspace Store (`telos_sh_cache.telos`)

### 4.1 Binary Wire Format (`.telos_ws/cache.wal`)
Exact match to `MorphekvWalHeader` (`16`-byte header + key bytes + value bytes):
- Bytes `0..3`: `crc32` (`u32` LE) = `wal_record_crc32(op, key, val)`
- Bytes `4..7`: `op` (`u32` LE): `1 = PUT`, `2 = DEL`
- Bytes `8..11`: `key_len` (`u32` LE, max `1 MiB`)
- Bytes `12..15`: `val_len` (`u32` LE, max `16 MiB`)
- Bytes `16 .. 16+key_len-1`: raw key bytes
- Bytes `16+key_len .. 16+key_len+val_len-1`: raw value bytes

### 4.2 In-Memory Representation & Operations
- `WalCache` struct owns:
  - `enabled: i32` (`0` = disabled / `--no-cache`, `1` = active)
  - `ws_dir: vec u8`, `wal_path: vec u8`, `obj_dir: vec u8`
  - `pool: vec u8` (contiguous byte arena storing live key and value slices)
  - `keys: vec StrSpan`, `vals: vec StrSpan`, `alive: vec i32` (entry table)
  - `buckets: vec i32` (power-of-two open-addressed hash table, load factor <= 0.65, FNV-1a 64-bit key hash)
  - `pending: vec u8` (buffered WAL records awaiting batch flush)
  - `wal_bytes: i64`, `live_bytes: i64`, `live_count: i64`, `corrupt_tail: i32`
- **Recovery (`wal_open`):** Reads `.telos_ws/cache.wal` if present. Scans sequentially, verifying `16 + key_len + val_len <= remaining` and `crc32 == wal_record_crc32(op, key, val)`. On any truncated or corrupted record, stops cleanly (`corrupt_tail = 1`) while preserving all prior verified records; next `wal_flush` compacts cleanly to remove the torn tail.
- **Mutation & Flush (`wal_put`, `wal_del`, `wal_flush`):**
  - `wal_put` / `wal_del` update the in-memory index and append encoded WAL records to `pending`.
  - `wal_flush` ensures `.telos_ws/` exists (`sh_mkdir_p`), then:
    - If `corrupt_tail != 0` OR `(wal_bytes + pending_len > 65536 && wal_bytes + pending_len > live_bytes * 2)`, performs **atomic compaction**: writes all live entries to `<wal_path>.tmp.<pid>`, calls `sh_rename` onto `<wal_path>`.
    - Otherwise, appends `pending` via `sh_append_file_slice`.
- **Key Namespaces:**
  - `meta:workspace` — `v1|<epoch>|<manifest_sha256>|<mod_count>`
  - `mod:<name>` — `v1|<src_sha256>|<vc_passed>|<loops>|<slices>`
  - `proof:<sha256_hex>` — `U1` (2-byte sentinel marking verified `UNSAT`)
  - `obj:<sha256_hex>` — `<size_i64>|<crc32_u32>` (integrity metadata for `.telos_ws/obj/<sha256_hex>.o`)

### 4.3 Content-Addressed Object Cache (`.telos_ws/obj/<sha256_hex>.o`)
- `obj_cache_key(opt_level, cpu_slice, ll_slice, out_hex)`: computes `SHA-256("obj:v1:" || opt || ":" || cpu || ":" || ll_slice)`.
- `obj_cache_try_copy(cache, key_hex, dst_obj_path) -> i32`:
  - Checks `wal_get(cache, "obj:" || key_hex)` for expected `(size, crc32)`.
  - Reads `.telos_ws/obj/<key_hex>.o`, verifies `len == expected_size` and `crc32_ieee == expected_crc32`.
  - On match, writes to `dst_obj_path` (via temp + atomic rename) and returns `1` (hit). On any mismatch or missing file, returns `0` (miss, fail-safe).
- `obj_cache_store(cache, key_hex, src_obj_path) -> i32`:
  - Reads freshly emitted `src_obj_path`, computes `(size, crc32)`, ensures `.telos_ws/obj/` exists, writes `.telos_ws/obj/<key_hex>.o.tmp.<pid>` + atomic `sh_rename` to `.telos_ws/obj/<key_hex>.o`, and records `wal_put(cache, "obj:" || key_hex, "<size>|<crc32>")`.

---

## 5. Z3 Proof Cache Integration (`telos_sh_vc_smt.telos`, `telos_sh_vc.telos`)

- Extend `VerifiedToken` (`telos_sh_ir.telos`) with `proof_cache_hits: i64` and `proof_cache_misses: i64`.
- In `telos_sh_vc_smt.telos` (`check_query_cached` / `check_vc`):
  - Before calling `shim::fn:sh_z3_check`, when `cache.enabled != 0`:
    - Build `proof:<sha256("vc:v1:" || smt_bytes)>`.
    - If `cache::fn:wal_has(cache, key) != 0`: increment `env.proof_hits` and return `0` (`UNSAT`) immediately without invoking Z3!
  - On cache miss: invoke `shim::fn:sh_z3_check(smt, timeout_ms, model_out)`:
    - Increment `env.proof_misses`.
    - **If and only if `rc == 0` (`UNSAT`)**: call `cache::fn:wal_put(cache, key, "U1")`.
    - If `rc != 0` (`SAT`, `UNKNOWN`, error): **never cache**; propagate failure diagnostic identically to uncached execution.
- Single-file `verify`/`build` (no workspace directory) runs with `cache.enabled = 0` (`wal_disabled()`). Workspace commands (`ws verify`, `ws build`, `ws test`, `ws sync`) open `<ws_dir>/.telos_ws/cache.wal` unless `--no-cache` is passed, and flush newly proved entries even if a later VC fails (so already-proved functions aren't re-proved on the next edit — while the failed query is never cached!).

---

## 6. Workspace CLI Subcommands (`telos_sh_ws_cli.telos`, `telos_sh_main.telos`)

1. **`telos ws init [--dir <path>] [--name <name>]`**:
   - Defaults `--dir` to `.` and `--name` to basename of `--dir` (or `"telos_app"`).
   - Fails closed (exit `1`) if `<dir>/telos.workspace.json` already exists.
   - Creates `<dir>/modules/`, writes `telos.workspace.json` and starter `<dir>/modules/<name>.telos` (valid Z3-verifiable `ir_version 10` module with a public function and a `(test ...)` block), prints `{"ok":true,"command":"ws init",...}`.
2. **`telos ws status [--dir <path>]`**:
   - Loads `telos.workspace.json` and opens `<dir>/.telos_ws/cache.wal` (read-only; does not create `.telos_ws` if absent).
   - Computes live SHA-256 of each module's `.telos` source file and compares against stored `mod:<name>` hash to classify each module as `"clean"` vs `"dirty"` (or `"unindexed"`).
   - Prints JSON: `{"ok":true,"backend":"morphekv_wal","workspace_name":...,"module_count":N,"dirty_modules":D,"proof_cache_entries":P,"obj_cache_entries":O,"wal_bytes":B,"modules":[...]}`.
3. **`telos ws sync [--dir <path>] [--rebuild]`**:
   - If `--rebuild`, unlinks `<dir>/.telos_ws/cache.wal` before opening a fresh cache.
   - Loads, parses, typechecks, borrowchecks, CT-checks, and Z3-verifies the workspace using `cache`.
   - On success, updates `meta:workspace` and every `mod:<name>` record in `cache`, forces compaction if `--rebuild` or dirty, flushes `cache.wal`, and prints JSON summary (`ok`, `vc_checks_passed`, `proof_cache_hits`, `proof_cache_misses`, `wal_bytes`, `rebuilt`).
4. **`telos ws lock [--dir <path>] [--check]`**:
   - Loads `telos.workspace.json` and computes deterministic topological order + SHA-256 of `telos.workspace.json` and every module source file.
   - Builds deterministic JSON lockfile payload (`schema_version: 1`, `workspace_name`, `manifest_sha256`, `modules: [{"name":...,"path":...,"sha256":...}]` in topological order).
   - Without `--check`: writes `<dir>/telos.lock.json` atomically (`tmp.<pid>` + `rename`) and prints `{"ok":true,"lockfile":...,"modules":N}`.
   - With `--check`: reads existing `<dir>/telos.lock.json` and performs exact byte comparison; exits `0` with `{"ok":true,"in_sync":true}` on match, or exits `1` with `{"ok":false,"in_sync":false,"error":"lockfile drift detected"}` on missing/mismatched lockfile.
5. **Existing commands (`ws verify`, `ws build`, `ws test`):**
   - Accept `--no-cache` flag.
   - Open `<dir>/.telos_ws/cache.wal` (when `--dir` is used and `--no-cache` is not set), update `mod:<name>` & `meta:workspace` on verified pass, flush `cache.wal`, and include `"proof_cache_hits":H,"proof_cache_misses":M` (plus `"obj_cache_hit":true|false` on `build`) in JSON output.

---

## 7. Verification & Acceptance Criteria

1. **Zero C++20 edits:** `git diff --stat -- src include` is empty.
2. **Module size cap:** All 28 `self/modules/*.telos` strictly `< 85,000` bytes.
3. **Crypto & WAL unit tests:** SHA-256 NIST vectors (`""`, `"abc"`, 2-block), CRC32-IEEE `"123456789" == 0xCBF43926`, WAL PUT/GET/DEL/reopen/torn-tail/corrupt-CRC/compaction, object cache hit/miss/corruption-fallback all pass via native `telos_stage2 ws test`.
4. **Warm vs. cold bit-for-bit identity & speedup:** Cold (`--no-cache`) and warm cached `telos_stage2 ws build` emit **bit-for-bit identical** `.o` files (`sha256` match), with warm `ws verify` achieving **100% proof cache hits** (`proof_cache_misses == 0`) and warm `ws build` achieving `obj_cache_hit: true`.
5. **Fail-closed cache soundness:** A failing VC (`SAT` / `slice_oob`) is never cached; re-running `ws verify` still rejects it with exit `2`.
6. **Workspace CLI parity:** `ws init` -> `ws status` -> `ws sync` -> `ws status` (0 dirty) -> `ws lock` -> `ws lock --check` (pass) -> mutate file -> `ws lock --check` (reject rc=1) -> `ws status` (1 dirty) -> `ws sync --rebuild`.
7. **Full 3-stage bit-for-bit fixed point (`--no-cache`):** `Stage-2 == Stage-3` (`stage2.ll == stage3.ll` and `stage2.o == stage3.o`) + **22/22 `project_telos` CTests PASS** + **6/6 ecosystem repos PASS** (`136/136` native `ws test` + `libconveyor` `952` VCs).
