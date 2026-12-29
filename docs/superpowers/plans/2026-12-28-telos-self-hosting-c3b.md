# Milestone C3B Implementation Plan
## Prisma Studio Bridge Compatibility (`telos fmt`, Enriched `ws verify`, `ws explain`) & Core 11-Tool Pure-Telos MCP Server

**Spec:** `docs/superpowers/specs/2026-12-28-telos-self-hosting-c3b-design.md`
**Constraint:** ZERO edits to `src/` or `include/`. All 33 `self/modules/*.telos` strictly `< 85,000` bytes. Every task gets two-stage Spec + Code review before moving on.

---

### Task C3B.1 — Stdin Host Shim Helpers + Pure-Telos RFC 8259 JSON Engine (`telos_sh_json.telos`)
- **Files:**
  - `self/shim/telos_host_shim.c`: add `telos_sh_read_stdin_chunk`, `telos_sh_read_line_stdin` (~40 LOC, `EINTR`-safe, zero warnings under `-Wall -Wextra -Werror`).
  - `self/modules/telos_sh_shim.telos`: declare externs + safe wrappers `sh_read_stdin_vec` (16 MiB cap) and `sh_read_line_stdin_vec` (4 MiB cap).
  - `self/modules/telos_sh_json.telos` *(new 29th module, importing `telos_sh_buf`)*: arena-indexed RFC 8259 JSON parser (`json_parse`, depth cap 64, full escapes including `\uXXXX`, trailing-junk rejection), query helpers (`json_obj_get`, `json_arr_len`, `json_arr_get`, `json_copy_str`, `json_get_i64`, `json_get_bool`), JSON writer helpers (`json_push_str`, `json_push_i64`, `json_push_bool`), and `json_parse_manifest` (for `telos_sh_ws_cli.telos`).
  - `self/modules/telos_sh_ws_cli.telos`: switch `load_manifest` to use `telos_sh_json::fn:json_parse_manifest` (eliminating C3A.4's pre-existing extra-field manifest note!).
  - `self/telos.workspace.json`: register `telos_sh_json` right after `telos_sh_buf`.
- **Verification Gates:**
  1. `cc -std=c11 -O2 -Wall -Wextra -Werror` on `telos_host_shim.c`.
  2. `wc -c self/modules/*.telos` (all 29 modules `< 85,000` B).
  3. Stage-0 `ws verify --dir self` (0 diags) + 3-stage `--no-cache` fixed point.
  4. Native `telos_stage2 ws test` on `telos_sh_json` (objects, arrays, escapes, `\u0041`, negative/large ints, floats, booleans, nulls, depth > 64 rejection, trailing junk rejection, manifest with extra `"kind": "name"` field).
- **Commit:** `feat(self): add stdin shim helpers and pure-Telos RFC 8259 JSON engine (telos_sh_json)`

### Task C3B.2 — Bidirectional `telos fmt` (`telos_sh_fmt_json.telos`, `telos_sh_fmt_sexpr.telos`)
- **Files:**
  - `self/modules/telos_sh_fmt_json.telos` *(new 30th module)*: `emit_module_json` (exact Stage-0 JSON IR schema) + `parse_module_json` (JSON -> `WorkspaceIr` / `IrModule`, supporting all `ir_version 10` types, decls, stmts, exprs, tests!).
  - `self/modules/telos_sh_fmt_sexpr.telos` *(new 31st module)*: canonical pretty-printed `emit_module_sexpr` + `run_fmt(in_path, to_fmt, out_path)` handling `--input -` (stdin), auto-detecting `{` vs `(`, and emitting `--to json` or `--to sexpr` to `--out` or stdout.
  - `self/modules/telos_sh_main.telos`: wire `telos fmt --input <file|-> --to json|sexpr [--out <file>]` (`cmd = 10`).
  - `self/telos.workspace.json`: register `telos_sh_fmt_json` and `telos_sh_fmt_sexpr`.
- **Verification Gates:**
  1. `wc -c self/modules/*.telos` (all 31 modules `< 85,000` B).
  2. Stage-0 `ws verify --dir self` (0 diags) + 3-stage `--no-cache` fixed point.
  3. Round-trip verification with `telos_stage2`: `sexpr -> json -> sexpr -> verify` across real modules from all 6 ecosystem repos (`lithos_avu_match.telos`, `dendron_*`, `morphekvg_*`, `morphe_*`, `morphekv_*`, `conveyor_*`) + stdin `--input -` pipe test + verifying valid JSON & exact Stage-0 key parity for Prisma!
- **Commit:** `feat(self): add bidirectional S-expr <-> JSON IR formatter (telos fmt)`

### Task C3B.3 — Contract Explainer (`telos_sh_explain.telos`) + Enriched `ws verify` JSON + Live Prisma Smoke Test
- **Files:**
  - `self/modules/telos_sh_explain.telos` *(new 32nd module)*:
    - `render_expr_english` & `render_expr_sexpr` (reusing `telos_sh_fmt_sexpr`), `render_type_display`, `allowed_effects` / `forbidden_effects`, `loop_summaries`, `security_notes`, `ContractStrength` classification (`strong`/`partial`/`unconstrained`/`vacuous`/`tautological`), and **real Z3 concrete witness generation** (`valid_examples` + `rejected_examples` via `sh_z3_check`).
    - `run_explain(is_dir, path, mod_filter, fn_filter, include_private, max_examples, max_rejected, as_markdown)` emitting exact Stage-0 `ContractExplanationReport` JSON or readable Markdown.
  - `self/modules/telos_sh_main.telos`:
    - Wire `telos explain` & `telos ws explain` (`cmd = 11`) with `--dir`, `--input`, `--module`, `--fn`, `--include-private`, `--with-mutations`, `--max-examples`, `--max-rejected`, `--max-mutants`, `--json`, `--markdown`.
    - Enrich `ws verify` JSON output with `ordered_module_names`, `report`, `module_reports`, and structured `diagnostics` (while keeping stderr `[stage=code]` format intact!).
  - `self/telos.workspace.json`: register `telos_sh_explain`.
- **Verification Gates:**
  1. `wc -c self/modules/*.telos` (all 32 modules `< 85,000` B).
  2. Stage-0 `ws verify --dir self` (0 diags) + 3-stage `--no-cache` fixed point.
  3. **Live Prisma Studio Bridge smoke test:** launch temporary `node /home/darkfell/dev/project_prisma/server/studio-bridge.mjs --port 14174 --telos-bin /tmp/telos_self_host/telos_stage2`, curl `/api/workspace/open`, `/api/workspace/verify`, and `/api/explain` against `project_lithos/telos` -> all return HTTP 200 valid JSON with real witnesses & clean diagnostics, then shut down temp bridge cleanly!
- **Commit:** `feat(self): add Z3 contract explainer (ws explain) and Prisma-compatible ws verify JSON`

### Task C3B.4 — Core 11-Tool Pure-Telos MCP Server (`telos_sh_mcp.telos`)
- **Files:**
  - `self/modules/telos_sh_mcp.telos` *(new 33rd module)*:
    - JSON-RPC 2.0 stdio loop (`run_mcp_stdio`) handling `initialize` (`protocolVersion: "2024-11-05"`), `notifications/initialized`, `ping`, `resources/list`, `tools/list` (all 11 tool schemas), and `tools/call` for all 11 tools:
      `telos_get_schema`, `telos_convert_format`, `telos_verify`, `telos_run_tests`, `telos_build_native`, `telos_ws_status`, `telos_ws_verify`, `telos_ws_build`, `telos_ws_sync`, `telos_ws_lock`, `telos_explain_contracts`.
    - Clean JSON-RPC error responses (`-32700` Parse error, `-32600` Invalid Request, `-32601` Method not found, `-32602` Invalid params) and fail-closed `isError: true` tool results.
  - `self/modules/telos_sh_main.telos`: wire `telos mcp --stdio` and `telos --stdio` (`cmd = 12`).
  - `self/telos.workspace.json`: register `telos_sh_mcp`.
- **Verification Gates:**
  1. `wc -c self/modules/*.telos` (all 33 modules `< 85,000` B).
  2. Stage-0 `ws verify --dir self` (0 diags) + 3-stage `--no-cache` fixed point.
  3. End-to-end Python JSON-RPC 2.0 stdio test harness piped to `/tmp/telos_self_host/telos_stage2 mcp --stdio` exercising `initialize`, `notifications/initialized`, `ping`, `resources/list`, `tools/list` (11 tools), ALL 11 `tools/call` happy paths + fail-closed error paths (bad VC in `telos_verify`, drift in `telos_ws_lock`, malformed JSON `-32700`, unknown tool `-32602`).
- **Commit:** `feat(self): add pure-Telos 11-tool JSON-RPC 2.0 stdio MCP server (telos_sh_mcp)`

### Task C3B.5 — Permanent C3B Regression Suite, 22/22 CTests, Live Prisma Check & Push
- **Files:**
  - `tests/test_telos_self_host.sh`: add `[C3B-1/4]` (RFC 8259 JSON parser/writer + extra-field manifest), `[C3B-2/4]` (`telos fmt` `sexpr <-> json` round-trip + stdin `-`), `[C3B-3/4]` (`ws explain --json` Z3 witnesses + enriched `ws verify` JSON), and `[C3B-4/4]` (`telos mcp --stdio` JSON-RPC 2.0 test across `initialize`, `tools/list`, and all 11 tools + error handling).
- **Verification Gates:**
  1. Full `ctest --test-dir /home/darkfell/dev/project_telos/build --output-on-failure` -> **22/22 PASS (100%)**.
  2. Live Prisma Studio Bridge smoke check against `build/self_host/telos_stage2`.
  3. Two-stage Spec + Code review clean -> push `origin/main`.
- **Commit:** `test(self): add Milestone C3B fmt, explain, JSON, and MCP stdio regressions`
