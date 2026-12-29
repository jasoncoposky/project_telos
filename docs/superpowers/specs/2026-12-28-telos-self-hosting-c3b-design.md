# Project Telos Self-Hosting — Milestone C3B Design Specification
## Prisma Studio Bridge Compatibility (`telos fmt`, Enriched `ws verify`, `ws explain`) & Core 11-Tool Pure-Telos MCP Server

**Date:** 2026-12-28
**Status:** Approved
**Target Workspace:** `project_telos/self/` (Zero edits to C++20 `src/` or `include/`)
**Prerequisites:** Milestone C3A (`ddd52dd`) — 28 pure-Telos modules (`< 84.3 KB`), MorpheKV-format CRC32 WAL store & 663x–732x warm Z3/object cache, `ws init/status/sync/lock`, 22/22 CTests, 6/6 ecosystem repos passing 100%.

---

## 1. Goal & Scope

Milestone C3B delivers full drop-in compatibility for **Project Prisma Studio Bridge** (`project_prisma/server/studio-bridge.mjs`) and **MCP agent clients** on pure Z3-verified `ir_version 10` Telos (`telos_stage2`), clearing the last functional prerequisite before **Milestone C3C** (eliminating `telos_host_shim.c`, cold-clone bootstrap, promoting pure-Telos to primary `main`, and archiving C++20 on branch `cpp`).

### Non-Negotiable Constraints
1. **Zero C++20 Compiler Edits:** Never modify `project_telos/src/` or `project_telos/include/`.
2. **Module Size Cap:** Every module under `self/modules/*.telos` stays strictly `< 85,000` bytes (`wc -c`).
3. **Fail-Closed Verification & Safe Parsing:** JSON parsing enforces strict RFC 8259 syntax and bounded nesting depth (`<= 64`); MCP & CLI verification tools never emit code or report `ok: true` when any parse/type/borrow/CT/VC error occurs.
4. **Backward-Compatible CLI JSON:** Existing `ws verify` / `ws build` keys (`ok`, `vc_checks_passed`, `loops_proved`, `slice_bounds_proved`, `proof_cache_hits`, `proof_cache_misses`, `obj_cache_hit`) remain intact while enriching `ws verify` with Prisma-expected fields (`ordered_module_names`, `report`, `diagnostics`).
5. **Fixed-Point Determinism:** `stage2.ll == stage3.ll` and `stage2.o == stage3.o` remain bit-for-bit identical under `--no-cache`.

---

## 2. Architecture & Acyclic Module Graph

Two small stdin helpers are added to `self/shim/telos_host_shim.c` (scheduled for complete elimination into pure-Telos `extern` bindings in Milestone C3C), and 5 focused pure-Telos modules are added to `self/telos.workspace.json` (total: 33 modules, all `< 85 KB`):

```mermaid
flowchart TD
    SHIM["telos_host_shim.c (+2 stdin helpers)<br/>read_stdin · read_line_stdin"]
    M_BUF["telos_sh_buf"]
    M_JSON["NEW: telos_sh_json<br/>RFC 8259 Arena JSON Parser & Writer"]
    M_FMTJ["NEW: telos_sh_fmt_json<br/>Telos IR <-> Stage-0 JSON IR Codec"]
    M_FMTS["NEW: telos_sh_fmt_sexpr<br/>Canonical S-expr Formatter + run_fmt"]
    M_EXPL["NEW: telos_sh_explain<br/>Contract Explainer + Z3 Witnesses"]
    M_MCP["NEW: telos_sh_mcp<br/>JSON-RPC 2.0 Stdio MCP Server (11 Tools)"]
    M_MAIN["telos_sh_main<br/>fmt · explain · ws explain · mcp --stdio"]

    SHIM --> M_MAIN
    M_BUF --> M_JSON
    M_JSON --> M_FMTJ
    M_FMTJ --> M_FMTS
    M_FMTS --> M_EXPL
    M_JSON --> M_EXPL
    M_FMTS --> M_MCP
    M_EXPL --> M_MCP
    M_JSON --> M_MCP
    M_MCP --> M_MAIN
```

### 2.1 Minimal Stdin Host Shim Helpers (`self/shim/telos_host_shim.c` & `telos_sh_shim.telos`)
1. `int64_t telos_sh_read_stdin_chunk(void* out_ptr, int64_t out_cap)`: Reads up to `out_cap` bytes from `stdin` (`fread` / `read(STDIN_FILENO, ...)` retrying `EINTR`), returning bytes read (`0` on EOF, `-1` on error). Safe wrapper `sh_read_stdin_vec(out: mut_ref (vec u8), max_bytes: i64) -> i32` loops until EOF (bounded by `max_bytes`, e.g., 16 MiB).
2. `int64_t telos_sh_read_line_stdin(void* out_ptr, int64_t out_cap)`: Reads one `\n`-terminated line from `stdin` (stripping trailing `\r\n`, returning line length `>= 0`; returns `-2` on clean EOF with 0 bytes read, `-1` on error or line exceeding `out_cap`). Safe wrapper `sh_read_line_stdin_vec(out: mut_ref (vec u8)) -> i32` returns `1` on line read, `0` on clean EOF, `-1` on error/oversize (4 MiB line cap).

---

## 3. General-Purpose Pure-Telos JSON Engine (`telos_sh_json.telos`)

- **Arena-Indexed Representation (`JsonDoc`):**
  - `pool: vec u8` (decoded string bytes)
  - `nodes: vec JsonNode` (`kind`: `0=null, 1=bool, 2=int, 3=float_str, 4=string, 5=array, 6=object`; `i64_val`; `span: StrSpan`; `first_child: i32`; `child_count: i32`)
  - `items: vec i32` (child node indices for arrays; alternating `[key_node, val_node]` pairs for objects)
- **Parser (`json_parse(src: slice u8, doc: mut_ref JsonDoc) -> i32`):**
  - Full RFC 8259 scanner: whitespace, strings with `\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r`, `\t`, `\uXXXX` (ASCII/UTF-8 encoding), integers & floating-point numbers, `true`/`false`/`null`, arrays, objects.
  - Hard nesting-depth cap (`max_depth = 64`), rejecting trailing non-whitespace tokens and malformed escapes fail-closed (returns root node index `>= 0` on success, `-1` on error).
- **Accessors & Writer:**
  - `json_obj_get(doc, obj_id, key) -> i32` (returns value node ID or `-1`)
  - `json_arr_len`, `json_arr_get`, `json_str_slice` / `json_copy_str`, `json_get_i64`, `json_get_bool`
  - `json_push_str(out, s)` (RFC 8259 string emitter), `json_push_i64`, `json_push_bool`
- **Manifest Fix:** Also exposes `json_parse_manifest(src, ws_name_out, mod_names, mod_paths, pool) -> i32` so `telos_sh_ws_cli.telos` uses real RFC 8259 parsing (resolving C3A.4's pre-existing `telos_sh_lexer.telos` extra-field manifest note!).

---

## 4. Bidirectional `telos fmt` Codec (`telos_sh_fmt_json.telos`, `telos_sh_fmt_sexpr.telos`)

### 4.1 CLI Contract
`telos fmt --input <file|-> --to json|sexpr [--out <file>]`
- Reads source from file path or `stdin` (`--input -`).
- Auto-detects input format by skipping leading whitespace: `{` -> JSON IR (`parse_module_json`), `(` or `;` -> S-expr IR (`parse_module_bytes`).
- Emits target format:
  - `--to json`: compact valid JSON matching Stage-0's exact schema (`ir_version`, `module_name`, `imports`, `structs`, `globals`, `externs`, `functions`, `tests`) — directly consumable by **Prisma Studio Bridge** (`project_prisma/server/studio-bridge.mjs` & `src/model/telos-codec.js`)!
  - `--to sexpr`: canonical, cleanly indented `ir_version 10` S-expression `.telos` text — directly parseable & verifiable by both Stage-0 and `telos_stage2`!
- Writes to `--out <file>` (or `stdout` if `--out` omitted).

### 4.2 Exact Stage-0 JSON IR Parity
- **Types:** primitives as JSON strings (`"i32"`, `"i64"`, `"u8"`, `"u16"`, `"u32"`, `"u64"`, `"f32"`, `"f64"`, `"bool"`, `"void"`, `"arena"`, `"condvar"`); compounds as JSON objects (`{"kind":"slice","elem":...}`, `{"kind":"mut_slice","elem":...}`, `{"kind":"vec","elem":...}`, `{"kind":"ref","elem":...}`, `{"kind":"mut_ref","elem":...}`, `{"kind":"stack_buf","elem":...,"len":N}`, `{"kind":"result","ok":...,"err":...}`, `{"kind":"struct","name":"..."}`, `{"kind":"handle","name":"..."}`, `{"kind":"linear_handle","name":"..."}`, `{"kind":"atomic","elem":...}`, `{"kind":"mutex","elem":...}`, `{"kind":"arc","elem":...}`, `{"kind":"thread_handle","elem":...}`, `{"kind":"fn_ptr","params":[...],"ret":...,"effects":[...]}`).
- **Declarations:** `imports` (`module_name`, `alias`), `structs` (`name`, `visibility`, `align`, `linear`, `fields`), `globals` (`id`, `name`, `c_name`, `visibility`, `export_c`, `type`, `init`), `externs` (`id`, `c_name`, `params`, `ret_type`, `effects`), `functions` (`id`, `name`, `export_c`, `visibility`, `constant_time`, `params`, `ret_type`, `effects`, `requires`, `ensures`, `body`), `tests` (`id`, `target_fn_id`, `args`, `expected_ret`, `synthesized`).
- **Statements & Expressions:** Full round-trip coverage for every `st_*` and `ex_*` node kind supported by `telos_stage2` (`let`, `assign`/`set`, `if`, `while`, `return`, `expr`, `deref_set`, `field_set`, `slice_set`, `slice_copy`, `slice_store_*`, `match`, `with_lock`, `atomic_store`, `condvar_*`, `aligned_free_bytes`, `os_errno_set`, `thread_yield`, literals, `var`, `unary`, `binary`, `call`, `call_indirect`, `fn_addr`, `field_get`, `deref`, `borrow`, `borrow_mut`, `cast`, `bitcast`, `ok`/`err`/`is_ok`/`unwrap_ok`/`unwrap_err`, `slice_*`, `buf_as_*`, `vec_*`, `arena_alloc`, `struct_init`, `atomic_*`, `mutex_new`, `arc_*`, `spawn`, `join`, OS intrinsics).

---

## 5. Human-Intent Contract Explainer (`telos_sh_explain.telos`) & Enriched `ws verify`

### 5.1 CLI Contract
- `telos explain --input <file> [--fn <name_or_id>] [--include-private] [--max-examples <N>] [--max-rejected <N>] [--json | --markdown]`
- `telos ws explain [--dir <path>] [--module <name>] [--fn <name_or_id>] [--include-private] [--with-mutations] [--max-examples <N>] [--max-rejected <N>] [--max-mutants <N>] [--json | --markdown]`
  *(Accepts `--with-mutations` and `--max-mutants` gracefully for Prisma Studio Bridge compatibility, reporting `"mutations_audited": false`, `"total_mutants": 0`, `"ambiguity_questions": []` cleanly without error.)*

### 5.2 Exact Prisma-Compatible JSON Schema
Emits exact Stage-0 `ContractExplanationReport` keys:
```json
{
  "ok": true,
  "workspace_or_module": "...",
  "error": "",
  "functions": [
    {
      "module_name": "...",
      "fn_id": "fn:...",
      "fn_name": "...",
      "signature_display": "fn foo(x: i64) -> i64",
      "is_public": true,
      "export_c": false,
      "strength": "strong|partial|unconstrained|vacuous|tautological",
      "strength_reason": "...",
      "requires_english": ["..."],
      "requires_sexpr": ["..."],
      "ensures_english": ["..."],
      "ensures_sexpr": ["..."],
      "allowed_effects": ["..."],
      "forbidden_effects": ["..."],
      "loop_summaries": ["..."],
      "security_notes": ["..."],
      "valid_examples": [{"kind":"typical","summary":"...","args":[{"name":"...","value":"..."}],"evaluated_jit":false,"observed_output":"","violated_clause":""}],
      "rejected_examples": [...],
      "mutations_audited": false,
      "total_mutants": 0,
      "killed_by_contract": 0,
      "killed_by_test": 0,
      "ambiguity_questions": []
    }
  ]
}
```
- **Real Z3 Concrete Witnesses:** For functions with scalar/slice-length parameters, emits SMT-LIB2 `QF_BV` queries to `sh_z3_check` to find:
  - Up to `max_examples` (default 5) valid witness assignments (`typical`, `zero_boundary`, `diverse`) satisfying all `requires` clauses (blocking prior models for diversity!).
  - Up to `max_rejected` (default 3) near-miss rejected inputs violating individual `requires` clauses (`near_miss_rejected`, naming `violated_clause`).
- **Strength Classification:**
  - `unconstrained` if no `ensures` declared;
  - `vacuous` if `requires` conjunction is `UNSAT` via Z3;
  - `tautological` if `ensures` does not reference `result` (or `not(ensures)` is `UNSAT` unconditionally);
  - `strong` if `ensures` constrains `result` with equality or tight bounds;
  - `partial` otherwise.

### 5.3 Enriched `ws verify` JSON Output (`telos_sh_main.telos`)
- On verified pass: emits `{"ok":true,"vc_checks_passed":V,"loops_proved":L,"slice_bounds_proved":S,"proof_cache_hits":H,"proof_cache_misses":M,"ordered_module_names":[...],"report":{"vc_checks_passed":V,"vc_checks_failed":0,"loops_proved":L,"slice_bounds_proved":S},"module_reports":{},"diagnostics":[]}`.
- On failure with `--json` (or `ws verify` error): keeps existing human diagnostic output on `stderr` (for all existing tests matching `[stage=code]`), AND prints a structured JSON object `{"ok":false,"diagnostics":[{"stage":"...","code":"...","line":L,"col":C,"message":"..."}]}` on `stdout` so **Prisma Studio Bridge** `extractJsonObject(run.stdout)` gets exact structured diagnostics!

---

## 6. Core 11-Tool Pure-Telos MCP Server (`telos_sh_mcp.telos`)

- Invoked via `telos mcp --stdio` or `telos --stdio`.
- Line-delimited JSON-RPC 2.0 over `stdin`/`stdout` (`protocolVersion: "2024-11-05"`, `serverInfo: { "name": "telos", "version": "1.0.0-self" }`).
- Supported RPC methods:
  - `initialize` -> capabilities `{ "tools": {}, "resources": {} }`
  - `notifications/initialized` -> silent no-op (no response for notifications)
  - `ping` -> `{}`
  - `resources/list` -> lists `telos://schema/ir-v10`
  - `tools/list` -> returns JSON Schema definitions for all **11 tools**
  - `tools/call` -> dispatches tool, wraps result in standard MCP `{"content":[{"type":"text","text":"<json>"}],"isError":false|true}`
- **11 Tools:**
  1. `telos_get_schema` (`format?: "sexpr"|"json"`)
  2. `telos_convert_format` (`source`, `to: "json"|"sexpr"`)
  3. `telos_verify` (`source`, `strict_overflow?: bool`, `timeout_ms?: int`)
  4. `telos_run_tests` (`dir?: string`, `source?: string`, `no_cache?: bool`)
  5. `telos_build_native` (`source`, `opt_level?: "O0"|"O2"|"O3"`, `emit_ir?: string`, `emit_obj?: string`, `emit_header?: string`, `emit_exe?: string`)
  6. `telos_ws_status` (`dir`)
  7. `telos_ws_verify` (`dir`, `no_cache?: bool`, `strict_overflow?: bool`)
  8. `telos_ws_build` (`dir`, `opt_level?: "O0"|"O2"|"O3"`, `emit_lib?: string`, `emit_obj?: string`, `emit_header?: string`, `emit_exe?: string`, `no_cache?: bool`)
  9. `telos_ws_sync` (`dir`, `rebuild?: bool`)
  10. `telos_ws_lock` (`dir`, `check?: bool`)
  11. `telos_explain_contracts` (`dir?: string`, `source?: string`, `module?: string`, `fn?: string`, `include_private?: bool`, `max_examples?: int`, `max_rejected?: int`)

---

## 7. Verification & Acceptance Criteria

1. **Zero C++20 edits:** `git diff --stat -- src include` is empty.
2. **Module size cap:** All 33 `self/modules/*.telos` strictly `< 85,000` bytes.
3. **`telos fmt` round-trip parity:** `sexpr -> json -> sexpr -> ws verify` succeeds on real modules from all 6 ecosystem repos (`project_lithos`, `project_dendron`, `project_morphekvg`, `project_morphe`, `project_morphekv`, `libconveyor`) + `telos_sh_buf.telos`!
4. **Prisma Studio Bridge live verification:** Starting a temporary instance of `project_prisma/server/studio-bridge.mjs` pointed at `--telos-bin telos_stage2` succeeds on `/api/workspace/open`, `/api/workspace/verify`, and `/api/explain`!
5. **MCP Stdio End-to-End Test:** Sending JSON-RPC 2.0 `initialize`, `tools/list` (11 tools), and all 11 `tools/call` requests (plus invalid JSON & fail-closed verification error cases) over stdin/stdout to `telos_stage2 mcp --stdio` passes 100%!
6. **3-Stage `--no-cache` Bit-for-Bit Fixed Point & Full 22/22 CTests PASS.**
