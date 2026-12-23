---
name: telos-cpp-migration
description: End-to-end strangler-fig migration of legacy C++ codebases into Z3-verified TelosIR v0.5 workspaces using project_insight ABI/planner/lifter/shim MCP tools, LegacyOrigin provenance, TelosMacros.cmake, and live differential C++ oracle verification.
---

# Telos C++ Strangler-Fig Migration

Use this skill whenever migrating legacy C or C++ subsystems into a verified multi-module `TelosIR` v0.5 workspace while keeping 100% of the legacy C++ test suite green as a live differential equivalence oracle.

## Phase 1: Worktree Isolation & Workspace Bootstrap
1. **Isolate migration work on a dedicated `telos` branch worktree** so the legacy `main` checkout remains untouched:
   ```bash
   git worktree add ../<repo>-telos -b telos
   ```
2. **Initialize the Telos workspace** inside the worktree:
   ```bash
   telos ws init --dir telos --name <lib>_telos --format sexpr
   ```
3. Confirm `.telos_ws/` is listed in `.gitignore` and never tracked by Git.

## Phase 2: `project_insight` Indexing, ABI Layout & Wave Planning
1. **Ingest the C++ codebase**: call `insight_ingest_codebase` to populate the coupled CFG + DFG + Ownership + Contract `InsightGraph`.
2. **Extract exact C/C++ ABI layouts**: call `insight_extract_abi_layout` on packed/wire structs and unions to capture Clang `ASTContext::getASTRecordLayout` sizes, alignments, packing, and exact parent-relative field byte offsets. Never guess struct padding or union offsets by hand.
3. **Plan bottom-up migration waves**: call `insight_plan_migration_order` (optionally scoped by `namespace_filter`) to compute Tarjan SCC topological waves with `ModRefClusterer` cohesion groups, `SDGSlicer` caller blast radii, and liftability classes:
   - **`auto_liftable`**: pure/scalar/bitwise/span/bounded-loop leaves — migrate first (Wave 1).
   - **`agent_guided`**: STL containers, exceptions, raw pointer arithmetic, or mutable state — migrate after leaves using `slice<u8>`/`mut_slice<u8>`/`result<T, i32>` (Wave 2+).
   - **`ffi_boundary`**: third-party C library boundaries (`yyjson_*`, allocators, OS syscalls) — isolate behind explicit `extern` declarations.

## Phase 3: Hybrid Lifting & `LegacyOrigin` Provenance
1. **Mechanically lift wave targets**: call `insight_lift_to_telos_ir` for the wave's symbols to obtain canonical `TelosIR` v0.5 skeletons with folded `constexpr` constants, candidate `requires` guards, structured `lift_notes[]` for unsupported C++ idioms, and exact **`LegacyOrigin { repo, usr, legacy_symbol }`** provenance metadata (following the Option A convention emitted by `insight_lift_to_telos_ir`: `repo = "<file>:<line>"`, `usr = "sha256:<64-hex>"`, `legacy_symbol = "<qualified_cpp_symbol>"`).
2. **Refine contracts & bodies transactionally**:
   - Address every `lift_notes[]` item (e.g., translating `std::vector` + `throw` to caller-provided `mut_slice<u8>` + `result<T, i32>`, preserving C++ signed-`char` sign-extension on hashes, and replacing unaligned `reinterpret_cast` reads with Z3-bounds-proved little-endian byte loads).
   - **Preserve `LegacyOrigin`** on every migrated `FuncDecl` so full traceability back to the legacy C++ source span and SHA-256 is maintained.
   - Commit modules atomically via `telos_ws_patch` (using `dry_run: true` first to inspect `WorkspaceBlastRadius`).

## Phase 4: Formal Proof & Completeness Gate
1. **Verify strictly with zero relaxed flags**: call `telos_ws_verify` with all strictness flags at their default `true` values (`strict_taint`, `strict_typestate`, `strict_concurrency`, `strict_dead_branches`, `strict_dead_code`, `strict_tautological_ensures`). Confirm `ok: true` and `0` diagnostics.
2. **Path-complete tests & JIT smoke**: call `telos_ws_build` with `run_tests: true` and `require_path_complete: true` (and `telos_ws_run` for pure-Telos entrypoints). Synthesize any missing branch tests with `telos_synth_tests`.
3. **Zero-`SpecAmbiguity` tightness gate**: run `telos_mutate_audit` with `fail_on_ambiguity: true` on migrated public functions; strengthen `ensures` contracts or add distinguishing tests until `survived_ambiguities == 0`.

## Phase 5: Strangler-Fig Shims, `TelosMacros.cmake` & Live Differential C++ Oracle
1. **Generate C++20 forwarding shims**: call `insight_emit_strangler_shim` to produce `#ifdef <GUARD_MACRO>` shims translating `std::string_view`, `std::span`, `std::optional`, and `std::bit_cast<double>` onto Telos's generated C11/C++20 `.h` + `.a`.
   - Inside `constexpr` C++ helpers (such as compile-time hash literals), guard runtime dispatch with `if (!std::is_constant_evaluated())` so `consteval` callers continue compiling while runtime calls execute verified Telos machine code.
   - Preserve legacy C++ implementations under a `<ns>::legacy::*` namespace for side-by-side differential testing and `USE_TELOS=OFF` fallback.
2. **Wire incremental CMake/Ninja builds with `TelosMacros.cmake`**:
   ```cmake
   include("/path/to/project_telos/cmake/TelosMacros.cmake")
   telos_add_library(<lib>_telos WORKSPACE ${CMAKE_CURRENT_SOURCE_DIR}/telos OPT O2)
   target_link_libraries(<legacy_target> PRIVATE <lib>_telos)
   ```
   Verify that `--depfile` makes a second `ninja -n` invocation report `ninja: no work to do.`.
3. **Run the dual verification oracle**:
   - Build and pass **100% of the existing legacy C++ test suite** with BOTH `-D<USE_TELOS>=ON` and `-D<USE_TELOS>=OFF`.
   - Add and pass a dedicated **differential equivalence suite** comparing `legacy::*` vs. `*_telos_*` bit-for-bit across empty/boundary inputs, high-bit `0x80..0xFF` bytes, hash collisions, multi-level structures, IEEE-754 special values (`-0.0`/`NaN`/`Inf`), and systematically truncated/malformed buffers.
