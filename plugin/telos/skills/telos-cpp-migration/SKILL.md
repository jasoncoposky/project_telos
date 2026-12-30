---
name: telos-cpp-migration
description: End-to-end strangler-fig migration of legacy C++ codebases into Z3-verified Telos IR v10 workspaces using project_insight analysis, TelosMacros.cmake, and live differential C++ oracle verification.
---

# Telos C++ Strangler-Fig Migration

Use this skill whenever migrating legacy C or C++ subsystems into a verified multi-module Telos IR v10 workspace while keeping 100% of the legacy C++ test suite green as a live differential equivalence oracle.

## Phase 1: Worktree Isolation & Workspace Bootstrap
1. **Isolate migration work on a dedicated branch worktree** so the legacy `main` checkout remains untouched:
   ```bash
   git worktree add ../<repo>-telos -b telos
   ```
2. **Initialize the Telos workspace** inside the worktree:
   ```bash
   telos ws init --dir telos --name <lib>_telos
   ```
3. Confirm `.telos_ws/` is listed in `.gitignore` and never tracked by Git.

## Phase 2: `project_insight` Indexing & Bottom-Up Wave Planning
1. **Ingest the C++ codebase**: call `insight_ingest_codebase` to populate the coupled CFG + DFG + Ownership + Contract graph.
2. **Inspect layouts, call graphs, and concurrency**: use `insight_query_graph`, `insight_mine_class_contract`, `insight_infer_ownership`, and `insight_analyze_concurrency` to capture exact C/C++ struct layouts, lock hierarchies, and leaf-to-root migration waves.
   - Migrate pure/scalar/bitwise/span/bounded-loop leaves first (Wave 1).
   - Migrate stateful/concurrency/container layers next using `slice`/`mut_slice`/`vec`/`result`/`mutex`/`arc`/`atomic` (Wave 2+).
   - Isolate third-party C library boundaries behind explicit `extern` declarations.

## Phase 3: Formal Proof & Contract Verification
1. **Verify strictly**: call `telos_ws_verify` (with `no_cache: true` for final wave sign-off) and confirm `ok: true` with `diagnostics: []`.
2. **Run native tests**: call `telos_run_tests` and confirm all `(test ...)` blocks pass.
3. **Explain & audit contracts**: call `telos_explain_contracts` on migrated public functions to inspect Z3-synthesized valid and rejected witnesses and verify contract tightness.

## Phase 4: `TelosMacros.cmake` & Live Differential C++ Oracle
1. **Wire incremental CMake/Ninja builds with `TelosMacros.cmake`**:
   ```cmake
   include("/path/to/project_telos/cmake/TelosMacros.cmake")
   telos_add_library(<lib>_telos WORKSPACE ${CMAKE_CURRENT_SOURCE_DIR}/telos OPT O2)
   target_link_libraries(<legacy_target> PRIVATE <lib>_telos)
   ```
   Verify that `--depfile` makes a second `ninja -n` invocation report `ninja: no work to do.`.
2. **Run the dual verification oracle**:
   - Build and pass **100% of the existing C++ test suite** against the verified Telos static archive.
   - Add and pass a dedicated **differential equivalence suite** comparing legacy vs. Telos outputs bit-for-bit across empty/boundary inputs, high-bit `0x80..0xFF` bytes, hash collisions, multi-level structures, IEEE-754 special values (`-0.0`/`NaN`/`Inf`), and systematically truncated/malformed buffers.
