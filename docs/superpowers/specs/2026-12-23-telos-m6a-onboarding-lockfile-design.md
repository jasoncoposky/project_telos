# Project Telos — Milestone 6a (`v0.5.3`) Design Specification
**2-Step Fresh-Clone Onboarding, `telos.lock`, Cross-Workspace Dependencies & `CMakePresets.json`**

- **Date:** 2026-12-23
- **Status:** Approved (autonomous post-M5b Track 3)
- **Target Repositories:**
  - `/home/darkfell/dev/project_telos` (`main`, bump `0.5.2` → `0.5.3`)
  - `/home/darkfell/dev/lib/lite3-cpp` (`main`, Morphe 2-step onboarding + `yyjson` `FetchContent` fallback)

---

## 1. Objectives

1. **Cross-Workspace Dependencies & `telos.lock` (`project_telos` `v0.5.3`)**:
   - Allow any `telos.workspace.json` to declare `"dependencies": [{"name": "<dep>", "path": "<relative_or_abs_dir>", "git": "<optional_url>", "rev": "<optional_sha>"}]`.
   - Resolve dependency modules into `TelosWorkspace` with cycle detection, path-escape/security validation, and deterministic topological verification + compilation + `--depfile` propagation!
   - Add **`telos ws lock [--dir <path>] [--check]`** and MCP tool #17 **`telos_ws_lock`** to atomically write or verify `telos.lock` (`schema_version: 1`, sorted dependency entries with `name`, `path`, optional `git`/`rev`, `modules`, and deterministic `interface_sha256`!).
2. **≤ 2-Step Fresh-Clone Onboarding (`project_telos` & `Morphe` / `lite3-cpp`)**:
   - Add `CMakePresets.json` and executable `./bootstrap.sh` to BOTH `project_telos` and `lib/lite3-cpp`.
   - Add automatic `FetchContent` fallback for `yyjson` in `lib/lite3-cpp/CMakeLists.txt` when local `../../yyjson/src/yyjson.c` is absent (so cloning `lite3-cpp` standalone + running `./bootstrap.sh` works in **2 steps flat** with zero manual sibling clones!).
   - Verify fresh standalone builds via temporary directory clone tests!
