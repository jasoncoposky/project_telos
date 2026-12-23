# Project Telos — Milestone 6 (`v0.6.0`) Design Specification
**Zero-Overhead Monomorphized Generics (`ir_version 6`) & Head-to-Head Telos vs. Clang C++ Performance Shootout**

- **Date:** 2026-12-23
- **Status:** Approved (autonomous post-M5b Track 4)
- **Target Repositories:**
  - `/home/darkfell/dev/project_telos` (`main`, bump `0.5.3` → `0.6.0`, `ir_version` `1..6`)
  - `/home/darkfell/dev/lib/lite3-cpp` (read-only benchmark run comparing `LITE3CPP_USE_TELOS=ON` vs `OFF`)

---

## 1. Monomorphized Generics (`ir_version 6`, backward-compatible with `ir_version 1..5`)

### 1.1 IR Extensions (`include/telos/ir.hpp`)
- `TypeKind::TypeParam` (`name: std::string`, e.g. `(type_param T)`)
- `TypeKind::TypeApp` (`name: std::string`, `type_args: std::vector<TelosType>`, e.g. `(type_app Pair i64 u32)`)
- `StructDecl::type_params` (`std::vector<std::string>`, optional, omitted when empty)
- `FuncDecl::type_params` (`std::vector<std::string>`, optional, omitted when empty)
- `Expr::Call::type_args` (`std::vector<TelosType>`, optional, omitted when empty)
- `Expr::StructInit::type_args` (`std::vector<TelosType>`, optional, omitted when empty)
- `kMaxIrVersion = 6`, `kTelosVersion = "0.6.0"`. Existing `ir_version 1..5` modules remain 100% valid with zero changes!

### 1.2 S-expr & JSON/Lite3 Codecs
- S-expr:
  - `(type_param T)` / `(type_app Pair i64 u32)`
  - `(struct Pair (type_params T U) (fields ...))`
  - `(fn "fn:id" name (type_params T) (params ...) (ret T) ...)`
  - `(call "fn:id" (type_args i64) arg1 arg2)`
  - `(struct_init Pair (type_args i64 u32) (f1 v1) (f2 v2))`
- JSON/Lite3: exact bijective fields (`type_params`, `type_args`, `"kind": "type_param"`, `"kind": "type_app"`), schema updated in `synth_profile.cpp`.

### 1.3 Monomorphizer Pass (`include/telos/monomorphize.hpp`, `src/ir/monomorphize.cpp`)
- Runs deterministically before `TypeChecker` / `BorrowChecker` / `VCProver` / `LLVM` inside `TelosVerifier::verify(...)` and workspace verification (preserving original unmonomorphized AST in `l3kvg` / manifests while verifying & compiling the monomorphized concrete `TelosModule`!).
- **Strict Validation (Fail-Closed)**:
  - Duplicate or invalid `type_params` names → `InvalidTypeParam`.
  - `export_c: true` on a generic function (`!type_params.empty()`) → `GenericExportCNotAllowed` (C ABI has no generics; concrete wrapper functions can be `export_c: true`!).
  - Calling a generic function or constructing a generic struct with wrong `type_args.size()` → `TypeArgCountMismatch`.
  - Unbound `TypeParam` outside its declaring generic struct/fn → `UnknownTypeParam`.
  - Polymorphic recursion / excessive specialization (`depth > 16` or `instantiations > 256`) → `MonomorphizationCycle` / `MonomorphizationLimitExceeded`.
  - Substituting `TypeParam` inside `requires`, `ensures`, `invariant`, `decreases`, `params`, `ret_type`, `body`, `Stmt::Let`, `Expr::Cast`, `Expr::BitCast`, `Expr::Ok`, `Expr::Err`, `Expr::StructInit`, `Expr::Call`, and nested `TypeApp`s!
  - Deterministic injective mangling (`mangle_type` → e.g. `Pair__i64__u32`, `fn:clamp_t__i32`), removing uninstantiated generic templates so downstream `TypeChecker`, `BorrowChecker`, `VCProver`, `TestEngine`, and `LLVM` see 100% concrete zero-overhead IR!
  - Supports cross-module generic structs and generic functions imported across workspace modules! (Note: independent downstream instantiations of a generic struct `lib::Pair<i64>` in two distinct sibling modules are distinct nominal types unless `lib` itself instantiates and exports it; passing values between them fails closed with `TypeMismatch`.)

---

## 2. Head-to-Head Telos vs. Clang-18 C++ Performance Shootout

- **`benchmarks/bench_telos_vs_clang.cpp`** (built via optional CMake target `bench_telos_vs_clang` `-O3`, runnable anytime):
  - Compiles verified Telos kernels AOT at `-O3` (`--cpu native`) and compiles equivalent Clang-18 `-O3 -march=native` C++ kernels (both bounds-checked C++ `.at()` / explicit check and unchecked raw-pointer C++):
    1. `djb2_hash` (64B & 1024B keys — Z3-proved zero-bounds-check loop vs C++).
    2. `sum_slice_u8` (4096-byte slice sum — Z3-elided bounds vs checked C++ vs unchecked C++).
    3. `generic_clamp_sum<i64>` (monomorphized Telos generic vs C++ `template<typename T>` — proving 0% generic abstraction penalty!).
- **Real-World Morphe Benchmark (`lib/lite3-cpp/benchmark/benchmark.cpp`)**:
  - Measures `Morphe` (`LITE3CPP_USE_TELOS=ON`, Release `-O3`) vs `Morphe` (`LITE3CPP_USE_TELOS=OFF`, Release `-O3`) head-to-head on identical hardware!
- Results recorded in `docs/benchmarks/2026-12-23-telos-v0.6.0-perf-shootout.md` and summarized in `README.md`.
