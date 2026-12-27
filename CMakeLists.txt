cmake_minimum_required(VERSION 3.25)
project(project_telos VERSION 1.0.0 LANGUAGES C CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

find_package(nlohmann_json REQUIRED)
find_package(Threads REQUIRED)

# Ecosystem dependencies (ZERO Clang!)
# Bootstrap guard: project_telos builds the `telos` binary itself, so its
# embedded lite3-cpp (via project_dendron) must build without circularly invoking `telos`.
set(LITE3CPP_USE_TELOS OFF CACHE BOOL "Build embedded lite3-cpp without circular telos dependency" FORCE)
set(DENDRON_DIR "${CMAKE_CURRENT_SOURCE_DIR}/../project_dendron" CACHE PATH "Path to project_dendron")
if(NOT TARGET dendron_core)
    add_subdirectory(${DENDRON_DIR} ${CMAKE_CURRENT_BINARY_DIR}/dendron EXCLUDE_FROM_ALL)
endif()

set(INSIGHT_DIR "${CMAKE_CURRENT_SOURCE_DIR}/../project_insight" CACHE PATH "Path to project_insight")
set(INSIGHT_ANALYSIS_ONLY ON CACHE BOOL "Build only insight_graph and insight_analysis" FORCE)
if(NOT TARGET insight_analysis)
    add_subdirectory(${INSIGHT_DIR} ${CMAKE_CURRENT_BINARY_DIR}/insight EXCLUDE_FROM_ALL)
endif()

# LLVM 18 backend only — NEVER call find_package(Clang)
find_package(LLVM 18.1 QUIET CONFIG HINTS /usr/lib/llvm-18/lib/cmake/llvm NO_DEFAULT_PATH)
if(NOT LLVM_FOUND)
    find_package(LLVM 18.1 REQUIRED CONFIG HINTS /usr/lib/llvm-18/lib/cmake/llvm)
endif()
message(STATUS "Telos found LLVM ${LLVM_PACKAGE_VERSION} in ${LLVM_DIR}")

add_library(telos_ir STATIC
    src/ir/ir.cpp
    src/ir/codec_lite3.cpp
    src/ir/codec_sexpr.cpp
    src/ir/module_index.cpp
    src/ir/monomorphize.cpp
    src/ir/typecheck.cpp
    src/ir/borrow_check.cpp
)
target_include_directories(telos_ir PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
    $<INSTALL_INTERFACE:include>
)
target_link_libraries(telos_ir PUBLIC
    dendron_synth
    lite3-cpp
    nlohmann_json::nlohmann_json
)
target_compile_options(telos_ir PRIVATE -Wall -Wextra)

enable_testing()
add_executable(test_telos_ir tests/test_telos_ir.cpp)
target_link_libraries(test_telos_ir PRIVATE telos_ir)
target_compile_options(test_telos_ir PRIVATE -Wall -Wextra)
add_test(NAME test_telos_ir COMMAND test_telos_ir)

add_executable(test_telos_borrow tests/test_telos_borrow.cpp)
target_link_libraries(test_telos_borrow PRIVATE telos_verify)
target_compile_options(test_telos_borrow PRIVATE -Wall -Wextra)
add_test(NAME test_telos_borrow COMMAND test_telos_borrow)

add_library(telos_verify STATIC
    src/verify/graph_lower.cpp
    src/verify/graph_gates.cpp
    src/verify/invariant_synth.cpp
    src/verify/vc_prover.cpp
    src/verify/test_engine.cpp
    src/verify/verifier.cpp
    src/verify/synth_profile.cpp
    src/verify/mutator.cpp
    src/verify/contract_explainer.cpp
)
target_include_directories(telos_verify SYSTEM PUBLIC
    "${INSIGHT_DIR}/include"
)
target_link_libraries(telos_verify PUBLIC
    telos_ir
    insight_graph
    insight_analysis
    dendron_synth
)
target_compile_options(telos_verify PRIVATE -Wall -Wextra)

add_executable(test_telos_verify tests/test_telos_verify.cpp)
target_link_libraries(test_telos_verify PRIVATE telos_verify)
target_compile_options(test_telos_verify PRIVATE -Wall -Wextra)
add_test(NAME test_telos_verify COMMAND test_telos_verify)

add_executable(test_telos_vc tests/test_telos_vc.cpp)
target_link_libraries(test_telos_vc PRIVATE telos_verify)
target_compile_options(test_telos_vc PRIVATE -Wall -Wextra)
add_test(NAME test_telos_vc COMMAND test_telos_vc)

add_executable(test_telos_invariant_synth tests/test_telos_invariant_synth.cpp)
target_link_libraries(test_telos_invariant_synth PRIVATE telos_verify)
target_compile_options(test_telos_invariant_synth PRIVATE -Wall -Wextra)
add_test(NAME test_telos_invariant_synth COMMAND test_telos_invariant_synth)

add_executable(test_telos_security tests/test_telos_security.cpp)
target_link_libraries(test_telos_security PRIVATE telos_verify)
target_compile_options(test_telos_security PRIVATE -Wall -Wextra)
add_test(NAME test_telos_security COMMAND test_telos_security)

add_executable(test_telos_concurrency tests/test_telos_concurrency.cpp)
target_link_libraries(test_telos_concurrency PRIVATE telos_verify)
target_compile_options(test_telos_concurrency PRIVATE -Wall -Wextra)
add_test(NAME test_telos_concurrency COMMAND test_telos_concurrency)

add_executable(test_telos_graph_gates tests/test_telos_graph_gates.cpp)
target_link_libraries(test_telos_graph_gates PRIVATE telos_verify)
target_compile_options(test_telos_graph_gates PRIVATE -Wall -Wextra)
add_test(NAME test_telos_graph_gates COMMAND test_telos_graph_gates)

add_library(telos_refactor STATIC
    src/refactor/refactor_symbols.cpp
    src/refactor/refactor_functions.cpp
    src/refactor/refactor_graph.cpp
)
target_link_libraries(telos_refactor PUBLIC telos_verify)
target_compile_options(telos_refactor PRIVATE -Wall -Wextra)

add_executable(test_telos_refactor tests/test_telos_refactor.cpp)
target_link_libraries(test_telos_refactor PRIVATE telos_refactor)
target_compile_options(test_telos_refactor PRIVATE -Wall -Wextra)
add_test(NAME test_telos_refactor COMMAND test_telos_refactor)

# Persistent MorpheKVG workspace engine (ZERO LLVM, ZERO Clang!)
add_library(telos_workspace STATIC
    src/workspace/manifest.cpp
    src/workspace/l3kvg_store.cpp
    src/workspace/workspace.cpp
)
target_link_libraries(telos_workspace PUBLIC
    telos_refactor
    telos_verify
)
target_compile_options(telos_workspace PRIVATE -Wall -Wextra)
target_compile_definitions(telos_workspace PRIVATE
    TELOS_BUNDLED_STDLIB_DIR="${CMAKE_CURRENT_SOURCE_DIR}/stdlib"
)

# Bootstrap-safe MorpheKVG toggle:
#   AUTO (default): link pre-built project_morphekvg Telos archives if present;
#                   otherwise build Stage-0 bootstrap telos (in-memory workspace store)
#                   so project_morphe / project_morphekv / project_morphekvg can be built first.
#   ON:             require pre-built project_morphekvg Telos archives.
#   OFF:            force Stage-0 bootstrap build (zero MorpheKVG dependency).
set(TELOS_ENABLE_MORPHEKVG "AUTO" CACHE STRING
    "Link persistent MorpheKVG workspace store (AUTO|ON|OFF)")
set_property(CACHE TELOS_ENABLE_MORPHEKVG PROPERTY STRINGS AUTO ON OFF)

if(DEFINED ENV{MORPHEKVG_ROOT} AND NOT "$ENV{MORPHEKVG_ROOT}" STREQUAL "")
    set(DEFAULT_MORPHEKVG_ROOT "$ENV{MORPHEKVG_ROOT}")
elseif(EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/../project_morphekvg")
    set(DEFAULT_MORPHEKVG_ROOT "${CMAKE_CURRENT_SOURCE_DIR}/../project_morphekvg")
else()
    set(DEFAULT_MORPHEKVG_ROOT "")
endif()
set(MORPHEKVG_ROOT "${DEFAULT_MORPHEKVG_ROOT}" CACHE PATH "Path to project_morphekvg repository")

if(DEFINED ENV{MORPHEKV_ROOT} AND NOT "$ENV{MORPHEKV_ROOT}" STREQUAL "")
    set(DEFAULT_MORPHEKV_ROOT "$ENV{MORPHEKV_ROOT}")
elseif(EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/../project_morphekv")
    set(DEFAULT_MORPHEKV_ROOT "${CMAKE_CURRENT_SOURCE_DIR}/../project_morphekv")
else()
    set(DEFAULT_MORPHEKV_ROOT "")
endif()
set(MORPHEKV_ROOT "${DEFAULT_MORPHEKV_ROOT}" CACHE PATH "Path to project_morphekv repository")

string(TOUPPER "${TELOS_ENABLE_MORPHEKVG}" _telos_morphekvg_mode)
if(_telos_morphekvg_mode STREQUAL "OFF" OR _telos_morphekvg_mode STREQUAL "FALSE" OR _telos_morphekvg_mode STREQUAL "0" OR _telos_morphekvg_mode STREQUAL "NO")
    message(STATUS "Telos: TELOS_ENABLE_MORPHEKVG=OFF — building Stage-0 bootstrap telos (in-memory workspace store)")
elseif(_telos_morphekvg_mode STREQUAL "ON" OR _telos_morphekvg_mode STREQUAL "TRUE" OR _telos_morphekvg_mode STREQUAL "1" OR _telos_morphekvg_mode STREQUAL "YES" OR _telos_morphekvg_mode STREQUAL "AUTO")
    set(_morphekvg_telos_dir "${MORPHEKVG_ROOT}/build/telos_out/morphekvg_telos")
    if(EXISTS "${MORPHEKVG_ROOT}/build/project_morphekv/telos_out/morphekv_telos/libmorphekv_telos.a")
        set(_morphekv_telos_dir "${MORPHEKVG_ROOT}/build/project_morphekv/telos_out/morphekv_telos")
    elseif(EXISTS "${MORPHEKV_ROOT}/build/telos_out/morphekv_telos/libmorphekv_telos.a")
        set(_morphekv_telos_dir "${MORPHEKV_ROOT}/build/telos_out/morphekv_telos")
    else()
        set(_morphekv_telos_dir "")
    endif()

    set(_morphe_xxhash_inc "")
    set(_morphe_xxhash_lib "")
    if(EXISTS "${MORPHEKVG_ROOT}/build/_deps/xxhash-src/xxhash.h"
       AND EXISTS "${MORPHEKVG_ROOT}/build/_deps/xxhash-build/libxxhash.a")
        set(_morphe_xxhash_inc "${MORPHEKVG_ROOT}/build/_deps/xxhash-src")
        set(_morphe_xxhash_lib "${MORPHEKVG_ROOT}/build/_deps/xxhash-build/libxxhash.a")
    elseif(EXISTS "${MORPHEKV_ROOT}/build/_deps/xxhash-src/xxhash.h"
           AND EXISTS "${MORPHEKV_ROOT}/build/_deps/xxhash-build/libxxhash.a")
        set(_morphe_xxhash_inc "${MORPHEKV_ROOT}/build/_deps/xxhash-src")
        set(_morphe_xxhash_lib "${MORPHEKV_ROOT}/build/_deps/xxhash-build/libxxhash.a")
    else()
        find_path(_sys_xxhash_inc NAMES xxhash.h)
        find_library(_sys_xxhash_lib NAMES xxhash)
        if(_sys_xxhash_inc AND _sys_xxhash_lib)
            set(_morphe_xxhash_inc "${_sys_xxhash_inc}")
            set(_morphe_xxhash_lib "${_sys_xxhash_lib}")
        endif()
    endif()

    if(EXISTS "${MORPHEKVG_ROOT}/include/morphekvg/engine.hpp"
       AND EXISTS "${MORPHEKV_ROOT}/include/morphekv/store.hpp"
       AND EXISTS "${_morphekvg_telos_dir}/libmorphekvg_telos.a"
       AND EXISTS "${_morphekvg_telos_dir}/morphekvg_telos.h"
       AND NOT "${_morphekv_telos_dir}" STREQUAL ""
       AND EXISTS "${_morphekv_telos_dir}/libmorphekv_telos.a"
       AND EXISTS "${_morphekv_telos_dir}/morphekv_telos.h"
       AND NOT "${_morphe_xxhash_inc}" STREQUAL ""
       AND NOT "${_morphe_xxhash_lib}" STREQUAL "")
        find_package(PkgConfig REQUIRED)
        pkg_check_modules(TELOS_ZSTD REQUIRED IMPORTED_TARGET libzstd)
        pkg_check_modules(TELOS_ZMQ REQUIRED IMPORTED_TARGET libzmq)

        message(STATUS "Telos found native MorpheKVG at ${MORPHEKVG_ROOT}")
        target_compile_definitions(telos_workspace PRIVATE
            TELOS_HAS_L3KVG=1
            TELOS_HAS_MORPHEKVG=1
        )
        target_include_directories(telos_workspace SYSTEM PRIVATE
            "${MORPHEKVG_ROOT}/include"
            "${MORPHEKV_ROOT}/include"
            "${_morphekvg_telos_dir}"
            "${_morphekv_telos_dir}"
            "${_morphe_xxhash_inc}"
        )
        target_link_libraries(telos_workspace PRIVATE
            "${_morphekvg_telos_dir}/libmorphekvg_telos.a"
            "${_morphekv_telos_dir}/libmorphekv_telos.a"
            dendron_lens_lite3
            dendron_active_lite3
            dendron_synth
            lite3-cpp
            "${_morphe_xxhash_lib}"
            PkgConfig::TELOS_ZSTD
            PkgConfig::TELOS_ZMQ
            Threads::Threads
        )
    elseif(_telos_morphekvg_mode STREQUAL "AUTO")
        message(STATUS "Telos: pre-built MorpheKVG Telos archives not found in '${MORPHEKVG_ROOT}/build' — building Stage-0 bootstrap telos (in-memory workspace store). Build project_morphekvg and reconfigure project_telos for persistent MorpheKVG storage.")
    else()
        message(FATAL_ERROR
            "TELOS_ENABLE_MORPHEKVG=ON requires pre-built project_morphekvg Telos archives under '${MORPHEKVG_ROOT}/build'. "
            "On a cold machine, bootstrap first with -DTELOS_ENABLE_MORPHEKVG=OFF, build project_morphekvg, then reconfigure project_telos.")
    endif()
else()
    message(FATAL_ERROR "Invalid TELOS_ENABLE_MORPHEKVG='${TELOS_ENABLE_MORPHEKVG}'; expected AUTO, ON, or OFF.")
endif()

add_executable(test_telos_workspace tests/test_telos_workspace.cpp)
target_link_libraries(test_telos_workspace PRIVATE telos_workspace)
target_compile_options(test_telos_workspace PRIVATE -Wall -Wextra)
add_test(NAME test_telos_workspace COMMAND test_telos_workspace)

separate_arguments(TELOS_LLVM_DEFINITIONS NATIVE_COMMAND "${LLVM_DEFINITIONS}")
if(TARGET LLVM)
    set(TELOS_LLVM_LIBS LLVM)
else()
    llvm_map_components_to_libnames(TELOS_LLVM_LIBS
        core
        support
        passes
        target
        all-targets
        native
        nativecodegen
        orcjit
        executionengine
        mc
        object
        targetparser
        irreader
        linker
    )
endif()

add_library(telos_llvm STATIC
    src/codegen/llvm_abi.cpp
    src/codegen/llvm_lower.cpp
    src/codegen/llvm_driver.cpp
    src/codegen/c_header_emitter.cpp
)
target_include_directories(telos_llvm SYSTEM PRIVATE ${LLVM_INCLUDE_DIRS})
target_compile_definitions(telos_llvm PRIVATE ${TELOS_LLVM_DEFINITIONS})
target_link_libraries(telos_llvm PUBLIC telos_verify Threads::Threads PRIVATE ${TELOS_LLVM_LIBS})
target_compile_options(telos_llvm PRIVATE -Wall -Wextra)

add_executable(test_telos_llvm tests/test_telos_llvm.cpp)
target_link_libraries(test_telos_llvm PRIVATE telos_llvm)
target_compile_options(test_telos_llvm PRIVATE -Wall -Wextra)
add_test(NAME test_telos_llvm COMMAND test_telos_llvm)

add_executable(test_telos_memory tests/test_telos_memory.cpp)
target_link_libraries(test_telos_memory PRIVATE telos_llvm)
target_compile_options(test_telos_memory PRIVATE -Wall -Wextra)
add_test(NAME test_telos_memory COMMAND test_telos_memory)

add_executable(test_telos_threads tests/test_telos_threads.cpp)
target_link_libraries(test_telos_threads PRIVATE telos_llvm Threads::Threads)
target_compile_options(test_telos_threads PRIVATE -Wall -Wextra)
add_test(NAME test_telos_threads COMMAND test_telos_threads)

add_executable(test_telos_m9_runtime tests/test_telos_m9_runtime.cpp)
target_link_libraries(test_telos_m9_runtime PRIVATE telos_llvm Threads::Threads)
target_compile_options(test_telos_m9_runtime PRIVATE -Wall -Wextra)
add_test(NAME test_telos_m9_runtime COMMAND test_telos_m9_runtime)

add_executable(test_telos_m10_runtime tests/test_telos_m10_runtime.cpp)
target_link_libraries(test_telos_m10_runtime PRIVATE telos_llvm Threads::Threads)
target_compile_options(test_telos_m10_runtime PRIVATE -Wall -Wextra)
add_test(NAME test_telos_m10_runtime COMMAND test_telos_m10_runtime)

add_executable(test_telos_m11_runtime tests/test_telos_m11_runtime.cpp)
target_link_libraries(test_telos_m11_runtime PRIVATE telos_llvm Threads::Threads)
target_compile_options(test_telos_m11_runtime PRIVATE -Wall -Wextra)
target_compile_definitions(test_telos_m11_runtime PRIVATE
    TELOS_STDLIB_DIR="${CMAKE_CURRENT_SOURCE_DIR}/stdlib"
)
add_test(NAME test_telos_m11_runtime COMMAND test_telos_m11_runtime)

add_executable(test_telos_tests tests/test_telos_tests.cpp)
target_link_libraries(test_telos_tests PRIVATE telos_llvm)
target_compile_options(test_telos_tests PRIVATE -Wall -Wextra)
add_test(NAME test_telos_tests COMMAND test_telos_tests)

add_executable(test_telos_mutation tests/test_telos_mutation.cpp)
target_link_libraries(test_telos_mutation PRIVATE telos_llvm)
target_compile_options(test_telos_mutation PRIVATE -Wall -Wextra)
add_test(NAME test_telos_mutation COMMAND test_telos_mutation)

add_executable(test_telos_explain tests/test_telos_explain.cpp)
target_link_libraries(test_telos_explain PRIVATE telos_llvm)
target_compile_options(test_telos_explain PRIVATE -Wall -Wextra)
add_test(NAME test_telos_explain COMMAND test_telos_explain)

add_executable(telos
    src/cli/main.cpp
    src/cli/cli_common.cpp
    src/cli/cli_commands.cpp
    src/cli/cli_workspace.cpp
    src/cli/mcp_server.cpp
)
target_link_libraries(telos PRIVATE telos_llvm telos_workspace Threads::Threads)
target_compile_options(telos PRIVATE -Wall -Wextra)

add_executable(test_telos_e2e tests/test_telos_e2e.cpp)
target_link_libraries(test_telos_e2e PRIVATE telos_llvm)
target_compile_options(test_telos_e2e PRIVATE -Wall -Wextra)
target_compile_definitions(test_telos_e2e PRIVATE
    TELOS_CLI_PATH="$<TARGET_FILE:telos>"
    TELOS_SOURCE_DIR="${CMAKE_CURRENT_SOURCE_DIR}"
)
add_dependencies(test_telos_e2e telos)
add_test(NAME test_telos_e2e COMMAND test_telos_e2e)

add_executable(test_telos_m12_ga tests/test_telos_m12_ga.cpp)
target_link_libraries(test_telos_m12_ga PRIVATE telos_llvm telos_workspace Threads::Threads dl)
target_compile_options(test_telos_m12_ga PRIVATE -Wall -Wextra)
target_compile_definitions(test_telos_m12_ga PRIVATE
    TELOS_CLI_PATH="$<TARGET_FILE:telos>"
    TELOS_SOURCE_DIR="${CMAKE_CURRENT_SOURCE_DIR}"
)
add_dependencies(test_telos_m12_ga telos)
add_test(NAME test_telos_m12_ga COMMAND test_telos_m12_ga)

install(TARGETS telos RUNTIME DESTINATION bin)
install(DIRECTORY stdlib/ DESTINATION share/telos/stdlib)
install(FILES cmake/TelosConfig.cmake DESTINATION lib/cmake/Telos)

option(TELOS_BUILD_BENCHMARKS "Build optional Telos vs Clang-18 performance shootout (requires clang++)" OFF)
if(TELOS_BUILD_BENCHMARKS)
    find_program(TELOS_BENCH_CLANGXX NAMES clang++-18 clang++ REQUIRED)
    set(TELOS_BENCH_OUT_DIR "${CMAKE_CURRENT_BINARY_DIR}/benchmarks")
    file(MAKE_DIRECTORY "${TELOS_BENCH_OUT_DIR}")

    set(TELOS_BENCH_OBJ "${TELOS_BENCH_OUT_DIR}/telos_kernels.o")
    set(TELOS_BENCH_HDR "${TELOS_BENCH_OUT_DIR}/telos_kernels.h")
    set(TELOS_BENCH_LL  "${TELOS_BENCH_OUT_DIR}/telos_kernels.ll")
    set(CPP_BENCH_OBJ   "${TELOS_BENCH_OUT_DIR}/cpp_kernels.o")

    add_custom_command(
        OUTPUT "${TELOS_BENCH_OBJ}" "${TELOS_BENCH_HDR}" "${TELOS_BENCH_LL}"
        COMMAND $<TARGET_FILE:telos> build
            --input "${CMAKE_CURRENT_SOURCE_DIR}/benchmarks/telos_kernels.telos"
            --emit-obj "${TELOS_BENCH_OBJ}"
            --emit-header "${TELOS_BENCH_HDR}"
            --emit-ir "${TELOS_BENCH_LL}"
            -O3 --cpu native --allow-unkeyed
        DEPENDS telos "${CMAKE_CURRENT_SOURCE_DIR}/benchmarks/telos_kernels.telos"
        COMMENT "Compiling Z3-verified Telos benchmark kernels (-O3 --cpu native)"
    )

    add_custom_command(
        OUTPUT "${CPP_BENCH_OBJ}"
        COMMAND "${TELOS_BENCH_CLANGXX}" -std=c++20 -O3 -march=native -c
            "${CMAKE_CURRENT_SOURCE_DIR}/benchmarks/cpp_kernels.cpp"
            -o "${CPP_BENCH_OBJ}"
        DEPENDS "${CMAKE_CURRENT_SOURCE_DIR}/benchmarks/cpp_kernels.cpp"
        COMMENT "Compiling Clang-18 C++ benchmark kernels (-O3 -march=native)"
    )

    add_executable(bench_telos_vs_clang
        benchmarks/bench_telos_vs_clang.cpp
        "${TELOS_BENCH_OBJ}"
        "${CPP_BENCH_OBJ}"
        "${TELOS_BENCH_HDR}"
    )
    target_include_directories(bench_telos_vs_clang PRIVATE "${TELOS_BENCH_OUT_DIR}")
    target_compile_options(bench_telos_vs_clang PRIVATE -O3 -march=native -Wall -Wextra)
endif()

option(TELOS_BUILD_SELF_HOST "Build and verify 3-stage self-hosting Telos compiler (project_telos/self)" OFF)
if(TELOS_BUILD_SELF_HOST)
    add_test(NAME test_telos_self_host
        COMMAND "${CMAKE_CURRENT_SOURCE_DIR}/tests/test_telos_self_host.sh"
                "$<TARGET_FILE:telos>"
                "${CMAKE_CURRENT_SOURCE_DIR}/self"
                "${CMAKE_CURRENT_BINARY_DIR}/self_host"
    )
endif()
