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
    src/verify/vc_prover.cpp
    src/verify/test_engine.cpp
    src/verify/verifier.cpp
    src/verify/synth_profile.cpp
    src/verify/mutator.cpp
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

add_executable(test_telos_security tests/test_telos_security.cpp)
target_link_libraries(test_telos_security PRIVATE telos_verify)
target_compile_options(test_telos_security PRIVATE -Wall -Wextra)
add_test(NAME test_telos_security COMMAND test_telos_security)

add_executable(test_telos_concurrency tests/test_telos_concurrency.cpp)
target_link_libraries(test_telos_concurrency PRIVATE telos_verify)
target_compile_options(test_telos_concurrency PRIVATE -Wall -Wextra)
add_test(NAME test_telos_concurrency COMMAND test_telos_concurrency)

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

# Persistent l3kvg workspace engine (ZERO LLVM, ZERO Clang!)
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

if(DEFINED ENV{L3KVG_ROOT})
    set(DEFAULT_L3KVG_ROOT "$ENV{L3KVG_ROOT}")
elseif(EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/../l3kvg")
    set(DEFAULT_L3KVG_ROOT "${CMAKE_CURRENT_SOURCE_DIR}/../l3kvg")
else()
    set(DEFAULT_L3KVG_ROOT "")
endif()
set(L3KVG_ROOT "${DEFAULT_L3KVG_ROOT}" CACHE PATH "Path to L3KVG installation/repository")

if(EXISTS "${L3KVG_ROOT}/include/L3KVG/Engine.hpp"
   AND EXISTS "${L3KVG_ROOT}/build/libl3kvg_engine.a"
   AND EXISTS "${L3KVG_ROOT}/build/L3KV/libl3kv_engine.a")
    message(STATUS "Telos found native L3KVG at ${L3KVG_ROOT}")
    target_compile_definitions(telos_workspace PRIVATE TELOS_HAS_L3KVG=1)
    target_include_directories(telos_workspace SYSTEM PRIVATE
        "${L3KVG_ROOT}/include"
        "${L3KVG_ROOT}/../L3KV/src"
        "${L3KVG_ROOT}/build/_deps/concurrentqueue-src"
        "${L3KVG_ROOT}/../L3KV/lib/concurrentqueue"
        "${L3KVG_ROOT}/../lib/liblite3client/external"
        "${L3KVG_ROOT}/build/_deps/citor-src/single_include"
        "${L3KVG_ROOT}/build/_deps/citor-src/include"
    )
    if(EXISTS "${L3KVG_ROOT}/../lib/boost_1_89_0")
        target_include_directories(telos_workspace SYSTEM PRIVATE "${L3KVG_ROOT}/../lib/boost_1_89_0")
    endif()
    if(EXISTS "${L3KVG_ROOT}/../lib/lite3-cpp/include")
        target_include_directories(telos_workspace SYSTEM PRIVATE
            "${L3KVG_ROOT}/../lib/lite3-cpp/include"
            "${L3KVG_ROOT}/../lib/lite3-cpp/include/utils"
        )
    endif()
    if(EXISTS "${L3KVG_ROOT}/../libconveyor/include")
        target_include_directories(telos_workspace SYSTEM PRIVATE "${L3KVG_ROOT}/../libconveyor/include")
    endif()
    if(EXISTS "${L3KVG_ROOT}/../yyjson/src")
        target_include_directories(telos_workspace SYSTEM PRIVATE "${L3KVG_ROOT}/../yyjson/src")
    endif()
    if(EXISTS "${L3KVG_ROOT}/build/_deps/cppzmq-src")
        target_include_directories(telos_workspace SYSTEM PRIVATE "${L3KVG_ROOT}/build/_deps/cppzmq-src")
    elseif(EXISTS "${L3KVG_ROOT}/../L3KV/build/_deps/cppzmq-src")
        target_include_directories(telos_workspace SYSTEM PRIVATE "${L3KVG_ROOT}/../L3KV/build/_deps/cppzmq-src")
    endif()
    if(EXISTS "${L3KVG_ROOT}/build/_deps/xxhash-src")
        target_include_directories(telos_workspace SYSTEM PRIVATE "${L3KVG_ROOT}/build/_deps/xxhash-src")
    elseif(EXISTS "${L3KVG_ROOT}/../L3KV/build/_deps/xxhash-src")
        target_include_directories(telos_workspace SYSTEM PRIVATE "${L3KVG_ROOT}/../L3KV/build/_deps/xxhash-src")
    endif()
    if(EXISTS "${L3KVG_ROOT}/build/_deps/zstd-src/lib")
        target_include_directories(telos_workspace SYSTEM PRIVATE "${L3KVG_ROOT}/build/_deps/zstd-src/lib")
    elseif(EXISTS "${L3KVG_ROOT}/../L3KV/build/_deps/zstd-src/lib")
        target_include_directories(telos_workspace SYSTEM PRIVATE "${L3KVG_ROOT}/../L3KV/build/_deps/zstd-src/lib")
    endif()

    if(EXISTS "${L3KVG_ROOT}/build/L3KV/libconveyor/libconveyor.a")
        set(L3KVG_CONVEYOR_LIB "${L3KVG_ROOT}/build/L3KV/libconveyor/libconveyor.a")
    elseif(EXISTS "${L3KVG_ROOT}/../libconveyor/build/libconveyor.a")
        set(L3KVG_CONVEYOR_LIB "${L3KVG_ROOT}/../libconveyor/build/libconveyor.a")
    endif()

    if(EXISTS "${L3KVG_ROOT}/build/_deps/xxhash-build/libxxhash.a")
        set(L3KVG_XXHASH_LIB "${L3KVG_ROOT}/build/_deps/xxhash-build/libxxhash.a")
    elseif(EXISTS "${L3KVG_ROOT}/../L3KV/build/_deps/xxhash-build/libxxhash.a")
        set(L3KVG_XXHASH_LIB "${L3KVG_ROOT}/../L3KV/build/_deps/xxhash-build/libxxhash.a")
    endif()

    if(EXISTS "${L3KVG_ROOT}/build/_deps/zstd-build/lib/libzstd.a")
        set(L3KVG_ZSTD_LIB "${L3KVG_ROOT}/build/_deps/zstd-build/lib/libzstd.a")
    elseif(EXISTS "${L3KVG_ROOT}/../L3KV/build/_deps/zstd-build/lib/libzstd.a")
        set(L3KVG_ZSTD_LIB "${L3KVG_ROOT}/../L3KV/build/_deps/zstd-build/lib/libzstd.a")
    endif()

    if(EXISTS "${L3KVG_ROOT}/build/L3KV/liblite3client/liblite3client.a")
        set(L3KVG_LITE3CLIENT_LIB "${L3KVG_ROOT}/build/L3KV/liblite3client/liblite3client.a")
    endif()

    target_link_libraries(telos_workspace PRIVATE
        "${L3KVG_ROOT}/build/libl3kvg_engine.a"
        "${L3KVG_ROOT}/build/L3KV/libl3kv_engine.a"
        dendron_lens_lite3
        dendron_active_lite3
        dendron_synth
        lite3-cpp
        ${L3KVG_CONVEYOR_LIB}
        ${L3KVG_XXHASH_LIB}
        ${L3KVG_ZSTD_LIB}
        ${L3KVG_LITE3CLIENT_LIB}
        zmq
        Threads::Threads
    )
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
