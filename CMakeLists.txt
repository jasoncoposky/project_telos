cmake_minimum_required(VERSION 3.25)
project(project_telos VERSION 0.4.0 LANGUAGES C CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

find_package(nlohmann_json REQUIRED)
find_package(Threads REQUIRED)

# Ecosystem dependencies (ZERO Clang!)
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

add_executable(test_telos_threads tests/test_telos_threads.cpp)
target_link_libraries(test_telos_threads PRIVATE telos_llvm Threads::Threads)
target_compile_options(test_telos_threads PRIVATE -Wall -Wextra)
add_test(NAME test_telos_threads COMMAND test_telos_threads)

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
    src/cli/mcp_server.cpp
)
target_link_libraries(telos PRIVATE telos_llvm Threads::Threads)
target_compile_options(telos PRIVATE -Wall -Wextra)

add_executable(test_telos_e2e tests/test_telos_e2e.cpp)
target_link_libraries(test_telos_e2e PRIVATE telos_llvm)
target_compile_options(test_telos_e2e PRIVATE -Wall -Wextra)
target_compile_definitions(test_telos_e2e PRIVATE TELOS_CLI_PATH="$<TARGET_FILE:telos>")
add_dependencies(test_telos_e2e telos)
add_test(NAME test_telos_e2e COMMAND test_telos_e2e)
