cmake_minimum_required(VERSION 3.25)
project(telos VERSION 1.0.0 LANGUAGES C)

include(GNUInstallDirs)
include(CMakePackageConfigHelpers)

# ---------------------------------------------------------------------------
# Pure-Telos Toolchain & Runtime Dependencies (ZERO g++, ZERO Clang, ZERO C++)
# ---------------------------------------------------------------------------
find_program(TELOS_XZ xz REQUIRED)
find_program(TELOS_LLC NAMES llc-18 llc REQUIRED)
find_program(TELOS_LLVM_CONFIG NAMES llvm-config-18 llvm-config)

set(_telos_default_llvm_libdir "/usr/lib/llvm-18/lib")
if(TELOS_LLVM_CONFIG)
    execute_process(
        COMMAND "${TELOS_LLVM_CONFIG}" --libdir
        OUTPUT_VARIABLE _telos_llvm_cfg_libdir
        OUTPUT_STRIP_TRAILING_WHITESPACE
        RESULT_VARIABLE _telos_llvm_cfg_rc
    )
    if(_telos_llvm_cfg_rc EQUAL 0 AND EXISTS "${_telos_llvm_cfg_libdir}")
        set(_telos_default_llvm_libdir "${_telos_llvm_cfg_libdir}")
    endif()
endif()

set(TELOS_LLVM_LIB_DIR "${_telos_default_llvm_libdir}" CACHE PATH
    "Directory containing libLLVM-18.so")

if(NOT EXISTS "${TELOS_LLVM_LIB_DIR}/libLLVM-18.so")
    message(FATAL_ERROR
        "Telos requires libLLVM-18.so in TELOS_LLVM_LIB_DIR='${TELOS_LLVM_LIB_DIR}'. "
        "Install llvm-18-dev/libllvm18 or pass -DTELOS_LLVM_LIB_DIR=<dir>.")
endif()

find_library(TELOS_Z3_LIB NAMES z3 REQUIRED)
get_filename_component(TELOS_Z3_LIB_DIR "${TELOS_Z3_LIB}" DIRECTORY)

message(STATUS "Telos pure-Telos build configuration:")
message(STATUS "  xz               : ${TELOS_XZ}")
message(STATUS "  llc              : ${TELOS_LLC}")
message(STATUS "  C linker (cc)    : ${CMAKE_C_COMPILER}")
message(STATUS "  TELOS_LLVM_LIB_DIR: ${TELOS_LLVM_LIB_DIR}")
message(STATUS "  libz3            : ${TELOS_Z3_LIB} (dir: ${TELOS_Z3_LIB_DIR})")

if("${CMAKE_BUILD_TYPE}" STREQUAL "Debug")
    set(TELOS_OPT_FLAG "-O0")
else()
    set(TELOS_OPT_FLAG "-O2")
endif()

# ---------------------------------------------------------------------------
# Bootstrap Seed Verification Script (build-time SHA-256 check via CMake -P)
# ---------------------------------------------------------------------------
set(TELOS_SEED_XZ  "${CMAKE_CURRENT_SOURCE_DIR}/bootstrap/telos_stage0.ll.xz")
set(TELOS_SEED_SHA "${CMAKE_CURRENT_SOURCE_DIR}/bootstrap/telos_stage0.ll.xz.sha256")
if(NOT EXISTS "${TELOS_SEED_XZ}" OR NOT EXISTS "${TELOS_SEED_SHA}")
    message(FATAL_ERROR
        "Missing bootstrap seed files: ${TELOS_SEED_XZ} and/or ${TELOS_SEED_SHA}")
endif()

set(TELOS_STAGE0_DIR "${CMAKE_CURRENT_BINARY_DIR}/stage0")
set(TELOS_STAGE0_LL  "${TELOS_STAGE0_DIR}/stage0.ll")
set(TELOS_STAGE0_OBJ "${TELOS_STAGE0_DIR}/stage0.o")
set(TELOS_STAGE0_BIN "${TELOS_STAGE0_DIR}/telos_stage0")
set(TELOS_VERIFY_SEED_SCRIPT "${TELOS_STAGE0_DIR}/verify_seed.cmake")

file(MAKE_DIRECTORY "${TELOS_STAGE0_DIR}")
file(WRITE "${TELOS_VERIFY_SEED_SCRIPT}" [=[
if(NOT DEFINED SEED_FILE OR NOT DEFINED SEED_SHA_FILE)
    message(FATAL_ERROR "verify_seed.cmake requires -DSEED_FILE and -DSEED_SHA_FILE")
endif()
file(READ "${SEED_SHA_FILE}" _sha_content)
string(STRIP "${_sha_content}" _sha_content)
if(NOT _sha_content MATCHES "^([0-9a-fA-F]+)([ \t]+[^\r\n]+)?$")
    message(FATAL_ERROR "Invalid SHA-256 checksum file: ${SEED_SHA_FILE}")
endif()
set(_expected_sha "${CMAKE_MATCH_1}")
string(LENGTH "${_expected_sha}" _sha_len)
if(NOT _sha_len EQUAL 64)
    message(FATAL_ERROR "Invalid SHA-256 checksum length (${_sha_len}) in: ${SEED_SHA_FILE}")
endif()
string(TOLOWER "${_expected_sha}" _expected_sha)
file(SHA256 "${SEED_FILE}" _actual_sha)
string(TOLOWER "${_actual_sha}" _actual_sha)
if(NOT "${_actual_sha}" STREQUAL "${_expected_sha}")
    message(FATAL_ERROR
        "Bootstrap seed SHA-256 verification FAILED for ${SEED_FILE}\n"
        "  Expected: ${_expected_sha}\n"
        "  Actual:   ${_actual_sha}")
endif()
]=])

# ---------------------------------------------------------------------------
# Stage-0: Verified Fixed-Point Seed IR -> stage0/telos_stage0
# ---------------------------------------------------------------------------
add_custom_command(
    OUTPUT "${TELOS_STAGE0_BIN}"
    COMMAND "${CMAKE_COMMAND}" -E make_directory "${TELOS_STAGE0_DIR}"
    COMMAND "${CMAKE_COMMAND}"
        "-DSEED_FILE=${TELOS_SEED_XZ}"
        "-DSEED_SHA_FILE=${TELOS_SEED_SHA}"
        -P "${TELOS_VERIFY_SEED_SCRIPT}"
    COMMAND /bin/sh -c "set -e; \"$1\" -dc -- \"$2\" > \"$3\"" _
        "${TELOS_XZ}" "${TELOS_SEED_XZ}" "${TELOS_STAGE0_LL}"
    COMMAND "${TELOS_LLC}" -O2 -relocation-model=pic -filetype=obj
        "${TELOS_STAGE0_LL}" -o "${TELOS_STAGE0_OBJ}"
    COMMAND "${CMAKE_C_COMPILER}" "${TELOS_STAGE0_OBJ}"
        "-L${TELOS_LLVM_LIB_DIR}"
        "-Wl,-rpath,${TELOS_LLVM_LIB_DIR}"
        "-L${TELOS_Z3_LIB_DIR}"
        "-Wl,-rpath,${TELOS_Z3_LIB_DIR}"
        -lLLVM-18 -lz3
        -o "${TELOS_STAGE0_BIN}"
    DEPENDS "${TELOS_SEED_XZ}" "${TELOS_SEED_SHA}" "${TELOS_VERIFY_SEED_SCRIPT}"
    COMMENT "Building Stage-0 Telos compiler from verified bootstrap seed"
    VERBATIM
)
add_custom_target(telos_stage0 DEPENDS "${TELOS_STAGE0_BIN}")

# ---------------------------------------------------------------------------
# Pure-Telos Self-Hosting Sources (self/)
# ---------------------------------------------------------------------------
file(GLOB TELOS_SELF_SOURCES CONFIGURE_DEPENDS
    "${CMAKE_CURRENT_SOURCE_DIR}/self/telos.workspace.json"
    "${CMAKE_CURRENT_SOURCE_DIR}/self/modules/*.telos"
)

# ---------------------------------------------------------------------------
# Stage-1: stage0/telos_stage0 compiles self/ -> stage1/telos_stage1
# ---------------------------------------------------------------------------
set(TELOS_STAGE1_DIR "${CMAKE_CURRENT_BINARY_DIR}/stage1")
set(TELOS_STAGE1_BIN "${TELOS_STAGE1_DIR}/telos_stage1")

add_custom_command(
    OUTPUT "${TELOS_STAGE1_BIN}"
    COMMAND "${CMAKE_COMMAND}" -E make_directory "${TELOS_STAGE1_DIR}"
    COMMAND "${TELOS_STAGE0_BIN}" ws build
        --dir "${CMAKE_CURRENT_SOURCE_DIR}/self"
        "${TELOS_OPT_FLAG}"
        --emit-exe "${TELOS_STAGE1_BIN}"
        "-L${TELOS_LLVM_LIB_DIR}"
        "-L${TELOS_Z3_LIB_DIR}"
        -lLLVM-18 -lz3
    DEPENDS "${TELOS_STAGE0_BIN}" ${TELOS_SELF_SOURCES}
    COMMENT "Building Stage-1 Telos compiler from self/ (${TELOS_OPT_FLAG})"
    VERBATIM
)
add_custom_target(telos_stage1 DEPENDS "${TELOS_STAGE1_BIN}")

# ---------------------------------------------------------------------------
# Stage-2 (Primary `telos` binary, default ALL): stage1 compiles self/ -> build/telos
# ---------------------------------------------------------------------------
set(TELOS_STAGE2_BIN "${CMAKE_CURRENT_BINARY_DIR}/telos")

add_custom_command(
    OUTPUT "${TELOS_STAGE2_BIN}"
    COMMAND "${TELOS_STAGE1_BIN}" ws build --no-cache
        --dir "${CMAKE_CURRENT_SOURCE_DIR}/self"
        "${TELOS_OPT_FLAG}"
        --emit-exe "${TELOS_STAGE2_BIN}"
        "-L${TELOS_LLVM_LIB_DIR}"
        "-L${TELOS_Z3_LIB_DIR}"
        -lLLVM-18 -lz3
    DEPENDS "${TELOS_STAGE1_BIN}" ${TELOS_SELF_SOURCES}
    COMMENT "Building Stage-2 pure-Telos compiler (${TELOS_STAGE2_BIN}, ${TELOS_OPT_FLAG})"
    VERBATIM
)
add_custom_target(telos_stage2 ALL DEPENDS "${TELOS_STAGE2_BIN}")

# ---------------------------------------------------------------------------
# Build-Tree & Install-Tree CMake Package Config
# ---------------------------------------------------------------------------
write_basic_package_version_file(
    "${CMAKE_CURRENT_BINARY_DIR}/TelosConfigVersion.cmake"
    VERSION ${PROJECT_VERSION}
    COMPATIBILITY SameMajorVersion
)

# Generate a build-tree TelosConfig.cmake so find_package(Telos) works with -DTelos_DIR=<build_dir>
file(WRITE "${CMAKE_CURRENT_BINARY_DIR}/TelosConfig.cmake"
    "# Generated build-tree TelosConfig.cmake\n"
    "if(NOT DEFINED TELOS_EXECUTABLE)\n"
    "    set(TELOS_EXECUTABLE \"${TELOS_STAGE2_BIN}\")\n"
    "endif()\n"
    "if(NOT DEFINED TELOS_STDLIB_DIR)\n"
    "    set(TELOS_STDLIB_DIR \"${CMAKE_CURRENT_SOURCE_DIR}/stdlib\")\n"
    "endif()\n"
    "include(\"${CMAKE_CURRENT_SOURCE_DIR}/cmake/TelosConfig.cmake\")\n"
)

install(PROGRAMS "${TELOS_STAGE2_BIN}"
    DESTINATION "${CMAKE_INSTALL_BINDIR}"
)
install(DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}/stdlib/"
    DESTINATION "${CMAKE_INSTALL_DATADIR}/telos/stdlib"
    PATTERN ".telos_ws" EXCLUDE
)
install(FILES
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/TelosConfig.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/TelosMacros.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/TelosModelcheck.cmake"
    "${CMAKE_CURRENT_BINARY_DIR}/TelosConfigVersion.cmake"
    DESTINATION "${CMAKE_INSTALL_LIBDIR}/cmake/Telos"
)

# ---------------------------------------------------------------------------
# CTest Verification Suite
# ---------------------------------------------------------------------------
enable_testing()

add_test(NAME telos_stdlib_verify
    COMMAND "${TELOS_STAGE2_BIN}" ws verify --dir "${CMAKE_CURRENT_SOURCE_DIR}/stdlib"
)

add_test(NAME test_proof_tiers
    COMMAND bash "${CMAKE_CURRENT_SOURCE_DIR}/tests/test_proof_tiers.sh" "${TELOS_STAGE2_BIN}"
)

add_test(NAME telos_self_host_fixed_point
    COMMAND "${CMAKE_CURRENT_SOURCE_DIR}/tests/test_telos_self_host.sh"
        "${TELOS_STAGE0_BIN}"
        "${CMAKE_CURRENT_SOURCE_DIR}/self"
        "${CMAKE_CURRENT_BINARY_DIR}/self_host"
)
set_tests_properties(telos_self_host_fixed_point PROPERTIES
    TIMEOUT 1800
    ENVIRONMENT "TELOS_LLVM_LIB_DIR=${TELOS_LLVM_LIB_DIR};TELOS_Z3_LIB_DIR=${TELOS_Z3_LIB_DIR}"
)
