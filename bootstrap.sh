#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

RUN_TESTS=0
BUILD_DEBUG=0
CUSTOM_BUILD_DIR=""
DO_INSTALL=0
INSTALL_PREFIX=""
MODE_FROM_CPP=0
MODE_UPDATE_SEED=0

usage() {
    cat <<'EOF'
Usage: ./bootstrap.sh [OPTIONS]

Pure-Telos cold-clone bootstrap for Project Telos (CMake + Ninja + LLVM 18 + Z3).
Zero C++, zero g++, zero Clang, zero nlohmann-json required in default mode.

Options:
  --test              Run the full CTest verification suite after building
  --debug             Build in Debug mode (-O0, uses CMake preset 'debug')
  --build-dir <dir>   Use a custom CMake build directory instead of CMakePresets.json
  --install           Install telos, bundled stdlib, and CMake packages after building
  --prefix <dir>      Install prefix (implies --install)
  --from-cpp          Diverse double-compiling check: build legacy C++20 Stage-0 from
                      archived branch 'cpp' in a temp git worktree, compile self/ through
                      Stage-1 -> Stage-2 -> Stage-3 (--no-cache), and verify bit-for-bit
                      equality against bootstrap/telos_stage0.ll.xz
  --update-seed       Run a clean 3-stage --no-cache self-host build in a temp dir,
                      verify Stage-2 == Stage-3 (IR + object), and update
                      bootstrap/telos_stage0.ll.xz + .sha256
  -h, --help          Show this help message and exit

Environment overrides:
  TELOS_LLVM_LIB_DIR  Directory containing libLLVM-18.so (default: llvm-config-18 --libdir
                      or /usr/lib/llvm-18/lib)
  DENDRON_DIR         Path to project_dendron (only used by --from-cpp)
  INSIGHT_DIR         Path to project_insight (only used by --from-cpp)

Examples:
  ./bootstrap.sh
  ./bootstrap.sh --test
  ./bootstrap.sh --build-dir build --test
  ./bootstrap.sh --debug --test
  ./bootstrap.sh --from-cpp
  ./bootstrap.sh --update-seed
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --test)
            RUN_TESTS=1
            shift
            ;;
        --debug)
            BUILD_DEBUG=1
            shift
            ;;
        --build-dir)
            if [[ $# -lt 2 || -z "${2}" ]]; then
                echo "Error: --build-dir requires a non-empty directory path." >&2
                exit 1
            fi
            CUSTOM_BUILD_DIR="$2"
            shift 2
            ;;
        --install)
            DO_INSTALL=1
            shift
            ;;
        --prefix)
            if [[ $# -lt 2 || -z "${2}" ]]; then
                echo "Error: --prefix requires a non-empty directory path." >&2
                exit 1
            fi
            INSTALL_PREFIX="$2"
            DO_INSTALL=1
            shift 2
            ;;
        --from-cpp)
            MODE_FROM_CPP=1
            shift
            ;;
        --update-seed)
            MODE_UPDATE_SEED=1
            shift
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            echo "Error: unknown argument '$1'" >&2
            usage >&2
            exit 1
            ;;
    esac
done

if [[ "$MODE_FROM_CPP" -eq 1 && "$MODE_UPDATE_SEED" -eq 1 ]]; then
    echo "Error: --from-cpp and --update-seed cannot be combined." >&2
    exit 1
fi
if [[ "$MODE_FROM_CPP" -eq 1 ]] && [[ "$RUN_TESTS" -eq 1 || "$BUILD_DEBUG" -eq 1 || -n "$CUSTOM_BUILD_DIR" || "$DO_INSTALL" -eq 1 || -n "$INSTALL_PREFIX" ]]; then
    echo "Error: --from-cpp cannot be combined with --test, --debug, --build-dir, --install, or --prefix." >&2
    exit 1
fi
if [[ "$MODE_UPDATE_SEED" -eq 1 ]] && [[ "$RUN_TESTS" -eq 1 || "$BUILD_DEBUG" -eq 1 || "$DO_INSTALL" -eq 1 || -n "$INSTALL_PREFIX" ]]; then
    echo "Error: --update-seed cannot be combined with --test, --debug, --install, or --prefix." >&2
    exit 1
fi

resolve_llvm_lib_dir() {
    local candidate=""
    local cfg_tool
    if [[ -n "${TELOS_LLVM_LIB_DIR:-}" ]]; then
        candidate="${TELOS_LLVM_LIB_DIR}"
        if [[ -f "${candidate}/libLLVM-18.so" ]]; then
            printf '%s\n' "${candidate}"
            return 0
        fi
        return 1
    fi
    for cfg_tool in llvm-config-18 llvm-config; do
        if command -v "${cfg_tool}" >/dev/null 2>&1; then
            candidate="$("${cfg_tool}" --libdir 2>/dev/null || true)"
            if [[ -n "${candidate}" && -f "${candidate}/libLLVM-18.so" ]]; then
                printf '%s\n' "${candidate}"
                return 0
            fi
        fi
    done
    if [[ -f /usr/lib/llvm-18/lib/libLLVM-18.so ]]; then
        printf '%s\n' "/usr/lib/llvm-18/lib"
        return 0
    fi
    return 1
}

resolve_llc() {
    if command -v llc-18 >/dev/null 2>&1; then
        command -v llc-18
        return 0
    fi
    if command -v llc >/dev/null 2>&1; then
        command -v llc
        return 0
    fi
    return 1
}

has_libz3() {
    local p d ld_out
    if command -v cc >/dev/null 2>&1; then
        p="$(cc -print-file-name=libz3.so 2>/dev/null || true)"
        if [[ -n "${p}" && "${p}" == */* && ( -f "${p}" || -L "${p}" ) ]]; then
            return 0
        fi
    fi
    for d in /usr/lib/*-linux-gnu /usr/lib /usr/local/lib /lib/*-linux-gnu /usr/lib64; do
        if [[ -f "${d}/libz3.so" || -L "${d}/libz3.so" ]]; then
            return 0
        fi
    done
    local ldcfg=""
    if command -v ldconfig >/dev/null 2>&1; then
        ldcfg="$(command -v ldconfig)"
    elif [[ -x /sbin/ldconfig ]]; then
        ldcfg="/sbin/ldconfig"
    fi
    if [[ -n "${ldcfg}" ]]; then
        ld_out="$("${ldcfg}" -p 2>/dev/null || true)"
        if printf '%s\n' "${ld_out}" | grep -E '(^|[[:space:]])libz3\.so([[:space:]]|$)' >/dev/null; then
            return 0
        fi
    fi
    return 1
}

missing_tools=()
missing_pkgs=()

check_cmd() {
    local cmd="$1"
    local pkg="$2"
    if ! command -v "$cmd" >/dev/null 2>&1; then
        missing_tools+=("$cmd")
        missing_pkgs+=("$pkg")
    fi
}

fail_if_missing() {
    if [[ ${#missing_tools[@]} -gt 0 ]]; then
        echo "Error: missing required dependencies: ${missing_tools[*]}" >&2
        echo "" >&2
        echo "Install them on Debian/Ubuntu with:" >&2
        echo "  sudo apt-get update && sudo apt-get install -y ${missing_pkgs[*]}" >&2
        exit 1
    fi
}

# ---------------------------------------------------------------------------
# Mode 1: --from-cpp (Diverse Double-Compiling Verification)
# ---------------------------------------------------------------------------
if [[ "$MODE_FROM_CPP" -eq 1 ]]; then
    check_cmd git git
    check_cmd cmake cmake
    check_cmd ninja ninja-build
    check_cmd c++ g++
    check_cmd xz xz-utils
    check_cmd sha256sum coreutils

    LLVM_LIB_DIR="$(resolve_llvm_lib_dir || true)"
    has_llvm18_dev=0
    if [[ -n "$LLVM_LIB_DIR" ]] && (
        [[ -f /usr/lib/llvm-18/lib/cmake/llvm/LLVMConfig.cmake ]] ||
        command -v llvm-config-18 >/dev/null 2>&1 ||
        [[ -n "${LLVM_DIR:-}" && -f "${LLVM_DIR}/LLVMConfig.cmake" ]]
    ); then
        has_llvm18_dev=1
    fi
    if [[ "$has_llvm18_dev" -eq 0 ]]; then
        missing_tools+=("llvm-18-dev")
        missing_pkgs+=("llvm-18-dev")
    fi

    has_z3_dev=0
    if [[ -f /usr/include/z3.h || -f /usr/local/include/z3.h ]] ||
       (command -v pkg-config >/dev/null 2>&1 && pkg-config --exists z3 2>/dev/null); then
        has_z3_dev=1
    fi
    if [[ "$has_z3_dev" -eq 0 ]]; then
        missing_tools+=("libz3-dev")
        missing_pkgs+=("libz3-dev")
    fi

    has_nlohmann_json=0
    if [[ -f /usr/include/nlohmann/json.hpp || -f /usr/local/include/nlohmann/json.hpp ]] ||
       (command -v pkg-config >/dev/null 2>&1 && pkg-config --exists nlohmann_json 2>/dev/null); then
        has_nlohmann_json=1
    fi
    if [[ "$has_nlohmann_json" -eq 0 ]]; then
        missing_tools+=("nlohmann-json")
        missing_pkgs+=("nlohmann-json3-dev")
    fi

    fail_if_missing

    CPP_REF=""
    for ref in cpp v1.0.0-cpp-stage0 origin/cpp; do
        if git -C "${SCRIPT_DIR}" rev-parse --verify --quiet "${ref}^{commit}" >/dev/null 2>&1; then
            CPP_REF="${ref}"
            break
        fi
    done
    if [[ -z "$CPP_REF" ]]; then
        echo "Error: could not locate C++20 Stage-0 archive ref (tried: cpp, v1.0.0-cpp-stage0, origin/cpp)." >&2
        echo "Fetch it with: git fetch origin cpp:cpp --tags" >&2
        exit 1
    fi

    SEED_XZ="${SCRIPT_DIR}/bootstrap/telos_stage0.ll.xz"
    if [[ ! -f "$SEED_XZ" ]]; then
        echo "Error: missing bootstrap seed at ${SEED_XZ}" >&2
        exit 1
    fi

    DENDRON_DIR="${DENDRON_DIR:-$(dirname "${SCRIPT_DIR}")/project_dendron}"
    INSIGHT_DIR="${INSIGHT_DIR:-$(dirname "${SCRIPT_DIR}")/project_insight}"
    if [[ ! -d "$DENDRON_DIR" || ! -d "$INSIGHT_DIR" ]]; then
        echo "Error: --from-cpp requires project_dendron and project_insight checkouts." >&2
        echo "  Expected DENDRON_DIR=${DENDRON_DIR}" >&2
        echo "  Expected INSIGHT_DIR=${INSIGHT_DIR}" >&2
        echo "Set DENDRON_DIR and INSIGHT_DIR environment variables if located elsewhere." >&2
        exit 1
    fi

    TMP_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/telos-from-cpp.XXXXXX")"
    WORKTREE_DIR="${TMP_ROOT}/cpp_worktree"
    CPP_BUILD_DIR="${TMP_ROOT}/cpp_build"
    SELF_OUT_DIR="${TMP_ROOT}/self_out"

    cleanup_from_cpp() {
        set +e
        if [[ -d "${WORKTREE_DIR}" ]]; then
            git -C "${SCRIPT_DIR}" worktree remove --force "${WORKTREE_DIR}" >/dev/null 2>&1 || true
        fi
        rm -rf "${TMP_ROOT}"
        git -C "${SCRIPT_DIR}" worktree prune >/dev/null 2>&1 || true
    }
    trap cleanup_from_cpp EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM
    trap 'exit 129' HUP

    echo "==> [1/6] Checking out archived C++20 Stage-0 (${CPP_REF}) into temp worktree"
    git -C "${SCRIPT_DIR}" worktree add --detach "${WORKTREE_DIR}" "${CPP_REF}"

    echo "==> [2/6] Building legacy C++20 Stage-0 compiler"
    cmake -S "${WORKTREE_DIR}" -B "${CPP_BUILD_DIR}" -G Ninja \
        -DCMAKE_BUILD_TYPE=Release \
        -DTELOS_ENABLE_MORPHEKVG=OFF \
        -DDENDRON_DIR="${DENDRON_DIR}" \
        -DINSIGHT_DIR="${INSIGHT_DIR}"
    cmake --build "${CPP_BUILD_DIR}" --target telos

    mkdir -p "${SELF_OUT_DIR}"

    echo "==> [3/6] Stage-0 (C++20) -> Stage-1 (pure-Telos)"
    "${CPP_BUILD_DIR}/telos" ws build --dir "${SCRIPT_DIR}/self" -O2 \
        --emit-exe "${SELF_OUT_DIR}/telos_stage1" \
        "-L${LLVM_LIB_DIR}" -lLLVM-18 -lz3

    echo "==> [4/6] Stage-1 (Telos) -> Stage-2 (Telos, --no-cache)"
    LD_LIBRARY_PATH="${LLVM_LIB_DIR}${LD_LIBRARY_PATH:+:${LD_LIBRARY_PATH}}" \
        "${SELF_OUT_DIR}/telos_stage1" ws build --no-cache --dir "${SCRIPT_DIR}/self" -O2 \
        --emit-ir  "${SELF_OUT_DIR}/stage2.ll" \
        --emit-obj "${SELF_OUT_DIR}/stage2.o" \
        --emit-exe "${SELF_OUT_DIR}/telos_stage2" \
        "-L${LLVM_LIB_DIR}" -lLLVM-18 -lz3

    echo "==> [5/6] Stage-2 (Telos) -> Stage-3 (Telos, --no-cache)"
    "${SELF_OUT_DIR}/telos_stage2" ws build --no-cache --dir "${SCRIPT_DIR}/self" -O2 \
        --emit-ir  "${SELF_OUT_DIR}/stage3.ll" \
        --emit-obj "${SELF_OUT_DIR}/stage3.o" \
        --emit-exe "${SELF_OUT_DIR}/telos_stage3" \
        "-L${LLVM_LIB_DIR}" -lLLVM-18 -lz3

    echo "==> [6/6] Verifying Diverse Double-Compiling Fixed Point (Stage-2 == Stage-3 == Seed)"
    xz -dc "${SEED_XZ}" > "${SELF_OUT_DIR}/seed.ll"

    SHA_LL_2="$(sha256sum "${SELF_OUT_DIR}/stage2.ll" | awk '{print $1}')"
    SHA_LL_3="$(sha256sum "${SELF_OUT_DIR}/stage3.ll" | awk '{print $1}')"
    SHA_O_2="$(sha256sum "${SELF_OUT_DIR}/stage2.o" | awk '{print $1}')"
    SHA_O_3="$(sha256sum "${SELF_OUT_DIR}/stage3.o" | awk '{print $1}')"
    SHA_SEED="$(sha256sum "${SELF_OUT_DIR}/seed.ll" | awk '{print $1}')"

    echo "  stage2.ll sha256: ${SHA_LL_2}"
    echo "  stage3.ll sha256: ${SHA_LL_3}"
    echo "  seed.ll   sha256: ${SHA_SEED}"
    echo "  stage2.o  sha256: ${SHA_O_2}"
    echo "  stage3.o  sha256: ${SHA_O_3}"

    if ! cmp -s "${SELF_OUT_DIR}/stage2.ll" "${SELF_OUT_DIR}/stage3.ll"; then
        echo "FAIL: stage2.ll and stage3.ll differ!" >&2
        exit 1
    fi
    if ! cmp -s "${SELF_OUT_DIR}/stage2.o" "${SELF_OUT_DIR}/stage3.o"; then
        echo "FAIL: stage2.o and stage3.o differ!" >&2
        exit 1
    fi
    if ! cmp -s "${SELF_OUT_DIR}/stage2.ll" "${SELF_OUT_DIR}/seed.ll"; then
        echo "FAIL: stage2.ll from C++20 Stage-0 does NOT match bootstrap/telos_stage0.ll.xz!" >&2
        exit 1
    fi

    echo ""
    echo "PASS: Diverse Double-Compiling verification succeeded!"
    echo "      C++20 (${CPP_REF}) -> Telos Stage-2 == Stage-3 == bootstrap/telos_stage0.ll.xz"
    exit 0
fi

# ---------------------------------------------------------------------------
# Mode 2: --update-seed (Refresh bootstrap/telos_stage0.ll.xz + .sha256)
# ---------------------------------------------------------------------------
if [[ "$MODE_UPDATE_SEED" -eq 1 ]]; then
    check_cmd xz xz-utils
    check_cmd cc gcc
    check_cmd sha256sum coreutils

    LLC_BIN="$(resolve_llc || true)"
    if [[ -z "$LLC_BIN" ]]; then
        missing_tools+=("llc-18")
        missing_pkgs+=("llvm-18")
    fi

    LLVM_LIB_DIR="$(resolve_llvm_lib_dir || true)"
    if [[ -z "$LLVM_LIB_DIR" ]]; then
        missing_tools+=("libLLVM-18")
        missing_pkgs+=("llvm-18-dev")
    fi

    if ! has_libz3; then
        missing_tools+=("libz3")
        missing_pkgs+=("libz3-dev")
    fi

    fail_if_missing

    TMP_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/telos-update-seed.XXXXXX")"
    TMP_SEED_XZ=""
    TMP_SEED_SHA=""
    cleanup_update_seed() {
        set +e
        if [[ -n "${TMP_SEED_XZ:-}" ]]; then rm -f "${TMP_SEED_XZ}"; fi
        if [[ -n "${TMP_SEED_SHA:-}" ]]; then rm -f "${TMP_SEED_SHA}"; fi
        rm -rf "${TMP_ROOT}"
    }
    trap cleanup_update_seed EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM
    trap 'exit 129' HUP

    # Locate an existing telos compiler, or bootstrap stage0 from the existing seed
    SEED_COMPILER=""
    if [[ -n "$CUSTOM_BUILD_DIR" ]]; then
        if [[ "$CUSTOM_BUILD_DIR" = /* ]]; then
            cand_dir="$CUSTOM_BUILD_DIR"
        else
            cand_dir="$(pwd)/${CUSTOM_BUILD_DIR}"
        fi
        for cand in "${cand_dir}/telos" "${cand_dir}/stage0/telos_stage0"; do
            if [[ -x "$cand" ]]; then
                SEED_COMPILER="$cand"
                break
            fi
        done
    else
        for cand in \
            "${SCRIPT_DIR}/build/telos" \
            "${SCRIPT_DIR}/build-ninja/telos" \
            "${SCRIPT_DIR}/build-debug/telos" \
            "${SCRIPT_DIR}/build/stage0/telos_stage0" \
            "${SCRIPT_DIR}/build-ninja/stage0/telos_stage0"; do
            if [[ -x "$cand" ]]; then
                SEED_COMPILER="$cand"
                break
            fi
        done
    fi

    if [[ -z "$SEED_COMPILER" ]]; then
        echo "==> No pre-built telos found; compiling temporary Stage-0 from current bootstrap seed"
        (cd "${SCRIPT_DIR}/bootstrap" && sha256sum -c telos_stage0.ll.xz.sha256)
        xz -dc "${SCRIPT_DIR}/bootstrap/telos_stage0.ll.xz" > "${TMP_ROOT}/stage0.ll"
        "${LLC_BIN}" -O2 -relocation-model=pic -filetype=obj \
            "${TMP_ROOT}/stage0.ll" -o "${TMP_ROOT}/stage0.o"
        cc "${TMP_ROOT}/stage0.o" \
            "-L${LLVM_LIB_DIR}" "-Wl,-rpath,${LLVM_LIB_DIR}" \
            -lLLVM-18 -lz3 -o "${TMP_ROOT}/telos_stage0"
        SEED_COMPILER="${TMP_ROOT}/telos_stage0"
    fi

    echo "==> [1/4] Stage-0 (${SEED_COMPILER}) -> Stage-1 (--no-cache)"
    "${SEED_COMPILER}" ws build --no-cache --dir "${SCRIPT_DIR}/self" -O2 \
        --emit-exe "${TMP_ROOT}/telos_stage1" \
        "-L${LLVM_LIB_DIR}" -lLLVM-18 -lz3

    echo "==> [2/4] Stage-1 -> Stage-2 (--no-cache)"
    "${TMP_ROOT}/telos_stage1" ws build --no-cache --dir "${SCRIPT_DIR}/self" -O2 \
        --emit-ir  "${TMP_ROOT}/stage2.ll" \
        --emit-obj "${TMP_ROOT}/stage2.o" \
        --emit-exe "${TMP_ROOT}/telos_stage2" \
        "-L${LLVM_LIB_DIR}" -lLLVM-18 -lz3

    echo "==> [3/4] Stage-2 -> Stage-3 (--no-cache)"
    "${TMP_ROOT}/telos_stage2" ws build --no-cache --dir "${SCRIPT_DIR}/self" -O2 \
        --emit-ir  "${TMP_ROOT}/stage3.ll" \
        --emit-obj "${TMP_ROOT}/stage3.o" \
        --emit-exe "${TMP_ROOT}/telos_stage3" \
        "-L${LLVM_LIB_DIR}" -lLLVM-18 -lz3

    echo "==> [4/4] Verifying fixed point (Stage-2 == Stage-3) and updating bootstrap seed"
    if ! cmp -s "${TMP_ROOT}/stage2.ll" "${TMP_ROOT}/stage3.ll"; then
        echo "FAIL: stage2.ll and stage3.ll differ; refusing to update bootstrap seed!" >&2
        exit 1
    fi
    if ! cmp -s "${TMP_ROOT}/stage2.o" "${TMP_ROOT}/stage3.o"; then
        echo "FAIL: stage2.o and stage3.o differ; refusing to update bootstrap seed!" >&2
        exit 1
    fi

    mkdir -p "${SCRIPT_DIR}/bootstrap"
    SEED_DST_XZ="${SCRIPT_DIR}/bootstrap/telos_stage0.ll.xz"
    SEED_DST_SHA="${SCRIPT_DIR}/bootstrap/telos_stage0.ll.xz.sha256"
    TMP_SEED_XZ="$(mktemp "${SCRIPT_DIR}/bootstrap/.telos_stage0.ll.xz.XXXXXX")"
    TMP_SEED_SHA="$(mktemp "${SCRIPT_DIR}/bootstrap/.telos_stage0.ll.xz.sha256.XXXXXX")"
    xz -9 -c "${TMP_ROOT}/stage2.ll" > "${TMP_SEED_XZ}"
    COMP_SHA="$(sha256sum "${TMP_SEED_XZ}" | awk '{print $1}')"
    printf '%s  telos_stage0.ll.xz\n' "${COMP_SHA}" > "${TMP_SEED_SHA}"
    if [[ -f "${SEED_DST_XZ}" ]]; then
        cp -p "${SEED_DST_XZ}" "${TMP_ROOT}/prev_seed.ll.xz"
    fi
    mv -f "${TMP_SEED_XZ}" "${SEED_DST_XZ}"
    TMP_SEED_XZ=""
    if ! mv -f "${TMP_SEED_SHA}" "${SEED_DST_SHA}"; then
        if [[ -f "${TMP_ROOT}/prev_seed.ll.xz" ]]; then
            cp -p "${TMP_ROOT}/prev_seed.ll.xz" "${SEED_DST_XZ}" || true
        fi
        echo "FAIL: failed to install updated seed checksum file!" >&2
        exit 1
    fi
    TMP_SEED_SHA=""

    UNCOMP_SHA="$(sha256sum "${TMP_ROOT}/stage2.ll" | awk '{print $1}')"
    COMP_BYTES="$(wc -c < "${SEED_DST_XZ}")"

    echo ""
    echo "Updated bootstrap seed successfully:"
    echo "  File               : ${SCRIPT_DIR}/bootstrap/telos_stage0.ll.xz (${COMP_BYTES} bytes)"
    echo "  Compressed SHA-256 : ${COMP_SHA}"
    echo "  Uncompressed SHA-256: ${UNCOMP_SHA}"
    exit 0
fi

# ---------------------------------------------------------------------------
# Mode 3: Default Pure-Telos Build (ZERO C++, ZERO g++, ZERO Clang)
# ---------------------------------------------------------------------------
check_cmd cmake cmake
check_cmd ninja ninja-build
check_cmd xz xz-utils
check_cmd cc gcc

if ! resolve_llc >/dev/null 2>&1; then
    missing_tools+=("llc-18")
    missing_pkgs+=("llvm-18")
fi

LLVM_LIB_DIR="$(resolve_llvm_lib_dir || true)"
if [[ -z "$LLVM_LIB_DIR" ]]; then
    missing_tools+=("libLLVM-18")
    missing_pkgs+=("llvm-18-dev")
fi

if ! has_libz3; then
    missing_tools+=("libz3")
    missing_pkgs+=("libz3-dev")
fi

fail_if_missing

PRESET="default"
BUILD_TYPE="Release"
BUILD_DIR="${SCRIPT_DIR}/build-ninja"
if [[ "$BUILD_DEBUG" -eq 1 ]]; then
    PRESET="debug"
    BUILD_TYPE="Debug"
    BUILD_DIR="${SCRIPT_DIR}/build-debug"
fi

CMAKE_EXTRA_ARGS=()
if [[ -n "${TELOS_LLVM_LIB_DIR:-}" ]]; then
    CMAKE_EXTRA_ARGS+=("-DTELOS_LLVM_LIB_DIR=${TELOS_LLVM_LIB_DIR}")
fi

if [[ -n "$CUSTOM_BUILD_DIR" ]]; then
    if [[ "$CUSTOM_BUILD_DIR" = /* ]]; then
        BUILD_DIR="$CUSTOM_BUILD_DIR"
    else
        BUILD_DIR="$(pwd)/${CUSTOM_BUILD_DIR}"
    fi
    echo "==> Configuring pure-Telos (${BUILD_TYPE}, Ninja) in ${BUILD_DIR}"
    cmake -S "${SCRIPT_DIR}" -B "${BUILD_DIR}" -G Ninja \
        -DCMAKE_BUILD_TYPE="${BUILD_TYPE}" "${CMAKE_EXTRA_ARGS[@]}"
    echo "==> Building pure-Telos (Stage-0 -> Stage-1 -> Stage-2) in ${BUILD_DIR}"
    cmake --build "${BUILD_DIR}"
    if [[ "$RUN_TESTS" -eq 1 ]]; then
        echo "==> Running CTest suite in ${BUILD_DIR}"
        ctest --test-dir "${BUILD_DIR}" --output-on-failure
    fi
else
    echo "==> Configuring pure-Telos (preset: ${PRESET})"
    (cd "${SCRIPT_DIR}" && cmake --preset "${PRESET}" "${CMAKE_EXTRA_ARGS[@]}")
    echo "==> Building pure-Telos (preset: ${PRESET})"
    (cd "${SCRIPT_DIR}" && cmake --build --preset "${PRESET}")
    if [[ "$RUN_TESTS" -eq 1 ]]; then
        echo "==> Running CTest suite (preset: ${PRESET})"
        (cd "${SCRIPT_DIR}" && ctest --preset "${PRESET}")
    fi
fi

if [[ "$DO_INSTALL" -eq 1 ]]; then
    echo "==> Installing Project Telos (binary, stdlib, TelosConfig.cmake, TelosMacros.cmake)"
    if [[ -n "$INSTALL_PREFIX" ]]; then
        cmake --install "${BUILD_DIR}" --prefix "${INSTALL_PREFIX}"
    else
        cmake --install "${BUILD_DIR}"
    fi
fi

echo ""
echo "Project Telos (pure-Telos) built successfully: ${BUILD_DIR}/telos ($("${BUILD_DIR}/telos" --version))"
echo "Add to your shell environment:"
echo "  export TELOS_ROOT=\"${SCRIPT_DIR}\" PATH=\"${BUILD_DIR}:\$PATH\""
