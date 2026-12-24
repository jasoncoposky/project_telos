#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

RUN_TESTS=0
BUILD_DEBUG=0
CUSTOM_BUILD_DIR=""
DO_INSTALL=0
INSTALL_PREFIX=""

usage() {
    cat <<'EOF'
Usage: ./bootstrap.sh [OPTIONS]

2-step fresh-clone bootstrap for Project Telos (CMake + Ninja, zero Clang).

Options:
  --test              Run the full CTest verification suite after building
  --debug             Build in Debug mode (uses CMake preset 'debug')
  --build-dir <dir>   Use a custom CMake build directory instead of CMakePresets.json
  --install           Install telos, bundled stdlib, and TelosConfig.cmake after building
  --prefix <dir>      Install prefix (implies --install)
  -h, --help          Show this help message and exit

Examples:
  ./bootstrap.sh
  ./bootstrap.sh --test
  ./bootstrap.sh --debug --test
  ./bootstrap.sh --build-dir /tmp/telos-build --test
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

check_cmd cmake cmake
check_cmd ninja ninja-build
check_cmd c++ g++

has_llvm18=0
if [[ -f /usr/lib/llvm-18/lib/cmake/llvm/LLVMConfig.cmake ]] ||
   command -v llvm-config-18 >/dev/null 2>&1 ||
   [[ -n "${LLVM_DIR:-}" && -f "${LLVM_DIR}/LLVMConfig.cmake" ]]; then
    has_llvm18=1
fi
if [[ "$has_llvm18" -eq 0 ]]; then
    missing_tools+=("llvm-18")
    missing_pkgs+=("llvm-18-dev")
fi

has_z3=0
if [[ -f /usr/include/z3.h || -f /usr/local/include/z3.h ]] ||
   (command -v pkg-config >/dev/null 2>&1 && pkg-config --exists z3 2>/dev/null); then
    has_z3=1
fi
if [[ "$has_z3" -eq 0 ]]; then
    missing_tools+=("z3")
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

if [[ ${#missing_tools[@]} -gt 0 ]]; then
    echo "Error: missing required build dependencies: ${missing_tools[*]}" >&2
    echo "" >&2
    echo "Install them on Debian/Ubuntu with:" >&2
    echo "  sudo apt-get update && sudo apt-get install -y ${missing_pkgs[*]}" >&2
    exit 1
fi

PRESET="default"
BUILD_TYPE="Release"
BUILD_DIR="${SCRIPT_DIR}/build-ninja"
if [[ "$BUILD_DEBUG" -eq 1 ]]; then
    PRESET="debug"
    BUILD_TYPE="Debug"
    BUILD_DIR="${SCRIPT_DIR}/build-debug"
fi

if [[ -n "$CUSTOM_BUILD_DIR" ]]; then
    if [[ "$CUSTOM_BUILD_DIR" = /* ]]; then
        BUILD_DIR="$CUSTOM_BUILD_DIR"
    else
        BUILD_DIR="$(pwd)/${CUSTOM_BUILD_DIR}"
    fi
    echo "==> Configuring Project Telos (${BUILD_TYPE}, Ninja) in ${BUILD_DIR}"
    cmake -S "${SCRIPT_DIR}" -B "${BUILD_DIR}" -G Ninja -DCMAKE_BUILD_TYPE="${BUILD_TYPE}"
    echo "==> Building Project Telos in ${BUILD_DIR}"
    cmake --build "${BUILD_DIR}"
    if [[ "$RUN_TESTS" -eq 1 ]]; then
        echo "==> Running CTest suite in ${BUILD_DIR}"
        ctest --test-dir "${BUILD_DIR}" --output-on-failure
    fi
else
    echo "==> Configuring Project Telos (preset: ${PRESET})"
    (cd "${SCRIPT_DIR}" && cmake --preset "${PRESET}")
    echo "==> Building Project Telos (preset: ${PRESET})"
    (cd "${SCRIPT_DIR}" && cmake --build --preset "${PRESET}")
    if [[ "$RUN_TESTS" -eq 1 ]]; then
        echo "==> Running CTest suite (preset: ${PRESET})"
        (cd "${SCRIPT_DIR}" && ctest --preset "${PRESET}")
    fi
fi

if [[ "$DO_INSTALL" -eq 1 ]]; then
    echo "==> Installing Project Telos (binary, stdlib, TelosConfig.cmake)"
    if [[ -n "$INSTALL_PREFIX" ]]; then
        cmake --install "${BUILD_DIR}" --prefix "${INSTALL_PREFIX}"
    else
        cmake --install "${BUILD_DIR}"
    fi
fi

echo ""
echo "Project Telos built successfully: ${BUILD_DIR}/telos ($("${BUILD_DIR}/telos" --version))"
echo "Add to your shell environment:"
echo "  export TELOS_ROOT=\"${SCRIPT_DIR}\" PATH=\"${BUILD_DIR}:\$PATH\""
