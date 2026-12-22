#!/usr/bin/env bash
set -euo pipefail

# Project Telos — Portable Antigravity Plugin Installer
# Strictly non-mutating on Git-tracked repository files:
#   - Symlinks plugin/telos  -> ~/.gemini/config/plugins/telos
#   - Symlinks build/telos   -> ~/.local/bin/telos

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
PLUGIN_SRC="${SCRIPT_DIR}/telos"
BIN_SRC="${REPO_ROOT}/build/telos"

PLUGIN_DEST_DIR="${HOME}/.gemini/config/plugins"
PLUGIN_DEST="${PLUGIN_DEST_DIR}/telos"
BIN_DEST_DIR="${HOME}/.local/bin"
BIN_DEST="${BIN_DEST_DIR}/telos"

usage() {
    cat <<'EOF'
Usage: ./plugin/install.sh [--uninstall]

Installs the portable Project Telos Antigravity plugin via symlinks (zero edits to Git-tracked files):
  plugin/telos -> ~/.gemini/config/plugins/telos
  build/telos  -> ~/.local/bin/telos

Options:
  --uninstall   Remove the installed symlinks if they point to this repository.
  -h, --help    Show this help message.
EOF
}

resolve_path_canon() {
    local p="$1"
    if readlink -m -- "${p}" >/dev/null 2>&1; then
        readlink -m -- "${p}"
    else
        local dir base
        dir="$(dirname -- "${p}")"
        base="$(basename -- "${p}")"
        if [[ -d "${dir}" ]]; then
            printf '%s/%s\n' "$(cd "${dir}" && pwd -P)" "${base}"
        else
            printf '%s\n' "${p}"
        fi
    fi
}

unlink_if_owned() {
    local dest="$1"
    local expected_src="$2"
    if [[ ! -L "${dest}" ]]; then
        return 0
    fi
    local raw_target resolved_target resolved_expected
    raw_target="$(readlink -- "${dest}")"
    if [[ "${raw_target}" != /* ]]; then
        raw_target="$(dirname -- "${dest}")/${raw_target}"
    fi
    resolved_target="$(resolve_path_canon "${raw_target}")"
    resolved_expected="$(resolve_path_canon "${expected_src}")"
    if [[ "${resolved_target}" == "${resolved_expected}" ]]; then
        rm -f "${dest}"
        echo "Removed symlink: ${dest}"
    else
        echo "Warning: skipping '${dest}' (points to '${resolved_target}', not '${resolved_expected}')" >&2
    fi
}

if [[ "${1:-}" == "-h" || "${1:-}" == "--help" ]]; then
    if [[ $# -ne 1 ]]; then
        echo "Error: unexpected extra arguments with '$1'" >&2
        usage >&2
        exit 1
    fi
    usage
    exit 0
fi

if [[ "${1:-}" == "--uninstall" ]]; then
    if [[ $# -ne 1 ]]; then
        echo "Error: --uninstall takes no additional arguments" >&2
        usage >&2
        exit 1
    fi
    unlink_if_owned "${PLUGIN_DEST}" "${PLUGIN_SRC}"
    unlink_if_owned "${BIN_DEST}" "${BIN_SRC}"
    echo "Project Telos plugin uninstall check complete."
    exit 0
fi

if [[ $# -gt 0 ]]; then
    echo "Error: unknown argument '$1'" >&2
    usage >&2
    exit 1
fi

if [[ ! -f "${PLUGIN_SRC}/plugin.json" ]]; then
    echo "Error: plugin manifest not found at '${PLUGIN_SRC}/plugin.json'" >&2
    exit 1
fi

if [[ ! -x "${BIN_SRC}" ]]; then
    echo "Error: telos binary not found or not executable at '${BIN_SRC}'." >&2
    echo "Build it first: cmake -S \"${REPO_ROOT}\" -B \"${REPO_ROOT}/build\" && cmake --build \"${REPO_ROOT}/build\" -j\"\$(nproc)\"" >&2
    exit 1
fi

mkdir -p "${PLUGIN_DEST_DIR}" "${BIN_DEST_DIR}"

if [[ -e "${PLUGIN_DEST}" && ! -L "${PLUGIN_DEST}" ]]; then
    echo "Error: '${PLUGIN_DEST}' exists and is not a symlink; refusing to overwrite." >&2
    exit 1
fi
if [[ -e "${BIN_DEST}" && ! -L "${BIN_DEST}" ]]; then
    echo "Error: '${BIN_DEST}' exists and is not a symlink; refusing to overwrite." >&2
    exit 1
fi

ln -sfn "${PLUGIN_SRC}" "${PLUGIN_DEST}"
ln -sfn "${BIN_SRC}" "${BIN_DEST}"

echo "Installed Project Telos Antigravity plugin:"
echo "  Plugin: ${PLUGIN_DEST} -> ${PLUGIN_SRC}"
echo "  Binary: ${BIN_DEST} -> ${BIN_SRC}"
if [[ ":${PATH}:" != *":${BIN_DEST_DIR}:"* ]]; then
    echo "Note: add '${BIN_DEST_DIR}' to your PATH so Antigravity can launch 'telos' directly."
fi
