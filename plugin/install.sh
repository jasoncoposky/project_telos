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

if [[ "${1:-}" == "-h" || "${1:-}" == "--help" ]]; then
    usage
    exit 0
fi

if [[ "${1:-}" == "--uninstall" ]]; then
    if [[ -L "${PLUGIN_DEST}" ]]; then
        rm -f "${PLUGIN_DEST}"
        echo "Removed symlink: ${PLUGIN_DEST}"
    fi
    if [[ -L "${BIN_DEST}" ]]; then
        rm -f "${BIN_DEST}"
        echo "Removed symlink: ${BIN_DEST}"
    fi
    echo "Project Telos plugin uninstalled."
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
