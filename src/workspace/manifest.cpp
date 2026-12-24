#include "telos/workspace.hpp"

#include <nlohmann/json.hpp>

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <cstring>
#include <fcntl.h>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <string_view>
#include <unistd.h>
#include <unordered_set>

namespace telos {

namespace {

using dendron::ErrorCode;
using dendron::synth::RepairDiagnostic;
using dendron::synth::SynthStage;

std::atomic<uint64_t> g_atomic_write_seq{1};

RepairDiagnostic make_manifest_diag(ErrorCode err_code,
                                    std::string code,
                                    std::string json_path,
                                    std::string message,
                                    std::string expected = {},
                                    std::string actual = {}) {
    RepairDiagnostic d;
    d.stage = SynthStage::Validate;
    d.error_code = err_code;
    d.code = std::move(code);
    d.json_path = std::move(json_path);
    d.message = std::move(message);
    d.expected = std::move(expected);
    d.actual = std::move(actual);
    return d;
}

bool path_is_strictly_within(const std::filesystem::path& root_canon,
                             const std::filesystem::path& candidate_canon) {
    auto root_it = root_canon.begin();
    auto cand_it = candidate_canon.begin();
    for (; root_it != root_canon.end(); ++root_it, ++cand_it) {
        if (cand_it == candidate_canon.end() || *root_it != *cand_it) {
            return false;
        }
    }
    return cand_it != candidate_canon.end();
}

std::string trim_line_end(std::string_view line) {
    while (!line.empty() &&
           (line.back() == '\r' || line.back() == '\n' || line.back() == ' ' || line.back() == '\t')) {
        line.remove_suffix(1);
    }
    while (!line.empty() && (line.front() == ' ' || line.front() == '\t')) {
        line.remove_prefix(1);
    }
    return std::string(line);
}

bool has_control_chars(std::string_view sv) noexcept {
    for (unsigned char c : sv) {
        if (c < 0x20u || c == 0x7Fu) {
            return true;
        }
    }
    return false;
}

std::vector<RepairDiagnostic> validate_manifest(const std::filesystem::path& workspace_root,
                                                const WorkspaceManifest& manifest) {
    std::vector<RepairDiagnostic> diags;
    if (manifest.schema_version != 1) {
        diags.push_back(make_manifest_diag(
            ErrorCode::DomainValidationFailed,
            "UnsupportedWorkspaceSchema",
            "$.schema_version",
            "Unsupported telos.workspace.json schema_version",
            "1",
            std::to_string(manifest.schema_version)));
    }
    if (manifest.workspace_name.empty()) {
        diags.push_back(make_manifest_diag(
            ErrorCode::MissingRequiredAttr,
            "EmptyWorkspaceName",
            "$.workspace_name",
            "workspace_name must not be empty",
            "non-empty string",
            ""));
    }
    if (manifest.default_format != "sexpr" && manifest.default_format != "json") {
        diags.push_back(make_manifest_diag(
            ErrorCode::DomainValidationFailed,
            "InvalidWorkspaceFormat",
            "$.default_format",
            "default_format must be 'sexpr' or 'json'",
            "sexpr | json",
            manifest.default_format));
    }
    if (manifest.build.opt_level != "O0" && manifest.build.opt_level != "O2" &&
        manifest.build.opt_level != "O3") {
        diags.push_back(make_manifest_diag(
            ErrorCode::DomainValidationFailed,
            "InvalidBuildOptLevel",
            "$.build.opt_level",
            "build.opt_level must be 'O0', 'O2', or 'O3'",
            "O0 | O2 | O3",
            manifest.build.opt_level));
    }
    if (manifest.build.artifact_kind != "exe" && manifest.build.artifact_kind != "lib" &&
        manifest.build.artifact_kind != "shared") {
        diags.push_back(make_manifest_diag(
            ErrorCode::DomainValidationFailed,
            "InvalidArtifactKind",
            "$.build.artifact_kind",
            "build.artifact_kind must be 'exe', 'lib', or 'shared'",
            "exe | lib | shared",
            manifest.build.artifact_kind));
    }

    std::unordered_set<std::string> seen_names;
    std::unordered_set<std::string> seen_paths;
    for (size_t i = 0; i < manifest.modules.size(); ++i) {
        const auto& mod = manifest.modules[i];
        const std::string base = "$.modules[" + std::to_string(i) + "]";
        if (mod.name.empty()) {
            diags.push_back(make_manifest_diag(
                ErrorCode::MissingRequiredAttr,
                "EmptyModuleName",
                base + ".name",
                "Module entry name must not be empty",
                "non-empty module name",
                ""));
        } else if (!is_valid_workspace_module_name(mod.name)) {
            diags.push_back(make_manifest_diag(
                ErrorCode::DomainValidationFailed,
                "InvalidModuleName",
                base + ".name",
                "Module name '" + mod.name + "' contains disallowed characters",
                "ASCII [A-Za-z0-9_-]+",
                mod.name));
        } else if (!seen_names.insert(mod.name).second) {
            diags.push_back(make_manifest_diag(
                ErrorCode::DuplicateDefinition,
                "DuplicateModuleName",
                base + ".name",
                "Duplicate module name '" + mod.name + "' in workspace manifest",
                "unique module name",
                mod.name));
        }

        std::filesystem::path resolved;
        if (!is_safe_workspace_relative_path(workspace_root, mod.path, &resolved)) {
            diags.push_back(make_manifest_diag(
                ErrorCode::DomainValidationFailed,
                "UnsafeModulePath",
                base + ".path",
                "Module path '" + mod.path + "' is invalid or escapes workspace root",
                "safe relative path inside workspace root",
                mod.path));
        } else {
            const std::string norm = resolved.lexically_normal().string();
            if (!seen_paths.insert(norm).second) {
                diags.push_back(make_manifest_diag(
                    ErrorCode::DuplicateDefinition,
                    "DuplicateModulePath",
                    base + ".path",
                    "Duplicate module path '" + mod.path + "' in workspace manifest",
                    "unique module path",
                    mod.path));
            }
        }
    }

    std::unordered_set<std::string> seen_dep_names;
    for (size_t i = 0; i < manifest.dependencies.size(); ++i) {
        const auto& dep = manifest.dependencies[i];
        const std::string base = "$.dependencies[" + std::to_string(i) + "]";
        if (dep.name.empty()) {
            diags.push_back(make_manifest_diag(
                ErrorCode::MissingRequiredAttr,
                "EmptyDependencyName",
                base + ".name",
                "Dependency entry name must not be empty",
                "valid Telos identifier",
                ""));
        } else if (!is_valid_workspace_dependency_name(dep.name)) {
            diags.push_back(make_manifest_diag(
                ErrorCode::DomainValidationFailed,
                "InvalidDependencyName",
                base + ".name",
                "Dependency name '" + dep.name + "' is not a valid Telos identifier",
                "ASCII [A-Za-z_][A-Za-z0-9_]*",
                dep.name));
        } else if (!seen_dep_names.insert(dep.name).second) {
            diags.push_back(make_manifest_diag(
                ErrorCode::DuplicateDefinition,
                "DuplicateDependencyName",
                base + ".name",
                "Duplicate dependency name '" + dep.name + "' in workspace manifest",
                "unique dependency name",
                dep.name));
        }

        if (!is_valid_workspace_dependency_path(dep.path)) {
            diags.push_back(make_manifest_diag(
                ErrorCode::DomainValidationFailed,
                "InvalidDependencyPath",
                base + ".path",
                "Dependency path '" + dep.path + "' must be non-empty without control characters",
                "non-empty path without NUL or control characters",
                dep.path));
        }
        if (has_control_chars(dep.git)) {
            diags.push_back(make_manifest_diag(
                ErrorCode::DomainValidationFailed,
                "InvalidDependencyGit",
                base + ".git",
                "Dependency git field must not contain control characters"));
        }
        if (has_control_chars(dep.rev)) {
            diags.push_back(make_manifest_diag(
                ErrorCode::DomainValidationFailed,
                "InvalidDependencyRev",
                base + ".rev",
                "Dependency rev field must not contain control characters"));
        }
    }

    return diags;
}

}  // namespace

bool is_valid_workspace_module_name(std::string_view module_name) noexcept {
    if (module_name.empty()) {
        return false;
    }
    for (unsigned char c : module_name) {
        const bool ok = (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') ||
                        (c >= '0' && c <= '9') || c == '_' || c == '-';
        if (!ok) {
            return false;
        }
    }
    return true;
}

bool is_valid_workspace_dependency_name(std::string_view dep_name) noexcept {
    if (dep_name.empty()) {
        return false;
    }
    const unsigned char first = static_cast<unsigned char>(dep_name[0]);
    const bool first_ok =
        (first >= 'A' && first <= 'Z') || (first >= 'a' && first <= 'z') || first == '_';
    if (!first_ok) {
        return false;
    }
    for (size_t i = 1; i < dep_name.size(); ++i) {
        const unsigned char c = static_cast<unsigned char>(dep_name[i]);
        const bool ok = (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') ||
                        (c >= '0' && c <= '9') || c == '_';
        if (!ok) {
            return false;
        }
    }
    return true;
}

bool is_valid_workspace_dependency_path(std::string_view dep_path) noexcept {
    if (dep_path.empty()) {
        return false;
    }
    return !has_control_chars(dep_path);
}

bool is_safe_workspace_relative_path(const std::filesystem::path& workspace_root,
                                     std::string_view rel_path,
                                     std::filesystem::path* resolved_out) {
    if (rel_path.empty() || rel_path.back() == '/') {
        return false;
    }
    if (rel_path.find('\0') != std::string_view::npos ||
        rel_path.find('\\') != std::string_view::npos) {
        return false;
    }

    const std::filesystem::path rel(rel_path);
    if (rel.is_absolute() || rel.has_root_name() || rel.has_root_directory()) {
        return false;
    }

    bool has_real_component = false;
    for (const auto& part : rel) {
        if (part == "..") {
            return false;
        }
        if (part == kWorkspaceStateDirName) {
            return false;
        }
        if (part != "." && !part.empty()) {
            has_real_component = true;
        }
    }
    if (!has_real_component) {
        return false;
    }

    const std::filesystem::path lex_norm = rel.lexically_normal();
    if (lex_norm.empty() || lex_norm == "." || lex_norm.is_absolute() ||
        lex_norm == kWorkspaceManifestFilename || lex_norm == kWorkspaceLockFilename) {
        return false;
    }
    for (const auto& part : lex_norm) {
        if (part == ".." || part == kWorkspaceStateDirName) {
            return false;
        }
    }

    std::error_code ec;
    const std::filesystem::path root_canon = std::filesystem::weakly_canonical(workspace_root, ec);
    if (ec) {
        return false;
    }
    const std::filesystem::path full_canon =
        std::filesystem::weakly_canonical(root_canon / lex_norm, ec);
    if (ec) {
        return false;
    }
    if (!path_is_strictly_within(root_canon, full_canon)) {
        return false;
    }

    // Re-check canonicalized relative path so symlinks into .telos_ws/, telos.workspace.json, or telos.lock fail closed
    const std::filesystem::path rel_canon = full_canon.lexically_relative(root_canon);
    if (rel_canon.empty() || rel_canon == "." || rel_canon == kWorkspaceManifestFilename ||
        rel_canon == kWorkspaceLockFilename) {
        return false;
    }
    for (const auto& part : rel_canon) {
        if (part.empty() || part == "." || part == ".." || part == kWorkspaceStateDirName) {
            return false;
        }
    }

    if (resolved_out != nullptr) {
        *resolved_out = full_canon;
    }
    return true;
}

WorkspaceIoResult write_file_atomic(const std::filesystem::path& path, std::string_view content) {
    std::error_code ec;
    const std::filesystem::path parent = path.parent_path();
    if (!parent.empty()) {
        std::filesystem::create_directories(parent, ec);
        if (ec) {
            return {false, "Failed to create directory '" + parent.string() + "': " + ec.message()};
        }
    }

    const uint64_t seq = g_atomic_write_seq.fetch_add(1, std::memory_order_relaxed);
    const std::filesystem::path tmp_path =
        parent / (path.filename().string() + ".tmp." + std::to_string(::getpid()) + "." +
                  std::to_string(seq));

    const int fd = ::open(tmp_path.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0644);
    if (fd < 0) {
        return {false, "Failed to open temp file '" + tmp_path.string() +
                           "': " + std::strerror(errno)};
    }

    const char* ptr = content.data();
    size_t remaining = content.size();
    while (remaining > 0) {
        const ssize_t written = ::write(fd, ptr, remaining);
        if (written < 0) {
            if (errno == EINTR) {
                continue;
            }
            const std::string err = std::strerror(errno);
            ::close(fd);
            std::filesystem::remove(tmp_path, ec);
            return {false, "Failed to write temp file '" + tmp_path.string() + "': " + err};
        }
        if (written == 0) {
            ::close(fd);
            std::filesystem::remove(tmp_path, ec);
            return {false, "Short zero-byte write to temp file '" + tmp_path.string() + "'"};
        }
        ptr += static_cast<size_t>(written);
        remaining -= static_cast<size_t>(written);
    }

    while (::fsync(fd) != 0) {
        if (errno == EINTR) {
            continue;
        }
        const std::string err = std::strerror(errno);
        ::close(fd);
        std::filesystem::remove(tmp_path, ec);
        return {false, "Failed to fsync temp file '" + tmp_path.string() + "': " + err};
    }

    if (::close(fd) != 0) {
        const std::string err = std::strerror(errno);
        std::filesystem::remove(tmp_path, ec);
        return {false, "Failed to close temp file '" + tmp_path.string() + "': " + err};
    }

    if (::rename(tmp_path.c_str(), path.c_str()) != 0) {
        const std::string err = std::strerror(errno);
        std::filesystem::remove(tmp_path, ec);
        return {false, "Failed to atomically rename '" + tmp_path.string() + "' to '" +
                           path.string() + "': " + err};
    }

    const std::filesystem::path dir_to_sync = parent.empty() ? std::filesystem::path(".") : parent;
    const int dir_fd = ::open(dir_to_sync.c_str(), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (dir_fd >= 0) {
        while (::fsync(dir_fd) != 0 && errno == EINTR) {
        }
        ::close(dir_fd);
    }

    return {true, {}};
}

WorkspaceIoResult ensure_gitignore_entry(const std::filesystem::path& workspace_root,
                                         std::string_view entry) {
    if (entry.empty()) {
        return {false, "gitignore entry must not be empty"};
    }

    const std::filesystem::path gitignore_path = workspace_root / ".gitignore";
    std::string target(entry);
    std::string target_no_slash = target;
    while (!target_no_slash.empty() && target_no_slash.back() == '/') {
        target_no_slash.pop_back();
    }

    std::string existing;
    std::error_code ec;
    if (std::filesystem::is_regular_file(gitignore_path, ec)) {
        std::ifstream ifs(gitignore_path, std::ios::binary);
        if (!ifs) {
            return {false, "Failed to open existing .gitignore for reading"};
        }
        std::ostringstream oss;
        oss << ifs.rdbuf();
        existing = oss.str();

        std::istringstream iss(existing);
        std::string line;
        while (std::getline(iss, line)) {
            const std::string trimmed = trim_line_end(line);
            if (trimmed == target || (!target_no_slash.empty() && trimmed == target_no_slash)) {
                return {true, {}};
            }
        }
    }

    std::string updated = existing;
    if (!updated.empty() && updated.back() != '\n') {
        updated.push_back('\n');
    }
    updated.append(target);
    updated.push_back('\n');
    return write_file_atomic(gitignore_path, updated);
}

ManifestResult load_workspace_manifest(const std::filesystem::path& workspace_root_or_file) {
    ManifestResult res;
    std::error_code ec;

    std::filesystem::path manifest_path = workspace_root_or_file;
    std::filesystem::path workspace_root = workspace_root_or_file;
    if (std::filesystem::is_directory(workspace_root_or_file, ec)) {
        manifest_path = workspace_root_or_file / kWorkspaceManifestFilename;
        workspace_root = workspace_root_or_file;
    } else if (manifest_path.filename() == kWorkspaceManifestFilename) {
        workspace_root = manifest_path.parent_path();
        if (workspace_root.empty()) {
            workspace_root = std::filesystem::current_path(ec);
        }
    } else {
        manifest_path = workspace_root_or_file / kWorkspaceManifestFilename;
        workspace_root = workspace_root_or_file;
    }

    if (!std::filesystem::is_regular_file(manifest_path, ec)) {
        res.error = "Workspace manifest not found at '" + manifest_path.string() + "'";
        res.diagnostics.push_back(make_manifest_diag(
            ErrorCode::MissingRequiredAttr,
            "WorkspaceManifestNotFound",
            "$",
            res.error,
            std::string(kWorkspaceManifestFilename),
            manifest_path.string()));
        return res;
    }

    std::ifstream ifs(manifest_path, std::ios::binary);
    if (!ifs) {
        res.error = "Failed to open workspace manifest '" + manifest_path.string() + "'";
        res.diagnostics.push_back(make_manifest_diag(
            ErrorCode::DomainValidationFailed,
            "WorkspaceManifestReadError",
            "$",
            res.error));
        return res;
    }

    nlohmann::json j;
    try {
        ifs >> j;
    } catch (const std::exception& e) {
        res.error = std::string("Invalid JSON in workspace manifest: ") + e.what();
        res.diagnostics.push_back(make_manifest_diag(
            ErrorCode::WireDecodeError,
            "InvalidWorkspaceManifestJson",
            "$",
            res.error));
        return res;
    }

    if (!j.is_object()) {
        res.error = "Workspace manifest root must be a JSON object";
        res.diagnostics.push_back(make_manifest_diag(
            ErrorCode::TypeMismatch,
            "InvalidWorkspaceManifestRoot",
            "$",
            res.error,
            "object",
            j.type_name()));
        return res;
    }

    WorkspaceManifest m;
    if (j.contains("schema_version")) {
        const auto& sv_j = j["schema_version"];
        if (!sv_j.is_number_unsigned() && !sv_j.is_number_integer()) {
            res.error = "schema_version must be an integer";
            res.diagnostics.push_back(make_manifest_diag(
                ErrorCode::TypeMismatch, "InvalidSchemaVersion", "$.schema_version", res.error));
            return res;
        }
        if (sv_j.is_number_unsigned()) {
            const uint64_t sv = sv_j.get<uint64_t>();
            if (sv != 1ULL) {
                res.error = "Unsupported telos.workspace.json schema_version";
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::DomainValidationFailed, "UnsupportedWorkspaceSchema",
                    "$.schema_version", res.error, "1", std::to_string(sv)));
                return res;
            }
            m.schema_version = 1u;
        } else {
            const int64_t sv = sv_j.get<int64_t>();
            if (sv != 1LL) {
                res.error = "Unsupported telos.workspace.json schema_version";
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::DomainValidationFailed, "UnsupportedWorkspaceSchema",
                    "$.schema_version", res.error, "1", std::to_string(sv)));
                return res;
            }
            m.schema_version = 1u;
        }
    } else {
        res.error = "Missing required 'schema_version' in telos.workspace.json";
        res.diagnostics.push_back(make_manifest_diag(
            ErrorCode::MissingRequiredAttr, "MissingSchemaVersion", "$.schema_version", res.error));
        return res;
    }

    if (j.contains("workspace_name")) {
        if (!j["workspace_name"].is_string()) {
            res.error = "workspace_name must be a string";
            res.diagnostics.push_back(make_manifest_diag(
                ErrorCode::TypeMismatch, "InvalidWorkspaceName", "$.workspace_name", res.error,
                "string", j["workspace_name"].type_name()));
            return res;
        }
        m.workspace_name = j["workspace_name"].get<std::string>();
    }
    if (j.contains("default_format")) {
        if (!j["default_format"].is_string()) {
            res.error = "default_format must be a string";
            res.diagnostics.push_back(make_manifest_diag(
                ErrorCode::TypeMismatch, "InvalidWorkspaceFormat", "$.default_format", res.error));
            return res;
        }
        m.default_format = j["default_format"].get<std::string>();
    }

    if (j.contains("modules")) {
        if (!j["modules"].is_array()) {
            res.error = "modules must be an array";
            res.diagnostics.push_back(make_manifest_diag(
                ErrorCode::TypeMismatch, "InvalidModulesList", "$.modules", res.error));
            return res;
        }
        for (size_t i = 0; i < j["modules"].size(); ++i) {
            const auto& entry_j = j["modules"][i];
            if (!entry_j.is_object() || !entry_j.contains("name") || !entry_j["name"].is_string() ||
                !entry_j.contains("path") || !entry_j["path"].is_string()) {
                res.error = "Each modules[] entry must be an object with string 'name' and 'path'";
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::TypeMismatch,
                    "InvalidModuleEntry",
                    "$.modules[" + std::to_string(i) + "]",
                    res.error));
                return res;
            }
            m.modules.push_back(WorkspaceModuleEntry{
                entry_j["name"].get<std::string>(),
                entry_j["path"].get<std::string>(),
            });
        }
    }

    if (j.contains("dependencies")) {
        if (!j["dependencies"].is_array()) {
            res.error = "dependencies must be an array";
            res.diagnostics.push_back(make_manifest_diag(
                ErrorCode::TypeMismatch, "InvalidDependenciesList", "$.dependencies", res.error));
            return res;
        }
        for (size_t i = 0; i < j["dependencies"].size(); ++i) {
            const auto& entry_j = j["dependencies"][i];
            const std::string base = "$.dependencies[" + std::to_string(i) + "]";
            if (!entry_j.is_object() || !entry_j.contains("name") || !entry_j["name"].is_string() ||
                !entry_j.contains("path") || !entry_j["path"].is_string()) {
                res.error =
                    "Each dependencies[] entry must be an object with string 'name' and 'path'";
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::TypeMismatch, "InvalidDependencyEntry", base, res.error));
                return res;
            }
            for (auto it = entry_j.begin(); it != entry_j.end(); ++it) {
                const std::string& k = it.key();
                if (k != "name" && k != "path" && k != "git" && k != "rev") {
                    res.error = "Unknown field '" + k + "' in dependencies[] entry";
                    res.diagnostics.push_back(make_manifest_diag(
                        ErrorCode::DomainValidationFailed, "UnknownDependencyField",
                        base + "." + k, res.error));
                    return res;
                }
            }
            WorkspaceDependency dep;
            dep.name = entry_j["name"].get<std::string>();
            dep.path = entry_j["path"].get<std::string>();
            if (entry_j.contains("git")) {
                if (!entry_j["git"].is_string()) {
                    res.error = "dependencies[].git must be a string";
                    res.diagnostics.push_back(make_manifest_diag(
                        ErrorCode::TypeMismatch, "InvalidDependencyGit", base + ".git", res.error));
                    return res;
                }
                dep.git = entry_j["git"].get<std::string>();
            }
            if (entry_j.contains("rev")) {
                if (!entry_j["rev"].is_string()) {
                    res.error = "dependencies[].rev must be a string";
                    res.diagnostics.push_back(make_manifest_diag(
                        ErrorCode::TypeMismatch, "InvalidDependencyRev", base + ".rev", res.error));
                    return res;
                }
                dep.rev = entry_j["rev"].get<std::string>();
            }
            m.dependencies.push_back(std::move(dep));
        }
    }

    if (j.contains("build")) {
        if (!j["build"].is_object()) {
            res.error = "build must be an object";
            res.diagnostics.push_back(make_manifest_diag(
                ErrorCode::TypeMismatch, "InvalidBuildConfig", "$.build", res.error));
            return res;
        }
        const auto& bj = j["build"];
        if (bj.contains("opt_level")) {
            if (!bj["opt_level"].is_string()) {
                res.error = "build.opt_level must be a string";
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::TypeMismatch, "InvalidBuildOptLevel", "$.build.opt_level", res.error,
                    "string", bj["opt_level"].type_name()));
                return res;
            }
            m.build.opt_level = bj["opt_level"].get<std::string>();
        }
        if (bj.contains("cpu")) {
            if (!bj["cpu"].is_string()) {
                res.error = "build.cpu must be a string";
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::TypeMismatch, "InvalidBuildCpu", "$.build.cpu", res.error,
                    "string", bj["cpu"].type_name()));
                return res;
            }
            m.build.cpu = bj["cpu"].get<std::string>();
        }
        if (bj.contains("artifact_kind")) {
            if (!bj["artifact_kind"].is_string()) {
                res.error = "build.artifact_kind must be a string";
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::TypeMismatch, "InvalidArtifactKind", "$.build.artifact_kind",
                    res.error, "string", bj["artifact_kind"].type_name()));
                return res;
            }
            m.build.artifact_kind = bj["artifact_kind"].get<std::string>();
        }
        if (bj.contains("lto")) {
            if (!bj["lto"].is_boolean()) {
                res.error = "build.lto must be a boolean";
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::TypeMismatch, "InvalidBuildLto", "$.build.lto",
                    res.error, "boolean", bj["lto"].type_name()));
                return res;
            }
            m.build.lto = bj["lto"].get<bool>();
        }
        auto parse_str_array = [&](const char* key, const char* code,
                                   std::vector<std::string>& dest) -> bool {
            if (!bj.contains(key)) return true;
            if (!bj[key].is_array()) {
                res.error = std::string("build.") + key + " must be an array of strings";
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::TypeMismatch, code, std::string("$.build.") + key, res.error));
                return false;
            }
            for (size_t i = 0; i < bj[key].size(); ++i) {
                if (!bj[key][i].is_string() || bj[key][i].get<std::string>().empty()) {
                    res.error = std::string("build.") + key + "[" + std::to_string(i) +
                                "] must be a non-empty string";
                    res.diagnostics.push_back(make_manifest_diag(
                        ErrorCode::TypeMismatch, code,
                        std::string("$.build.") + key + "[" + std::to_string(i) + "]", res.error));
                    return false;
                }
                dest.push_back(bj[key][i].get<std::string>());
            }
            return true;
        };
        if (!parse_str_array("link_libs", "InvalidBuildLinkLibs", m.build.link_libs) ||
            !parse_str_array("link_dirs", "InvalidBuildLinkDirs", m.build.link_dirs) ||
            !parse_str_array("pkg_config", "InvalidBuildPkgConfig", m.build.pkg_config) ||
            !parse_str_array("extra_objs", "InvalidBuildExtraObjs", m.build.extra_objs)) {
            return res;
        }
    }

    auto diags = validate_manifest(workspace_root, m);
    if (!diags.empty()) {
        res.error = diags.front().message;
        res.diagnostics = std::move(diags);
        return res;
    }

    res.ok = true;
    res.manifest = std::move(m);
    return res;
}

WorkspaceIoResult save_workspace_manifest_atomic(const std::filesystem::path& workspace_root,
                                                 const WorkspaceManifest& manifest) {
    auto diags = validate_manifest(workspace_root, manifest);
    if (!diags.empty()) {
        return {false, diags.front().message};
    }

    nlohmann::json j = nlohmann::json::object();
    j["schema_version"] = manifest.schema_version;
    j["workspace_name"] = manifest.workspace_name;
    j["default_format"] = manifest.default_format;

    nlohmann::json mods = nlohmann::json::array();
    for (const auto& entry : manifest.modules) {
        mods.push_back(nlohmann::json{
            {"name", entry.name},
            {"path", entry.path},
        });
    }
    j["modules"] = std::move(mods);
    if (!manifest.dependencies.empty()) {
        nlohmann::json deps = nlohmann::json::array();
        for (const auto& dep : manifest.dependencies) {
            nlohmann::json dj = nlohmann::json::object();
            dj["name"] = dep.name;
            dj["path"] = dep.path;
            if (!dep.git.empty()) {
                dj["git"] = dep.git;
            }
            if (!dep.rev.empty()) {
                dj["rev"] = dep.rev;
            }
            deps.push_back(std::move(dj));
        }
        j["dependencies"] = std::move(deps);
    }
    nlohmann::json build_j = {
        {"opt_level", manifest.build.opt_level},
        {"cpu", manifest.build.cpu},
        {"artifact_kind", manifest.build.artifact_kind},
    };
    if (manifest.build.lto) {
        build_j["lto"] = true;
    }
    if (!manifest.build.link_libs.empty()) {
        build_j["link_libs"] = manifest.build.link_libs;
    }
    if (!manifest.build.link_dirs.empty()) {
        build_j["link_dirs"] = manifest.build.link_dirs;
    }
    if (!manifest.build.pkg_config.empty()) {
        build_j["pkg_config"] = manifest.build.pkg_config;
    }
    if (!manifest.build.extra_objs.empty()) {
        build_j["extra_objs"] = manifest.build.extra_objs;
    }
    j["build"] = std::move(build_j);

    std::string serialized = j.dump(2);
    serialized.push_back('\n');
    return write_file_atomic(workspace_root / kWorkspaceManifestFilename, serialized);
}

std::string serialize_workspace_lockfile(const WorkspaceLockfile& lockfile) {
    nlohmann::ordered_json j = nlohmann::ordered_json::object();
    j["schema_version"] = lockfile.schema_version;
    j["workspace_name"] = lockfile.workspace_name;

    std::vector<LockfileDependencyEntry> sorted_deps = lockfile.dependencies;
    std::sort(sorted_deps.begin(), sorted_deps.end(),
              [](const LockfileDependencyEntry& a, const LockfileDependencyEntry& b) {
                  if (a.name != b.name) return a.name < b.name;
                  if (a.path != b.path) return a.path < b.path;
                  return a.workspace_sha256 < b.workspace_sha256;
              });

    nlohmann::ordered_json deps_j = nlohmann::ordered_json::array();
    for (auto& dep : sorted_deps) {
        std::sort(dep.modules.begin(), dep.modules.end(),
                  [](const LockfileModuleEntry& a, const LockfileModuleEntry& b) {
                      if (a.name != b.name) return a.name < b.name;
                      return a.path < b.path;
                  });
        nlohmann::ordered_json dj = nlohmann::ordered_json::object();
        dj["name"] = dep.name;
        dj["path"] = dep.path;
        dj["git"] = dep.git;
        dj["rev"] = dep.rev;
        dj["workspace_sha256"] = dep.workspace_sha256;
        dj["interface_sha256"] = dep.interface_sha256;

        nlohmann::ordered_json mods_j = nlohmann::ordered_json::array();
        for (const auto& mod : dep.modules) {
            nlohmann::ordered_json mj = nlohmann::ordered_json::object();
            mj["name"] = mod.name;
            mj["path"] = mod.path;
            mj["module_sha256"] = mod.module_sha256;
            mj["interface_sha256"] = mod.interface_sha256;
            mods_j.push_back(std::move(mj));
        }
        dj["modules"] = std::move(mods_j);
        deps_j.push_back(std::move(dj));
    }
    j["dependencies"] = std::move(deps_j);

    std::string out = j.dump(2);
    out.push_back('\n');
    return out;
}

WorkspaceLockResult load_workspace_lockfile(const std::filesystem::path& lockfile_path) {
    WorkspaceLockResult res;
    res.lockfile_path = lockfile_path;

    std::error_code ec;
    if (!std::filesystem::is_regular_file(lockfile_path, ec)) {
        res.error = "Workspace lockfile not found at '" + lockfile_path.string() + "'";
        res.diagnostics.push_back(make_manifest_diag(
            ErrorCode::MissingRequiredAttr,
            "LockfileNotFound",
            "$",
            res.error,
            std::string(kWorkspaceLockFilename),
            lockfile_path.string()));
        return res;
    }

    std::ifstream ifs(lockfile_path, std::ios::binary);
    if (!ifs) {
        res.error = "Failed to open workspace lockfile '" + lockfile_path.string() + "'";
        res.diagnostics.push_back(make_manifest_diag(
            ErrorCode::DomainValidationFailed, "LockfileReadError", "$", res.error));
        return res;
    }

    nlohmann::json j;
    try {
        ifs >> j;
    } catch (const std::exception& e) {
        res.error = std::string("Invalid JSON in telos.lock: ") + e.what();
        res.diagnostics.push_back(make_manifest_diag(
            ErrorCode::WireDecodeError, "InvalidLockfileJson", "$", res.error));
        return res;
    }

    if (!j.is_object()) {
        res.error = "telos.lock root must be a JSON object";
        res.diagnostics.push_back(make_manifest_diag(
            ErrorCode::TypeMismatch, "InvalidLockfileRoot", "$", res.error,
            "object", j.type_name()));
        return res;
    }

    for (auto it = j.begin(); it != j.end(); ++it) {
        const std::string& k = it.key();
        if (k != "schema_version" && k != "workspace_name" && k != "dependencies") {
            res.error = "Unknown field '" + k + "' in telos.lock root";
            res.diagnostics.push_back(make_manifest_diag(
                ErrorCode::DomainValidationFailed, "UnknownLockfileField",
                "$." + k, res.error));
            return res;
        }
    }

    WorkspaceLockfile lf;
    if (!j.contains("schema_version") ||
        (!j["schema_version"].is_number_unsigned() && !j["schema_version"].is_number_integer())) {
        res.error = "telos.lock missing integer 'schema_version'";
        res.diagnostics.push_back(make_manifest_diag(
            ErrorCode::MissingRequiredAttr, "InvalidLockfileSchema", "$.schema_version", res.error));
        return res;
    }
    if (j["schema_version"].is_number_unsigned()) {
        const uint64_t sv = j["schema_version"].get<uint64_t>();
        if (sv != 1ULL) {
            res.error = "Unsupported telos.lock schema_version";
            res.diagnostics.push_back(make_manifest_diag(
                ErrorCode::DomainValidationFailed, "UnsupportedLockfileSchema",
                "$.schema_version", res.error, "1", std::to_string(sv)));
            return res;
        }
        lf.schema_version = 1u;
    } else {
        const int64_t sv = j["schema_version"].get<int64_t>();
        if (sv != 1LL) {
            res.error = "Unsupported telos.lock schema_version";
            res.diagnostics.push_back(make_manifest_diag(
                ErrorCode::DomainValidationFailed, "UnsupportedLockfileSchema",
                "$.schema_version", res.error, "1", std::to_string(sv)));
            return res;
        }
        lf.schema_version = 1u;
    }

    if (!j.contains("workspace_name") || !j["workspace_name"].is_string()) {
        res.error = "telos.lock missing string 'workspace_name'";
        res.diagnostics.push_back(make_manifest_diag(
            ErrorCode::TypeMismatch, "InvalidLockfileWorkspaceName", "$.workspace_name", res.error));
        return res;
    }
    lf.workspace_name = j["workspace_name"].get<std::string>();

    if (!j.contains("dependencies") || !j["dependencies"].is_array()) {
        res.error = "telos.lock missing array 'dependencies'";
        res.diagnostics.push_back(make_manifest_diag(
            ErrorCode::TypeMismatch, "InvalidLockfileDependencies", "$.dependencies", res.error));
        return res;
    }

    for (size_t i = 0; i < j["dependencies"].size(); ++i) {
        const auto& dj = j["dependencies"][i];
        const std::string base = "$.dependencies[" + std::to_string(i) + "]";
        if (!dj.is_object() ||
            !dj.contains("name") || !dj["name"].is_string() ||
            !dj.contains("path") || !dj["path"].is_string() ||
            !dj.contains("workspace_sha256") || !dj["workspace_sha256"].is_string() ||
            !dj.contains("interface_sha256") || !dj["interface_sha256"].is_string() ||
            !dj.contains("modules") || !dj["modules"].is_array()) {
            res.error = "Malformed dependency entry in telos.lock at " + base;
            res.diagnostics.push_back(make_manifest_diag(
                ErrorCode::TypeMismatch, "InvalidLockfileDependency", base, res.error));
            return res;
        }
        for (auto it = dj.begin(); it != dj.end(); ++it) {
            const std::string& k = it.key();
            if (k != "name" && k != "path" && k != "git" && k != "rev" &&
                k != "workspace_sha256" && k != "interface_sha256" && k != "modules") {
                res.error = "Unknown field '" + k + "' in telos.lock dependency at " + base;
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::DomainValidationFailed, "UnknownLockfileField",
                    base + "." + k, res.error));
                return res;
            }
        }
        LockfileDependencyEntry dep;
        dep.name = dj["name"].get<std::string>();
        dep.path = dj["path"].get<std::string>();
        if (dj.contains("git")) {
            if (!dj["git"].is_string()) {
                res.error = "telos.lock dependency 'git' must be a string";
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::TypeMismatch, "InvalidLockfileDependency", base + ".git", res.error));
                return res;
            }
            dep.git = dj["git"].get<std::string>();
        }
        if (dj.contains("rev")) {
            if (!dj["rev"].is_string()) {
                res.error = "telos.lock dependency 'rev' must be a string";
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::TypeMismatch, "InvalidLockfileDependency", base + ".rev", res.error));
                return res;
            }
            dep.rev = dj["rev"].get<std::string>();
        }
        dep.workspace_sha256 = dj["workspace_sha256"].get<std::string>();
        dep.interface_sha256 = dj["interface_sha256"].get<std::string>();

        for (size_t k = 0; k < dj["modules"].size(); ++k) {
            const auto& mj = dj["modules"][k];
            const std::string mbase = base + ".modules[" + std::to_string(k) + "]";
            if (!mj.is_object() ||
                !mj.contains("name") || !mj["name"].is_string() ||
                !mj.contains("path") || !mj["path"].is_string() ||
                !mj.contains("module_sha256") || !mj["module_sha256"].is_string() ||
                !mj.contains("interface_sha256") || !mj["interface_sha256"].is_string()) {
                res.error = "Malformed module entry in telos.lock at " + mbase;
                res.diagnostics.push_back(make_manifest_diag(
                    ErrorCode::TypeMismatch, "InvalidLockfileModule", mbase, res.error));
                return res;
            }
            for (auto it = mj.begin(); it != mj.end(); ++it) {
                const std::string& k = it.key();
                if (k != "name" && k != "path" && k != "module_sha256" &&
                    k != "interface_sha256") {
                    res.error = "Unknown field '" + k + "' in telos.lock module at " + mbase;
                    res.diagnostics.push_back(make_manifest_diag(
                        ErrorCode::DomainValidationFailed, "UnknownLockfileField",
                        mbase + "." + k, res.error));
                    return res;
                }
            }
            dep.modules.push_back(LockfileModuleEntry{
                mj["name"].get<std::string>(),
                mj["path"].get<std::string>(),
                mj["module_sha256"].get<std::string>(),
                mj["interface_sha256"].get<std::string>(),
            });
        }
        lf.dependencies.push_back(std::move(dep));
    }

    res.ok = true;
    res.lockfile = std::move(lf);
    return res;
}

std::optional<std::filesystem::path> find_workspace_root(const std::filesystem::path& start_dir) {
    std::error_code ec;
    std::filesystem::path cur = std::filesystem::weakly_canonical(start_dir, ec);
    if (ec) {
        cur = start_dir;
    }
    if (std::filesystem::is_regular_file(cur, ec)) {
        cur = cur.parent_path();
    }

    while (!cur.empty()) {
        if (std::filesystem::is_regular_file(cur / kWorkspaceManifestFilename, ec)) {
            return cur;
        }
        const std::filesystem::path parent = cur.parent_path();
        if (parent == cur) {
            break;
        }
        cur = parent;
    }
    return std::nullopt;
}

}  // namespace telos
