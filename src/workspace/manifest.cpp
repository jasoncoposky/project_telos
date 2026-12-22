#include "telos/workspace.hpp"

#include <nlohmann/json.hpp>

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
    if (manifest.build.artifact_kind != "exe" && manifest.build.artifact_kind != "lib") {
        diags.push_back(make_manifest_diag(
            ErrorCode::DomainValidationFailed,
            "InvalidArtifactKind",
            "$.build.artifact_kind",
            "build.artifact_kind must be 'exe' or 'lib'",
            "exe | lib",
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
        lex_norm == kWorkspaceManifestFilename) {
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

    // Re-check canonicalized relative path so symlinks into .telos_ws/ or telos.workspace.json fail closed
    const std::filesystem::path rel_canon = full_canon.lexically_relative(root_canon);
    if (rel_canon.empty() || rel_canon == "." || rel_canon == kWorkspaceManifestFilename) {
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
    j["build"] = nlohmann::json{
        {"opt_level", manifest.build.opt_level},
        {"cpu", manifest.build.cpu},
        {"artifact_kind", manifest.build.artifact_kind},
    };

    std::string serialized = j.dump(2);
    serialized.push_back('\n');
    return write_file_atomic(workspace_root / kWorkspaceManifestFilename, serialized);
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
