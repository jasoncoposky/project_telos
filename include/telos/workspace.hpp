#pragma once

#include "telos/ir.hpp"
#include "telos/module_index.hpp"
#include "telos/refactor.hpp"
#include "telos/vc_prover.hpp"
#include "telos/verifier.hpp"

#include "dendron/synth.hpp"

#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace telos {

inline constexpr std::string_view kWorkspaceManifestFilename = "telos.workspace.json";
inline constexpr std::string_view kWorkspaceLockFilename = "telos.lock";
inline constexpr std::string_view kWorkspaceStateDirName = ".telos_ws";

struct WorkspaceBuildConfig {
    std::string opt_level = "O2";
    std::string cpu = "generic";
    std::string artifact_kind = "exe";  // "exe" | "lib" | "shared"
    bool lto = false;
    std::vector<std::string> link_libs;
    std::vector<std::string> link_dirs;
    std::vector<std::string> pkg_config;
    std::vector<std::string> extra_objs;

    bool operator==(const WorkspaceBuildConfig&) const = default;
};

struct WorkspaceModuleEntry {
    std::string name;
    std::string path;

    bool operator==(const WorkspaceModuleEntry&) const = default;
};

struct WorkspaceDependency {
    std::string name;
    std::string path;
    std::string git;
    std::string rev;

    bool operator==(const WorkspaceDependency&) const = default;
};

struct WorkspaceManifest {
    uint32_t schema_version = 1;
    std::string workspace_name;
    std::string default_format = "sexpr";  // "sexpr" | "json"
    std::vector<WorkspaceModuleEntry> modules;
    std::vector<WorkspaceDependency> dependencies;
    WorkspaceBuildConfig build;

    bool operator==(const WorkspaceManifest&) const = default;
};

struct LockfileModuleEntry {
    std::string name;
    std::string path;
    std::string module_sha256;
    std::string interface_sha256;

    bool operator==(const LockfileModuleEntry&) const = default;
};

struct LockfileDependencyEntry {
    std::string name;
    std::string path;
    std::string git;
    std::string rev;
    std::string workspace_sha256;
    std::string interface_sha256;
    std::vector<LockfileModuleEntry> modules;

    bool operator==(const LockfileDependencyEntry&) const = default;
};

struct WorkspaceLockfile {
    uint32_t schema_version = 1;
    std::string workspace_name;
    std::vector<LockfileDependencyEntry> dependencies;

    bool operator==(const WorkspaceLockfile&) const = default;
};

struct WorkspaceLockResult {
    bool ok = false;
    bool up_to_date = false;
    bool written = false;
    std::filesystem::path lockfile_path;
    WorkspaceLockfile lockfile;
    std::string error;
    std::vector<std::string> mismatches;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

struct ResolvedDependencyModule {
    std::string name;
    std::string rel_path;
    std::filesystem::path abs_path;
    std::string source_sha256;
    std::string module_sha256;
    std::string interface_sha256;
};

struct ResolvedDependencyWorkspace {
    std::string name;
    std::string declared_path;
    std::string git;
    std::string rev;
    std::filesystem::path root_dir;
    std::string workspace_name;
    std::string workspace_sha256;
    std::string interface_sha256;
    std::vector<ResolvedDependencyModule> modules;
};

struct WorkspaceIoResult {
    bool ok = false;
    std::string error;
};

struct ManifestResult {
    bool ok = false;
    WorkspaceManifest manifest;
    std::string error;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

[[nodiscard]] bool is_valid_workspace_module_name(std::string_view module_name) noexcept;

[[nodiscard]] bool is_valid_workspace_dependency_name(std::string_view dep_name) noexcept;

[[nodiscard]] bool is_valid_workspace_dependency_path(std::string_view dep_path) noexcept;

[[nodiscard]] bool is_safe_workspace_relative_path(
    const std::filesystem::path& workspace_root,
    std::string_view rel_path,
    std::filesystem::path* resolved_out = nullptr);

[[nodiscard]] ManifestResult load_workspace_manifest(
    const std::filesystem::path& workspace_root_or_file);

[[nodiscard]] WorkspaceIoResult save_workspace_manifest_atomic(
    const std::filesystem::path& workspace_root,
    const WorkspaceManifest& manifest);

[[nodiscard]] std::string serialize_workspace_lockfile(const WorkspaceLockfile& lockfile);

[[nodiscard]] WorkspaceLockResult load_workspace_lockfile(
    const std::filesystem::path& lockfile_path);

[[nodiscard]] std::optional<std::filesystem::path> find_workspace_root(
    const std::filesystem::path& start_dir = std::filesystem::current_path());

[[nodiscard]] WorkspaceIoResult write_file_atomic(
    const std::filesystem::path& path,
    std::string_view content);

[[nodiscard]] WorkspaceIoResult ensure_gitignore_entry(
    const std::filesystem::path& workspace_root,
    std::string_view entry = ".telos_ws/");

struct WorkspaceBlastRadius {
    std::vector<std::string> added_modules;
    std::vector<std::string> modified_modules;
    std::vector<std::string> removed_modules;
    std::vector<std::string> dirty_modules;
    std::vector<std::string> affected_symbol_ids;
    size_t forward_slice_nodes = 0;
    size_t backward_slice_nodes = 0;
};

struct WorkspaceStatus {
    std::filesystem::path root_dir;
    std::string workspace_name;
    std::string default_format;
    uint64_t epoch = 0;
    std::vector<std::string> topological_order;
    std::unordered_map<std::string, std::string> module_source_hashes;
    std::unordered_map<std::string, std::string> module_interface_hashes;
    std::vector<std::string> dirty_modules;
    size_t proof_cache_entries = 0;
    size_t obj_cache_entries = 0;
    size_t symbol_count = 0;
    size_t graph_nodes = 0;
    size_t graph_edges = 0;
    std::string store_backend;
};

struct WorkspaceSyncResult {
    bool ok = false;
    bool rebuilt_store = false;
    std::vector<std::string> synced_modules;
    std::vector<std::string> removed_modules;
    std::vector<std::string> dirty_modules;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

struct WorkspacePatchOutcome {
    bool ok = false;
    bool committed = false;
    bool dry_run = false;
    std::optional<VerifiedWorkspace> verified;
    std::optional<TelosVerificationReport> report;
    WorkspaceBlastRadius blast_radius;
    size_t proof_cache_hits = 0;
    size_t proof_cache_misses = 0;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

enum class RefactorOpKind : uint8_t {
    RenameSymbol,
    MoveSymbol,
    ExtractFunction,
    InlineFunction,
    DeadCodeElim,
    ModRefCluster,
};

struct RefactorRequest {
    RefactorOpKind op = RefactorOpKind::RenameSymbol;
    RenameSymbolRequest rename;
    MoveSymbolRequest move;
    ExtractFunctionRequest extract;
    InlineFunctionRequest inline_fn;
    DeadCodeElimRequest dce;
    size_t min_cluster_size = 2;

    [[nodiscard]] static RefactorRequest make_rename(RenameSymbolRequest r) {
        RefactorRequest req;
        req.op = RefactorOpKind::RenameSymbol;
        req.rename = std::move(r);
        return req;
    }

    [[nodiscard]] static RefactorRequest make_move(MoveSymbolRequest r) {
        RefactorRequest req;
        req.op = RefactorOpKind::MoveSymbol;
        req.move = std::move(r);
        return req;
    }

    [[nodiscard]] static RefactorRequest make_extract(ExtractFunctionRequest r) {
        RefactorRequest req;
        req.op = RefactorOpKind::ExtractFunction;
        req.extract = std::move(r);
        return req;
    }

    [[nodiscard]] static RefactorRequest make_inline(InlineFunctionRequest r) {
        RefactorRequest req;
        req.op = RefactorOpKind::InlineFunction;
        req.inline_fn = std::move(r);
        return req;
    }

    [[nodiscard]] static RefactorRequest make_dce(DeadCodeElimRequest r = {}) {
        RefactorRequest req;
        req.op = RefactorOpKind::DeadCodeElim;
        req.dce = std::move(r);
        return req;
    }

    [[nodiscard]] static RefactorRequest make_modref_cluster(size_t min_size = 2) {
        RefactorRequest req;
        req.op = RefactorOpKind::ModRefCluster;
        req.min_cluster_size = min_size;
        return req;
    }
};

struct WorkspaceRefactorOutcome {
    bool ok = false;
    bool committed = false;
    bool dry_run = false;
    std::vector<std::string> summary;
    std::vector<ClusterRecommendation> clusters;
    WorkspaceBlastRadius blast_radius;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

// ============================================================================
// Abstract persistent store interface (isolates l3kvg::Engine from public API)
// ============================================================================

struct StoredWorkspaceMeta {
    uint32_t schema_version = 1;
    std::string telos_version;
    std::string manifest_sha256;
    uint64_t epoch = 0;
    std::vector<std::string> topological_order;
};

struct StoredModuleRecord {
    std::string module_name;
    std::string rel_path;
    std::string source_sha256;
    std::string interface_sha256;
    std::vector<uint8_t> lite3_blob;
};

struct StoredSymbolRecord {
    std::string module_name;
    std::string symbol_id;
    std::string kind;  // "fn" | "struct" | "enum" | "global" | "extern"
    std::string name;
    Visibility visibility = Visibility::Private;
    uint64_t node_id = 0;
    std::string body_sha256;

    bool operator==(const StoredSymbolRecord&) const = default;
};

struct StoredObjCacheRecord {
    std::string module_name;
    std::string obj_cache_key;
    std::string rel_obj_path;
    std::string opt_level;
    std::string cpu;
};

struct StoredGraphNode {
    uint64_t node_id = 0;
    std::string module_name;
    std::string kind;
    std::string symbol_id;
    std::string json_path;
};

struct StoredGraphEdge {
    uint64_t src_id = 0;
    uint64_t dst_id = 0;
    std::string label;
    double weight = 1.0;
};

struct WorkspaceCdcPort {
    std::string id;
    std::string label;
    std::string data_type;
};

struct WorkspaceCdcBlock {
    std::string op;
    std::string color;
    std::vector<std::string> args;
    int depth = 0;
};

struct WorkspaceCdcNode {
    uint64_t node_id = 0;
    std::string id;
    std::string parent_id;
    int level = 0;
    std::string kind;
    std::string title;
    std::string subtitle;
    std::string status;
    std::string agent;
    std::vector<std::string> badges;
    std::vector<WorkspaceCdcPort> inputs;
    std::vector<WorkspaceCdcPort> outputs;
    std::vector<WorkspaceCdcBlock> blocks;
    std::vector<std::pair<std::string, std::string>> props;
};

struct WorkspaceCdcEdge {
    uint64_t src_id = 0;
    uint64_t dst_id = 0;
    std::string id;
    std::string source;
    std::string target;
    std::string label;
    std::string kind;
};

class IWorkspaceStore : public IVcProofCache {
public:
    ~IWorkspaceStore() override = default;

    [[nodiscard]] virtual std::string backend_name() const = 0;

    [[nodiscard]] virtual std::optional<StoredWorkspaceMeta> load_meta() const = 0;
    virtual void save_meta(const StoredWorkspaceMeta& meta) = 0;

    [[nodiscard]] virtual std::optional<StoredModuleRecord> load_module(
        std::string_view module_name) const = 0;
    [[nodiscard]] virtual std::vector<StoredModuleRecord> list_modules() const = 0;
    virtual void save_module(const StoredModuleRecord& rec) = 0;
    virtual void remove_module(std::string_view module_name) = 0;

    [[nodiscard]] virtual std::vector<StoredSymbolRecord> list_symbols() const = 0;
    virtual void replace_module_symbols(
        std::string_view module_name,
        const std::vector<StoredSymbolRecord>& symbols) = 0;
    virtual void remove_module_symbols(std::string_view module_name) = 0;

    [[nodiscard]] virtual size_t count_proof_entries() const = 0;

    [[nodiscard]] virtual std::optional<StoredObjCacheRecord> load_obj_cache(
        std::string_view module_name) const = 0;
    virtual void save_obj_cache(const StoredObjCacheRecord& rec) = 0;
    virtual void remove_obj_cache(std::string_view module_name) = 0;
    [[nodiscard]] virtual size_t count_obj_entries() const = 0;

    virtual void replace_graph(const std::vector<StoredGraphNode>& nodes,
                               const std::vector<StoredGraphEdge>& edges) = 0;
    [[nodiscard]] virtual size_t graph_node_count() const = 0;
    [[nodiscard]] virtual size_t graph_edge_count() const = 0;

    [[nodiscard]] virtual bool is_cdc_enabled() const { return false; }
    [[nodiscard]] virtual std::string cdc_endpoint() const { return {}; }
    virtual void publish_cdc_node(const WorkspaceCdcNode& /*node*/) {}
    virtual void publish_cdc_node_del(uint64_t /*node_id*/, std::string_view /*id*/) {}
    virtual void publish_cdc_edge(const WorkspaceCdcEdge& /*edge*/) {}
    virtual void publish_cdc_kv(std::string_view /*key*/, std::string_view /*json_payload*/) {}

    virtual void flush() = 0;
};

struct WorkspaceStoreOpenResult {
    bool ok = false;
    std::unique_ptr<IWorkspaceStore> store;
    std::string error;
};

[[nodiscard]] WorkspaceStoreOpenResult make_l3kvg_workspace_store(
    const std::filesystem::path& db_dir,
    std::string_view cdc_pub_endpoint = {});

// ============================================================================
// Persistent transactional TelosWorkspace
// ============================================================================

class TelosWorkspace;

struct WorkspaceOpenResult {
    bool ok = false;
    std::unique_ptr<TelosWorkspace> workspace;
    WorkspaceSyncResult sync_result;
    std::string error;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

class TelosWorkspace {
public:
    ~TelosWorkspace();

    TelosWorkspace(const TelosWorkspace&) = delete;
    TelosWorkspace& operator=(const TelosWorkspace&) = delete;

    [[nodiscard]] static WorkspaceOpenResult init(
        const std::filesystem::path& dir,
        std::string workspace_name,
        std::string default_format = "sexpr");

    [[nodiscard]] static WorkspaceOpenResult open(const std::filesystem::path& dir);

    [[nodiscard]] static WorkspaceOpenResult open_with_store(
        const std::filesystem::path& dir,
        std::unique_ptr<IWorkspaceStore> store);

    [[nodiscard]] WorkspaceSyncResult sync(bool force_rebuild = false);

    [[nodiscard]] WorkspaceStatus status() const;
    [[nodiscard]] std::vector<StoredSymbolRecord> stored_symbols() const;
    [[nodiscard]] const WorkspaceManifest& manifest() const noexcept { return manifest_; }
    [[nodiscard]] const std::filesystem::path& root_dir() const noexcept { return root_dir_; }
    [[nodiscard]] bool is_cdc_enabled() const noexcept {
        return store_ && store_->is_cdc_enabled();
    }
    [[nodiscard]] std::string cdc_endpoint() const {
        return store_ ? store_->cdc_endpoint() : std::string{};
    }
    [[nodiscard]] const std::vector<TelosModule>& modules() const noexcept { return modules_; }
    [[nodiscard]] const std::vector<ResolvedDependencyWorkspace>& resolved_dependencies() const noexcept {
        return resolved_dependencies_;
    }
    [[nodiscard]] std::vector<std::filesystem::path> depfile_prerequisites() const;

    [[nodiscard]] WorkspaceLockResult generate_lockfile(bool write_to_disk = true);
    [[nodiscard]] WorkspaceLockResult check_lockfile();

    [[nodiscard]] WorkspaceVerifyOutcome verify(TelosVerifyOptions opts = {});

    [[nodiscard]] WorkspacePatchOutcome apply_and_verify_patch(
        const WorkspacePatch& patch,
        TelosVerifyOptions opts = {},
        bool dry_run = false);

    [[nodiscard]] WorkspaceRefactorOutcome run_refactor(
        const RefactorRequest& req,
        TelosVerifyOptions opts = {},
        bool dry_run = false);

    [[nodiscard]] std::string compute_obj_cache_key(
        const std::string& mod_name,
        const std::string& opt_level,
        const std::string& cpu,
        const std::vector<std::string>& overflow_proved_fn_ids,
        const std::vector<std::string>& loops_proved_fn_ids,
        std::string_view target_triple = {},
        const std::unordered_map<std::string, std::vector<std::string>>*
            imported_pure_terminating_fn_ids = nullptr) const;

    [[nodiscard]] std::string compute_workspace_lto_cache_key(
        const std::string& opt_level,
        const std::string& cpu,
        const std::unordered_map<std::string, std::vector<std::string>>& overflow_by_mod,
        const std::unordered_map<std::string, std::vector<std::string>>& loops_by_mod,
        std::string_view target_triple = {},
        const std::unordered_map<std::string, std::vector<std::string>>*
            pure_terminating_by_mod = nullptr) const;

    [[nodiscard]] std::optional<std::filesystem::path> lookup_cached_obj(
        const std::string& mod_name,
        const std::string& obj_key) const;

    [[nodiscard]] WorkspaceIoResult record_cached_obj(
        const std::string& mod_name,
        const std::string& obj_key,
        const std::string& opt_level,
        const std::string& cpu,
        const std::filesystem::path& obj_path);

private:
    TelosWorkspace(std::filesystem::path root_dir,
                   WorkspaceManifest manifest,
                   std::unique_ptr<IWorkspaceStore> store);

    void persist_graph_and_symbols(
        const std::vector<TelosModule>& ordered_mods,
        const insight::InsightGraph& graph,
        const std::unordered_map<std::string, insight::NodeId>& sym_to_node,
        const std::unordered_map<insight::NodeId, WorkspaceSymbolInfo>& node_to_sym,
        const std::unordered_map<insight::NodeId, std::string>& node_to_jp);
    void persist_verified_graph_and_symbols(const VerifiedWorkspace& verified);
    void publish_workspace_cdc_topology(const std::vector<TelosModule>& mods,
                                        std::string_view status,
                                        std::string_view agent) const;
    void publish_verified_cdc_results(const VerifiedWorkspace& verified,
                                      std::string_view agent) const;

    std::filesystem::path root_dir_;
    WorkspaceManifest manifest_;
    std::unique_ptr<IWorkspaceStore> store_;

    std::vector<TelosModule> modules_;
    std::unordered_set<std::string> root_module_names_;
    std::unordered_set<std::string> dep_module_names_;
    std::vector<ResolvedDependencyWorkspace> resolved_dependencies_;
    std::vector<std::string> topological_order_;
    std::unordered_map<std::string, std::string> module_source_hashes_;
    std::unordered_map<std::string, std::string> module_interface_hashes_;
    std::vector<std::string> dirty_modules_;
};

}  // namespace telos
