#pragma once

#include "telos/ir.hpp"
#include "telos/module_index.hpp"
#include "telos/verifier.hpp"

#include "dendron/synth.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <vector>

namespace telos {

struct RenameSymbolRequest {
    std::string module_name;
    std::string symbol_id_or_name;
    std::string new_id;
    std::string new_name;
    bool allow_export_c_rename = false;
};

struct MoveSymbolRequest {
    std::string from_module;
    std::string to_module;
    std::string symbol_id_or_name;
};

struct ExtractFunctionRequest {
    std::string module_name;
    std::string fn_id;
    size_t stmt_start = 0;
    size_t stmt_end = 0;
    std::string new_fn_id;
    std::string new_fn_name;
};

struct InlineFunctionRequest {
    std::string module_name;
    std::string target_fn_id;
    std::string caller_fn_id;
    std::optional<size_t> call_site_index;
    bool remove_if_unused = true;
};

struct DeadCodeElimRequest {
    std::string module_name;  // Empty = whole workspace
};

struct ClusterRecommendation {
    std::string suggested_name;
    std::vector<std::string> member_globals_or_types;
    std::vector<std::string> member_functions;

    bool operator==(const ClusterRecommendation&) const = default;
};

struct RefactorResult {
    bool ok = false;
    WorkspacePatch patch;
    std::vector<std::string> summary;
    std::vector<ClusterRecommendation> clusters;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

// Pure in-memory WorkspacePatch applicator (shared by telos_refactor tests & telos_workspace).
[[nodiscard]] std::vector<TelosModule> apply_workspace_patch_in_memory(
    const std::vector<TelosModule>& base,
    const WorkspacePatch& patch);

class TelosRefactorEngine {
public:
    [[nodiscard]] static RefactorResult rename_symbol(
        const std::vector<TelosModule>& mods,
        const RenameSymbolRequest& req);

    [[nodiscard]] static RefactorResult move_symbol(
        const std::vector<TelosModule>& mods,
        const MoveSymbolRequest& req);

    [[nodiscard]] static RefactorResult extract_function(
        const std::vector<TelosModule>& mods,
        const ExtractFunctionRequest& req);

    [[nodiscard]] static RefactorResult inline_function(
        const std::vector<TelosModule>& mods,
        const InlineFunctionRequest& req);

    [[nodiscard]] static RefactorResult dead_code_elimination(
        const std::vector<TelosModule>& mods,
        const DeadCodeElimRequest& req = {});

    [[nodiscard]] static RefactorResult modref_cluster(
        const VerifiedWorkspace& ws,
        size_t min_cluster_size = 2);
};

}  // namespace telos
