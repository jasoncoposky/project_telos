#pragma once

#include "telos/ir.hpp"

#include "dendron/synth.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace telos {

// Canonical multi-module patch representation shared by telos_refactor and telos_workspace.
struct WorkspacePatch {
    std::unordered_map<std::string, TelosPatch> module_patches;
    std::vector<TelosModule> add_modules;
    std::vector<std::string> remove_modules;
    std::unordered_map<std::string, std::string> add_module_paths;

    bool operator==(const WorkspacePatch&) const = default;
};

struct ImportedGlobalView {
    std::string id;
    std::string name;
    std::string owner_module;
    TelosType type{};
    Visibility visibility = Visibility::Public;
    std::string linkage_name;  // "__telos_g_<owner_module>_<name>"

    bool operator==(const ImportedGlobalView&) const = default;
};

struct ImportedFuncView {
    std::string id;
    std::string name;
    std::string owner_module;
    bool export_c = false;
    Visibility visibility = Visibility::Public;
    std::vector<ParamDecl> params;
    TelosType ret_type{};
    uint32_t effects = EffectBits::Pure;
    std::vector<Expr> requires_exprs;
    std::vector<Expr> ensures_exprs;
    TaintRole taint_role = TaintRole::None;
    TypestateOp typestate_op = TypestateOp::None;
    std::string linkage_name;  // export_c ? name : "__telos_m_<owner_module>_<name>"

    bool operator==(const ImportedFuncView&) const = default;
};

struct ImportedModuleView {
    std::string module_name;
    std::string alias;
    std::string interface_sha256;

    std::vector<StructDecl> structs;
    std::vector<EnumDecl> enums;
    std::vector<ImportedGlobalView> globals;
    std::vector<ImportedFuncView> functions;

    std::unordered_map<std::string, size_t> struct_index_by_name;
    std::unordered_map<std::string, size_t> enum_index_by_name;
    std::unordered_map<std::string, size_t> global_index_by_name;
    std::unordered_map<std::string, size_t> global_index_by_id;
    std::unordered_map<std::string, size_t> func_index_by_id;
    std::unordered_map<std::string, size_t> func_index_by_name;

    [[nodiscard]] const StructDecl* find_struct(std::string_view name) const noexcept;
    [[nodiscard]] const EnumDecl* find_enum(std::string_view name) const noexcept;
    [[nodiscard]] const ImportedGlobalView* find_global(std::string_view name_or_id) const noexcept;
    [[nodiscard]] const ImportedFuncView* find_func(std::string_view id_or_name) const noexcept;
};

struct ImportedSymbolTable {
    std::unordered_map<std::string, ImportedModuleView> modules_by_alias;

    [[nodiscard]] bool has_alias(std::string_view alias) const noexcept;
    [[nodiscard]] const ImportedModuleView* find_module_by_alias(std::string_view alias) const noexcept;
    [[nodiscard]] const StructDecl* find_struct(std::string_view qualified_name) const noexcept;
    [[nodiscard]] const EnumDecl* find_enum(std::string_view qualified_name) const noexcept;
    [[nodiscard]] const ImportedGlobalView* find_global(std::string_view qualified_name) const noexcept;
    [[nodiscard]] const ImportedFuncView* find_func(std::string_view qualified_name) const noexcept;
    [[nodiscard]] std::optional<TelosType> resolve_qualified_type(std::string_view qualified_name) const;
};

struct TopoSortResult {
    bool ok = false;
    std::vector<std::string> ordered_module_names;  // dependencies first, dependents last
    std::vector<size_t> ordered_indices;            // indices into input `modules` vector
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

struct ImportBuildResult {
    bool ok = false;
    ImportedSymbolTable table;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

// Deterministic cross-module linkage symbol names.
[[nodiscard]] std::string mangle_module_func_name(std::string_view module_name,
                                                  std::string_view fn_name,
                                                  bool export_c);
[[nodiscard]] std::string mangle_module_global_name(std::string_view module_name,
                                                    std::string_view global_name);

// Content-addressed SHA-256 over canonical Lite3 serialization of Public interface only
// (excluding function bodies, private declarations, and global initializers).
[[nodiscard]] std::string compute_interface_sha256(const TelosModule& mod);

// Content-addressed SHA-256 over canonical Lite3 serialization of the full module.
[[nodiscard]] std::string compute_module_sha256(const TelosModule& mod);

// Iterative 3-color DFS topological sort (dependencies before dependents),
// detecting DuplicateModuleName, UnknownImportModule, and CircularModuleImport (exact cycle path).
[[nodiscard]] TopoSortResult resolve_topological_order(const std::vector<TelosModule>& modules);

// Resolve a module's ImportDecls against available workspace modules.
// ImportDecl::symbols matching convention:
//   - "fn:<id_or_name>"     -> matches FuncDecl by exact id ("fn:...") or name after "fn:"
//   - "g:<id_or_name>"      -> matches GlobalDecl by exact id ("g:...") or name after "g:"
//   - "global:<name_or_id>" -> matches GlobalDecl by name or id
//   - "struct:<Name>"       -> matches StructDecl by name
//   - "enum:<Name>"         -> matches EnumDecl by name
//   - "<plain>"             -> matches unambiguously by exact id or name
// Enforces UnknownImportModule, DuplicateImportAlias, UnknownImportedSymbol (with candidates),
// CircularModuleImport (self-import), and VisibilityViolation (importing Private symbol).
[[nodiscard]] ImportBuildResult build_imported_symbol_table(
    const TelosModule& mod,
    const std::unordered_map<std::string, const TelosModule*>& available_modules);

}  // namespace telos
