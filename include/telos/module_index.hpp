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
    TelosType type{};  // Canonicalized: Struct/Enum names use "owner_module::local_name"
    Visibility visibility = Visibility::Public;
    std::string linkage_name;  // "__telos_g_<mod_len>_<sanitized_mod>_<name>"

    bool operator==(const ImportedGlobalView&) const = default;
};

struct ImportedFuncView {
    std::string id;
    std::string name;
    std::string owner_module;
    bool export_c = false;
    Visibility visibility = Visibility::Public;
    std::vector<ParamDecl> params;  // Canonicalized Struct/Enum type names
    TelosType ret_type{};           // Canonicalized Struct/Enum type names
    uint32_t effects = EffectBits::Pure;
    std::vector<Expr> requires_exprs;
    std::vector<Expr> ensures_exprs;
    TaintRole taint_role = TaintRole::None;
    TypestateOp typestate_op = TypestateOp::None;
    std::string linkage_name;  // export_c ? name : "__telos_m_<mod_len>_<sanitized_mod>_<name>"
    bool constant_time = false;

    bool operator==(const ImportedFuncView&) const = default;
};

struct ImportedGenericStruct {
    std::string owner_module;
    StructDecl decl;
    std::unordered_map<std::string, std::string> import_aliases;  // owner_module's alias -> module_name

    bool operator==(const ImportedGenericStruct&) const = default;
};

struct ImportedGenericFunc {
    std::string owner_module;
    FuncDecl decl;
    std::unordered_map<std::string, std::string> import_aliases;  // owner_module's alias -> module_name

    bool operator==(const ImportedGenericFunc&) const = default;
};

// Full (public + private) declaration index of a workspace module, used by the monomorphizer to
// resolve bare names inside imported generic templates strictly in their OWNER module's scope
// (never in the instantiating module's scope). Function and global entries are keyed by both id
// and name. Generic declarations are tracked separately in canonical_generic_{structs,funcs}.
struct ModuleDeclIndex {
    std::string module_name;
    std::unordered_map<std::string, Visibility> structs;  // non-generic structs by name
    std::unordered_map<std::string, Visibility> enums;    // enums by name
    std::unordered_map<std::string, Visibility> funcs;    // non-generic functions by id and name
    std::unordered_map<std::string, Visibility> globals;  // globals by id and name
    std::unordered_map<std::string, Visibility> externs;  // externs by id (never exportable)
    std::unordered_map<std::string, std::string> import_aliases;  // alias -> module_name
};

struct ImportedModuleView {
    std::string module_name;
    std::string alias;
    std::string interface_sha256;

    std::vector<StructDecl> structs;
    std::vector<EnumDecl> enums;
    std::vector<ImportedGlobalView> globals;
    std::vector<ImportedFuncView> functions;
    std::vector<ImportedGenericStruct> generic_structs;
    std::vector<ImportedGenericFunc> generic_funcs;

    std::unordered_map<std::string, size_t> struct_index_by_name;
    std::unordered_map<std::string, size_t> enum_index_by_name;
    std::unordered_map<std::string, size_t> global_index_by_name;
    std::unordered_map<std::string, size_t> global_index_by_id;
    std::unordered_map<std::string, size_t> func_index_by_id;
    std::unordered_map<std::string, size_t> func_index_by_name;
    std::unordered_map<std::string, size_t> generic_struct_index_by_name;
    std::unordered_map<std::string, size_t> generic_func_index_by_id;
    std::unordered_map<std::string, size_t> generic_func_index_by_name;

    [[nodiscard]] const StructDecl* find_struct(std::string_view name) const noexcept;
    [[nodiscard]] const EnumDecl* find_enum(std::string_view name) const noexcept;
    [[nodiscard]] const ImportedGlobalView* find_global(std::string_view name_or_id) const noexcept;
    [[nodiscard]] const ImportedFuncView* find_func(std::string_view id_or_name) const noexcept;
    [[nodiscard]] const ImportedGenericStruct* find_generic_struct(std::string_view name) const noexcept;
    [[nodiscard]] const ImportedGenericFunc* find_generic_func(std::string_view id_or_name) const noexcept;
};

struct ImportedSymbolTable {
    std::unordered_map<std::string, ImportedModuleView> modules_by_alias;

    // Transitive canonical type registry keyed by "owner_module::local_name".
    // Holds all directly imported types plus transitively referenced cross-module and
    // selective-import helper types (without exposing un-imported symbols in modules_by_alias).
    std::unordered_map<std::string, StructDecl> canonical_structs;
    std::unordered_map<std::string, EnumDecl> canonical_enums;
    std::unordered_map<std::string, ImportedGenericStruct> canonical_generic_structs;
    std::unordered_map<std::string, ImportedGenericFunc> canonical_generic_funcs;
    // NOTE: canonical_generic_{structs,funcs} hold BOTH public and private generic templates of every
    // other workspace module so that a public generic can be specialized together with the private
    // generic helpers it reaches (private templates are never exposed through modules_by_alias).

    // Full declaration index of every other workspace module, keyed by module_name.
    std::unordered_map<std::string, ModuleDeclIndex> module_decls;

    [[nodiscard]] bool has_alias(std::string_view alias) const noexcept;
    [[nodiscard]] const ImportedModuleView* find_module_by_alias(std::string_view alias) const noexcept;
    [[nodiscard]] const StructDecl* find_struct(std::string_view qualified_name) const noexcept;
    [[nodiscard]] const EnumDecl* find_enum(std::string_view qualified_name) const noexcept;
    [[nodiscard]] const ImportedGlobalView* find_global(std::string_view qualified_name) const noexcept;
    [[nodiscard]] const ImportedFuncView* find_func(std::string_view qualified_name) const noexcept;
    [[nodiscard]] const ImportedGenericStruct* find_generic_struct(std::string_view qualified_name) const noexcept;
    [[nodiscard]] const ImportedGenericFunc* find_generic_func(std::string_view qualified_name) const noexcept;
    [[nodiscard]] std::optional<TelosType> resolve_qualified_type(std::string_view qualified_name) const;

    // Resolve alias-qualified or canonical struct/enum name to canonical key/declaration.
    [[nodiscard]] std::optional<std::string> resolve_canonical_type_key(
        std::string_view name,
        std::string_view current_mod_name = {}) const;
    [[nodiscard]] const StructDecl* resolve_canonical_struct(
        std::string_view name,
        std::string_view current_mod_name = {}) const noexcept;
    [[nodiscard]] const EnumDecl* resolve_canonical_enum(
        std::string_view name,
        std::string_view current_mod_name = {}) const noexcept;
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

// Deterministic length-prefixed injective cross-module linkage symbol names:
//   export_c == true:  <fn_name>
//   export_c == false: __telos_m_<mod_len>_<sanitized_mod>_<fn_name>
//   global:            __telos_g_<mod_len>_<sanitized_mod>_<global_name>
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
//   - "fn:<id_or_name>"     -> exact id match first, then unambiguous name match
//   - "g:<id_or_name>"      -> exact id match first, then unambiguous name match
//   - "global:<name_or_id>" -> exact id match first, then unambiguous name/local-id match
//   - "struct:<Name>"       -> matches StructDecl by name
//   - "enum:<Name>"         -> matches EnumDecl by name
//   - "<plain>"             -> exact id match first, then unambiguous name match
// Enforces UnknownImportModule, DuplicateImportAlias, UnknownImportedSymbol (with candidates),
// CircularModuleImport (self-import), and VisibilityViolation (importing Private symbol).
[[nodiscard]] ImportBuildResult build_imported_symbol_table(
    const TelosModule& mod,
    const std::unordered_map<std::string, const TelosModule*>& available_modules,
    const std::unordered_map<std::string, const TelosModule*>* template_modules = nullptr);

}  // namespace telos
