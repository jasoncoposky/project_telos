#pragma once

#include "telos/codec.hpp"
#include "telos/refactor.hpp"

#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace telos::refactor_detail {

enum class SymbolKindTag : uint8_t {
    Func,
    Global,
    Struct,
    Enum,
};

struct ResolvedDecl {
    SymbolKindTag kind = SymbolKindTag::Func;
    size_t index = 0;
    std::string id;    // For Struct/Enum: equals name
    std::string name;  // Identifier name
};

[[nodiscard]] bool is_valid_identifier(std::string_view s) noexcept;
[[nodiscard]] bool is_valid_symbol_id(std::string_view s) noexcept;
[[nodiscard]] bool is_reserved_type_name(std::string_view s) noexcept;

[[nodiscard]] dendron::synth::RepairDiagnostic make_diag(
    dendron::ErrorCode err_code,
    std::string code,
    std::string json_path,
    std::string message,
    std::string expected = {},
    std::string actual = {});

[[nodiscard]] const TelosModule* find_module(const std::vector<TelosModule>& mods,
                                             std::string_view name) noexcept;

// Resolve symbol_id_or_name in a module across functions, globals, structs, enums.
// Returns std::nullopt if not found or ambiguous (sets err_msg).
[[nodiscard]] std::optional<ResolvedDecl> resolve_decl_in_module(
    const TelosModule& mod,
    std::string_view symbol_id_or_name,
    std::string& err_msg);

// Compute a minimal TelosPatch transforming `before` into `after`.
// Returns std::nullopt if `before == after`.
[[nodiscard]] std::optional<TelosPatch> diff_module_to_patch(const TelosModule& before,
                                                             const TelosModule& after);

// Check whether an ImportDecl::symbols entry refers to a specific declaration in `target_mod`.
[[nodiscard]] bool import_symbol_matches(const std::string& entry,
                                         SymbolKindTag kind,
                                         std::string_view decl_id,
                                         std::string_view decl_name);

// Rewrite an ImportDecl::symbols entry preserving prefix convention ("fn:", "g:", "global:", "struct:", "enum:", plain).
[[nodiscard]] std::string rewrite_import_symbol_entry(const std::string& entry,
                                                      SymbolKindTag kind,
                                                      std::string_view old_id,
                                                      std::string_view old_name,
                                                      std::string_view new_id,
                                                      std::string_view new_name);

// Generic lexical-scope-aware AST rewriter hooks.
// Returning std::optional<std::string> with a value replaces the name; std::nullopt leaves unchanged.
struct AstRewriteRules {
    std::function<std::optional<std::string>(std::string_view)> rewrite_struct_type;
    std::function<std::optional<std::string>(std::string_view)> rewrite_enum_type;
    std::function<std::optional<std::string>(std::string_view)> rewrite_callee_id;
    // Called ONLY for unshadowed variable names (or qualified names which are never shadowed).
    std::function<std::optional<std::string>(std::string_view)> rewrite_var_name;
};

using ShadowStack = std::vector<std::unordered_set<std::string>>;

[[nodiscard]] bool is_shadowed(const ShadowStack& stack, std::string_view name) noexcept;

bool rewrite_type(TelosType& t, const AstRewriteRules& rules, uint32_t depth = 0);
bool rewrite_expr(Expr& expr,
                  const AstRewriteRules& rules,
                  const ShadowStack& shadows,
                  uint32_t depth = 0);
bool rewrite_stmt_list(std::vector<Stmt>& stmts,
                       const AstRewriteRules& rules,
                       ShadowStack& shadows,
                       uint32_t depth = 0);
bool rewrite_func_decl(FuncDecl& fn, const AstRewriteRules& rules);
bool rewrite_global_decl(GlobalDecl& g, const AstRewriteRules& rules);
bool rewrite_struct_decl(StructDecl& s, const AstRewriteRules& rules);
bool rewrite_enum_decl(EnumDecl& e, const AstRewriteRules& rules);
bool rewrite_extern_decl(ExternFuncDecl& ext, const AstRewriteRules& rules);
bool rewrite_test_decl(TestDecl& t, const AstRewriteRules& rules);

// Check whether any unshadowed reference to `old_var_name` occurs inside a lexical scope where
// `new_var_name` IS locally shadowed (would cause variable capture if renamed or unqualified).
[[nodiscard]] bool would_var_be_captured_in_func(const FuncDecl& fn,
                                                 std::string_view old_name,
                                                 std::string_view new_name);
[[nodiscard]] bool would_var_be_captured_in_extern(const ExternFuncDecl& ext,
                                                   std::string_view old_name,
                                                   std::string_view new_name);
[[nodiscard]] bool would_global_rename_be_captured(const TelosModule& mod,
                                                   std::string_view old_name,
                                                   std::string_view new_name);

}  // namespace telos::refactor_detail
