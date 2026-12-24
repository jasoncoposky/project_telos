#include "refactor_internal.hpp"

#include <algorithm>
#include <map>
#include <set>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>

namespace telos {

namespace refactor_detail {

bool is_valid_identifier(std::string_view s) noexcept {
    if (s.empty()) {
        return false;
    }
    auto is_start = [](char c) noexcept {
        return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
    };
    auto is_cont = [&](char c) noexcept {
        return is_start(c) || (c >= '0' && c <= '9');
    };
    if (!is_start(s[0])) {
        return false;
    }
    for (size_t i = 1; i < s.size(); ++i) {
        if (!is_cont(s[i])) {
            return false;
        }
    }
    return true;
}

bool is_valid_symbol_id(std::string_view s) noexcept {
    if (s.empty() || s.find("::") != std::string_view::npos) {
        return false;
    }
    for (char c : s) {
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') {
            return false;
        }
    }
    return true;
}

bool is_reserved_type_name(std::string_view s) noexcept {
    return s == "void" || s == "bool" || s == "i32" || s == "i64" || s == "u8" || s == "u32" ||
           s == "u64" || s == "f32" || s == "f64" || s == "str_z";
}

dendron::synth::RepairDiagnostic make_diag(dendron::ErrorCode err_code,
                                           std::string code,
                                           std::string json_path,
                                           std::string message,
                                           std::string expected,
                                           std::string actual) {
    dendron::synth::RepairDiagnostic d;
    d.stage = dendron::synth::SynthStage::Validate;
    d.error_code = err_code;
    d.code = std::move(code);
    d.json_path = std::move(json_path);
    d.message = std::move(message);
    d.expected = std::move(expected);
    d.actual = std::move(actual);
    return d;
}

const TelosModule* find_module(const std::vector<TelosModule>& mods,
                               std::string_view name) noexcept {
    for (const auto& m : mods) {
        if (m.module_name == name) {
            return &m;
        }
    }
    return nullptr;
}

std::optional<ResolvedDecl> resolve_decl_in_module(const TelosModule& mod,
                                                   std::string_view sym,
                                                   std::string& err_msg) {
    if (sym.empty()) {
        err_msg = "Symbol identifier must not be empty";
        return std::nullopt;
    }

    std::vector<ResolvedDecl> matches;

    // Explicit kind prefixes first
    if (sym.starts_with("struct:")) {
        const std::string_view local = sym.substr(7);
        for (size_t i = 0; i < mod.structs.size(); ++i) {
            if (mod.structs[i].name == local) {
                matches.push_back(ResolvedDecl{SymbolKindTag::Struct, i, mod.structs[i].name, mod.structs[i].name});
            }
        }
    } else if (sym.starts_with("enum:")) {
        const std::string_view local = sym.substr(5);
        for (size_t i = 0; i < mod.enums.size(); ++i) {
            if (mod.enums[i].name == local) {
                matches.push_back(ResolvedDecl{SymbolKindTag::Enum, i, mod.enums[i].name, mod.enums[i].name});
            }
        }
    } else if (sym.starts_with("global:")) {
        for (size_t i = 0; i < mod.globals.size(); ++i) {
            if (mod.globals[i].id == sym) {
                matches.push_back(ResolvedDecl{SymbolKindTag::Global, i, mod.globals[i].id, mod.globals[i].name});
            }
        }
        if (matches.empty()) {
            const std::string_view local = sym.substr(7);
            for (size_t i = 0; i < mod.globals.size(); ++i) {
                if (mod.globals[i].name == local || mod.globals[i].id == local) {
                    matches.push_back(ResolvedDecl{SymbolKindTag::Global, i, mod.globals[i].id, mod.globals[i].name});
                }
            }
        }
    } else {
        // Exact ID match across functions & globals first
        for (size_t i = 0; i < mod.functions.size(); ++i) {
            if (mod.functions[i].id == sym) {
                matches.push_back(ResolvedDecl{SymbolKindTag::Func, i, mod.functions[i].id, mod.functions[i].name});
            }
        }
        for (size_t i = 0; i < mod.globals.size(); ++i) {
            if (mod.globals[i].id == sym) {
                matches.push_back(ResolvedDecl{SymbolKindTag::Global, i, mod.globals[i].id, mod.globals[i].name});
            }
        }
        // Prefix fallback for fn:<name> and g:<name>
        if (matches.empty() && sym.starts_with("fn:")) {
            const std::string_view local = sym.substr(3);
            for (size_t i = 0; i < mod.functions.size(); ++i) {
                if (mod.functions[i].name == local) {
                    matches.push_back(ResolvedDecl{SymbolKindTag::Func, i, mod.functions[i].id, mod.functions[i].name});
                }
            }
        } else if (matches.empty() && sym.starts_with("g:")) {
            const std::string_view local = sym.substr(2);
            for (size_t i = 0; i < mod.globals.size(); ++i) {
                if (mod.globals[i].name == local) {
                    matches.push_back(ResolvedDecl{SymbolKindTag::Global, i, mod.globals[i].id, mod.globals[i].name});
                }
            }
        }
        // Plain name match across all 4 kinds
        if (matches.empty()) {
            for (size_t i = 0; i < mod.functions.size(); ++i) {
                if (mod.functions[i].name == sym) {
                    matches.push_back(ResolvedDecl{SymbolKindTag::Func, i, mod.functions[i].id, mod.functions[i].name});
                }
            }
            for (size_t i = 0; i < mod.globals.size(); ++i) {
                if (mod.globals[i].name == sym) {
                    matches.push_back(ResolvedDecl{SymbolKindTag::Global, i, mod.globals[i].id, mod.globals[i].name});
                }
            }
            for (size_t i = 0; i < mod.structs.size(); ++i) {
                if (mod.structs[i].name == sym) {
                    matches.push_back(ResolvedDecl{SymbolKindTag::Struct, i, mod.structs[i].name, mod.structs[i].name});
                }
            }
            for (size_t i = 0; i < mod.enums.size(); ++i) {
                if (mod.enums[i].name == sym) {
                    matches.push_back(ResolvedDecl{SymbolKindTag::Enum, i, mod.enums[i].name, mod.enums[i].name});
                }
            }
        }
    }

    if (matches.empty()) {
        err_msg = "Symbol '" + std::string(sym) + "' not found in module '" + mod.module_name + "'";
        return std::nullopt;
    }
    if (matches.size() > 1) {
        err_msg = "Ambiguous symbol '" + std::string(sym) + "' in module '" + mod.module_name + "'";
        return std::nullopt;
    }
    return matches[0];
}

std::optional<TelosPatch> diff_module_to_patch(const TelosModule& before,
                                               const TelosModule& after) {
    TelosPatch p;

    // Imports (group by module_name and compare full alias-indexed sets so multi-alias
    // imports of the same module are diffed losslessly!)
    {
        std::map<std::string, std::map<std::string, const ImportDecl*>> before_by_mod;
        std::map<std::string, std::map<std::string, const ImportDecl*>> after_by_mod;
        std::set<std::string> all_mods;
        for (const auto& imp : before.imports) {
            before_by_mod[imp.module_name][std::string(imp.effective_alias())] = &imp;
            all_mods.insert(imp.module_name);
        }
        for (const auto& imp : after.imports) {
            after_by_mod[imp.module_name][std::string(imp.effective_alias())] = &imp;
            all_mods.insert(imp.module_name);
        }

        for (const auto& mname : all_mods) {
            const auto bit = before_by_mod.find(mname);
            const auto ait = after_by_mod.find(mname);
            if (ait == after_by_mod.end() || ait->second.empty()) {
                p.remove_import_modules.push_back(mname);
                continue;
            }
            bool any_alias_dropped = false;
            if (bit != before_by_mod.end()) {
                for (const auto& [alias, _] : bit->second) {
                    if (!ait->second.contains(alias)) {
                        any_alias_dropped = true;
                        break;
                    }
                }
            }
            if (any_alias_dropped) {
                p.remove_import_modules.push_back(mname);
                for (const auto& [_, imp_ptr] : ait->second) {
                    p.upsert_imports.push_back(*imp_ptr);
                }
            } else {
                for (const auto& [alias, imp_ptr] : ait->second) {
                    const bool existed = (bit != before_by_mod.end() && bit->second.contains(alias));
                    if (!existed || !(*bit->second.at(alias) == *imp_ptr)) {
                        p.upsert_imports.push_back(*imp_ptr);
                    }
                }
            }
        }
    }

    // Structs
    {
        std::unordered_map<std::string, const StructDecl*> bmap;
        for (const auto& s : before.structs) bmap[s.name] = &s;
        std::unordered_set<std::string> anames;
        for (const auto& s : after.structs) {
            anames.insert(s.name);
            auto it = bmap.find(s.name);
            if (it == bmap.end() || !(*it->second == s)) {
                p.upsert_structs.push_back(s);
            }
        }
        for (const auto& s : before.structs) {
            if (!anames.contains(s.name)) {
                p.remove_struct_names.push_back(s.name);
            }
        }
    }

    // Enums
    {
        std::unordered_map<std::string, const EnumDecl*> bmap;
        for (const auto& e : before.enums) bmap[e.name] = &e;
        std::unordered_set<std::string> anames;
        for (const auto& e : after.enums) {
            anames.insert(e.name);
            auto it = bmap.find(e.name);
            if (it == bmap.end() || !(*it->second == e)) {
                p.upsert_enums.push_back(e);
            }
        }
        for (const auto& e : before.enums) {
            if (!anames.contains(e.name)) {
                p.remove_enum_names.push_back(e.name);
            }
        }
    }

    // Globals
    {
        std::unordered_map<std::string, const GlobalDecl*> bmap;
        for (const auto& g : before.globals) bmap[g.id] = &g;
        std::unordered_set<std::string> aids;
        for (const auto& g : after.globals) {
            aids.insert(g.id);
            auto it = bmap.find(g.id);
            if (it == bmap.end() || !(*it->second == g)) {
                p.upsert_globals.push_back(g);
            }
        }
        for (const auto& g : before.globals) {
            if (!aids.contains(g.id)) {
                p.remove_global_ids.push_back(g.id);
            }
        }
    }

    // Externs
    {
        std::unordered_map<std::string, const ExternFuncDecl*> bmap;
        for (const auto& ext : before.externs) bmap[ext.id] = &ext;
        std::unordered_set<std::string> aids;
        for (const auto& ext : after.externs) {
            aids.insert(ext.id);
            auto it = bmap.find(ext.id);
            if (it == bmap.end() || !(*it->second == ext)) {
                p.upsert_externs.push_back(ext);
            }
        }
        for (const auto& ext : before.externs) {
            if (!aids.contains(ext.id)) {
                p.remove_symbol_ids.push_back(ext.id);
            }
        }
    }

    // Functions
    {
        std::unordered_map<std::string, const FuncDecl*> bmap;
        for (const auto& fn : before.functions) bmap[fn.id] = &fn;
        std::unordered_set<std::string> aids;
        for (const auto& fn : after.functions) {
            aids.insert(fn.id);
            auto it = bmap.find(fn.id);
            if (it == bmap.end() || !(*it->second == fn)) {
                p.upsert_functions.push_back(fn);
            }
        }
        for (const auto& fn : before.functions) {
            if (!aids.contains(fn.id)) {
                p.remove_symbol_ids.push_back(fn.id);
            }
        }
    }

    // Tests
    {
        std::unordered_map<std::string, const TestDecl*> bmap;
        for (const auto& t : before.tests) bmap[t.id] = &t;
        std::unordered_set<std::string> aids;
        for (const auto& t : after.tests) {
            aids.insert(t.id);
            auto it = bmap.find(t.id);
            if (it == bmap.end() || !(*it->second == t)) {
                p.upsert_tests.push_back(t);
            }
        }
        for (const auto& t : before.tests) {
            if (!aids.contains(t.id)) {
                p.remove_test_ids.push_back(t.id);
            }
        }
    }

    const bool empty = p.upsert_imports.empty() && p.remove_import_modules.empty() &&
                       p.upsert_structs.empty() && p.remove_struct_names.empty() &&
                       p.upsert_enums.empty() && p.remove_enum_names.empty() &&
                       p.upsert_globals.empty() && p.remove_global_ids.empty() &&
                       p.upsert_externs.empty() && p.upsert_functions.empty() &&
                       p.remove_symbol_ids.empty() && p.rename_symbols.empty() &&
                       p.upsert_tests.empty() && p.remove_test_ids.empty();
    if (empty) {
        return std::nullopt;
    }
    return p;
}

bool import_symbol_matches(const std::string& entry,
                           SymbolKindTag kind,
                           std::string_view decl_id,
                           std::string_view decl_name) {
    switch (kind) {
        case SymbolKindTag::Struct:
            return entry == decl_name || entry == ("struct:" + std::string(decl_name));
        case SymbolKindTag::Enum:
            return entry == decl_name || entry == ("enum:" + std::string(decl_name));
        case SymbolKindTag::Func:
            return entry == decl_id || entry == decl_name ||
                   entry == ("fn:" + std::string(decl_name));
        case SymbolKindTag::Global:
            return entry == decl_id || entry == decl_name ||
                   entry == ("g:" + std::string(decl_name)) ||
                   entry == ("global:" + std::string(decl_name)) ||
                   entry == ("global:" + std::string(decl_id));
    }
    return false;
}

std::string rewrite_import_symbol_entry(const std::string& entry,
                                        SymbolKindTag kind,
                                        std::string_view old_id,
                                        std::string_view old_name,
                                        std::string_view new_id,
                                        std::string_view new_name) {
    switch (kind) {
        case SymbolKindTag::Struct:
            if (entry == ("struct:" + std::string(old_name))) {
                return "struct:" + std::string(new_name);
            }
            if (entry == old_name) {
                return std::string(new_name);
            }
            return entry;
        case SymbolKindTag::Enum:
            if (entry == ("enum:" + std::string(old_name))) {
                return "enum:" + std::string(new_name);
            }
            if (entry == old_name) {
                return std::string(new_name);
            }
            return entry;
        case SymbolKindTag::Func:
            if (entry == old_id) {
                return std::string(new_id);
            }
            if (entry == ("fn:" + std::string(old_name))) {
                return "fn:" + std::string(new_name);
            }
            if (entry == old_name) {
                return std::string(new_name);
            }
            return entry;
        case SymbolKindTag::Global:
            if (entry == old_id) {
                return std::string(new_id);
            }
            if (entry == ("global:" + std::string(old_id))) {
                return "global:" + std::string(new_id);
            }
            if (entry == ("global:" + std::string(old_name))) {
                return "global:" + std::string(new_name);
            }
            if (entry == ("g:" + std::string(old_name))) {
                return "g:" + std::string(new_name);
            }
            if (entry == old_name) {
                return std::string(new_name);
            }
            return entry;
    }
    return entry;
}

bool is_shadowed(const ShadowStack& stack, std::string_view name) noexcept {
    // Qualified names ("alias::...") can never be shadowed by local variables.
    if (name.find("::") != std::string_view::npos) {
        return false;
    }
    for (auto it = stack.rbegin(); it != stack.rend(); ++it) {
        if (it->contains(std::string(name))) {
            return true;
        }
    }
    return false;
}

bool rewrite_type(TelosType& t, const AstRewriteRules& rules, uint32_t depth) {
    if (depth > kMaxTypeDepth) {
        return false;
    }
    bool changed = false;
    if (t.kind == TypeKind::Struct && rules.rewrite_struct_type) {
        if (auto repl = rules.rewrite_struct_type(t.name); repl.has_value() && *repl != t.name) {
            t.name = std::move(*repl);
            changed = true;
        }
    } else if (t.kind == TypeKind::Enum && rules.rewrite_enum_type) {
        if (auto repl = rules.rewrite_enum_type(t.name); repl.has_value() && *repl != t.name) {
            t.name = std::move(*repl);
            changed = true;
        }
    }
    if (t.elem) {
        changed |= rewrite_type(*t.elem, rules, depth + 1);
    }
    if (t.err_type) {
        changed |= rewrite_type(*t.err_type, rules, depth + 1);
    }
    return changed;
}

bool rewrite_expr(Expr& expr,
                  const AstRewriteRules& rules,
                  const ShadowStack& shadows,
                  uint32_t depth) {
    if (depth > kMaxIrDepth) {
        return false;
    }
    auto maybe_rewrite_var = [&](std::string& name) -> bool {
        if (!rules.rewrite_var_name || is_shadowed(shadows, name)) {
            return false;
        }
        if (auto repl = rules.rewrite_var_name(name); repl.has_value() && *repl != name) {
            name = std::move(*repl);
            return true;
        }
        return false;
    };

    return std::visit(
        [&](auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Var>) {
                return maybe_rewrite_var(node.name);
            } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                 std::is_same_v<T, Expr::BorrowMut> ||
                                 std::is_same_v<T, Expr::BufAsSlice> ||
                                 std::is_same_v<T, Expr::BufAsMutSlice>) {
                return maybe_rewrite_var(node.var_name);
            } else if constexpr (std::is_same_v<T, Expr::Join>) {
                return maybe_rewrite_var(node.handle_var);
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                return node.operand ? rewrite_expr(*node.operand, rules, shadows, depth + 1) : false;
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                bool ch = false;
                if (node.lhs) ch |= rewrite_expr(*node.lhs, rules, shadows, depth + 1);
                if (node.rhs) ch |= rewrite_expr(*node.rhs, rules, shadows, depth + 1);
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::Call> ||
                                 std::is_same_v<T, Expr::Spawn>) {
                bool ch = false;
                if (rules.rewrite_callee_id) {
                    if (auto repl = rules.rewrite_callee_id(node.callee_id);
                        repl.has_value() && *repl != node.callee_id) {
                        node.callee_id = std::move(*repl);
                        ch = true;
                    }
                }
                for (auto& a : node.args) {
                    ch |= rewrite_expr(a, rules, shadows, depth + 1);
                }
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                bool ch = false;
                if (rules.rewrite_struct_type) {
                    if (auto repl = rules.rewrite_struct_type(node.type_name);
                        repl.has_value() && *repl != node.type_name) {
                        node.type_name = std::move(*repl);
                        ch = true;
                    }
                }
                for (auto& fv : node.field_values) {
                    ch |= rewrite_expr(fv, rules, shadows, depth + 1);
                }
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base ? rewrite_expr(*node.base, rules, shadows, depth + 1) : false;
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                bool ch = false;
                if (rules.rewrite_enum_type) {
                    if (auto repl = rules.rewrite_enum_type(node.enum_name);
                        repl.has_value() && *repl != node.enum_name) {
                        node.enum_name = std::move(*repl);
                        ch = true;
                    }
                }
                if (node.payload) {
                    ch |= rewrite_expr(*node.payload, rules, shadows, depth + 1);
                }
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                bool ch = false;
                ch |= rewrite_type(node.ok_type, rules);
                ch |= rewrite_type(node.err_type, rules);
                if (node.value) ch |= rewrite_expr(*node.value, rules, shadows, depth + 1);
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return node.slice ? rewrite_expr(*node.slice, rules, shadows, depth + 1) : false;
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                bool ch = false;
                if (node.slice) ch |= rewrite_expr(*node.slice, rules, shadows, depth + 1);
                if (node.index) ch |= rewrite_expr(*node.index, rules, shadows, depth + 1);
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                bool ch = false;
                if (node.slice) ch |= rewrite_expr(*node.slice, rules, shadows, depth + 1);
                if (node.offset) ch |= rewrite_expr(*node.offset, rules, shadows, depth + 1);
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                bool ch = false;
                if (node.slice) ch |= rewrite_expr(*node.slice, rules, shadows, depth + 1);
                if (node.start) ch |= rewrite_expr(*node.start, rules, shadows, depth + 1);
                if (node.len) ch |= rewrite_expr(*node.len, rules, shadows, depth + 1);
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                return node.operand ? rewrite_expr(*node.operand, rules, shadows, depth + 1) : false;
            } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                bool ch = rewrite_type(node.target_type, rules);
                if (node.operand) ch |= rewrite_expr(*node.operand, rules, shadows, depth + 1);
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                bool ch = rewrite_type(node.elem_type, rules);
                if (node.value) ch |= rewrite_expr(*node.value, rules, shadows, depth + 1);
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                bool ch = rewrite_type(node.elem_type, rules);
                if (node.len) ch |= rewrite_expr(*node.len, rules, shadows, depth + 1);
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                return rewrite_type(node.elem_type, rules);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                return node.cap ? rewrite_expr(*node.cap, rules, shadows, depth + 1) : false;
            } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                bool ch = rewrite_type(node.elem_type, rules);
                if (node.len) ch |= rewrite_expr(*node.len, rules, shadows, depth + 1);
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                 std::is_same_v<T, Expr::ArenaCap>) {
                return node.arena ? rewrite_expr(*node.arena, rules, shadows, depth + 1) : false;
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf ? rewrite_expr(*node.buf, rules, shadows, depth + 1) : false;
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                bool ch = rewrite_type(node.elem_type, rules);
                if (node.init) ch |= rewrite_expr(*node.init, rules, shadows, depth + 1);
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                return node.target ? rewrite_expr(*node.target, rules, shadows, depth + 1) : false;
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                bool ch = false;
                if (node.target) ch |= rewrite_expr(*node.target, rules, shadows, depth + 1);
                if (node.delta) ch |= rewrite_expr(*node.delta, rules, shadows, depth + 1);
                return ch;
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                bool ch = false;
                if (node.target) ch |= rewrite_expr(*node.target, rules, shadows, depth + 1);
                if (node.expected) ch |= rewrite_expr(*node.expected, rules, shadows, depth + 1);
                if (node.desired) ch |= rewrite_expr(*node.desired, rules, shadows, depth + 1);
                return ch;
            } else {
                (void)node;
                return false;
            }
        },
        expr.node);
}

bool rewrite_stmt_list(std::vector<Stmt>& stmts,
                       const AstRewriteRules& rules,
                       ShadowStack& shadows,
                       uint32_t depth) {
    if (depth > kMaxIrDepth) {
        return false;
    }
    bool changed = false;
    shadows.emplace_back();

    auto maybe_rewrite_var = [&](std::string& name) -> bool {
        if (!rules.rewrite_var_name || is_shadowed(shadows, name)) {
            return false;
        }
        if (auto repl = rules.rewrite_var_name(name); repl.has_value() && *repl != name) {
            name = std::move(*repl);
            return true;
        }
        return false;
    };

    for (auto& stmt : stmts) {
        changed |= std::visit(
            [&](auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    bool ch = rewrite_type(node.type, rules);
                    if (node.init.has_value()) {
                        ch |= rewrite_expr(*node.init, rules, shadows, depth + 1);
                    }
                    shadows.back().insert(node.name);
                    return ch;
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    bool ch = rewrite_expr(node.value, rules, shadows, depth + 1);
                    ch |= maybe_rewrite_var(node.name);
                    return ch;
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    bool ch = rewrite_expr(node.cond, rules, shadows, depth + 1);
                    ch |= rewrite_stmt_list(node.then_body, rules, shadows, depth + 1);
                    ch |= rewrite_stmt_list(node.else_body, rules, shadows, depth + 1);
                    return ch;
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    bool ch = rewrite_expr(node.cond, rules, shadows, depth + 1);
                    for (auto& inv : node.invariants) {
                        ch |= rewrite_expr(inv, rules, shadows, depth + 1);
                    }
                    if (node.decreases.has_value()) {
                        ch |= rewrite_expr(*node.decreases, rules, shadows, depth + 1);
                    }
                    ch |= rewrite_stmt_list(node.body, rules, shadows, depth + 1);
                    return ch;
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value.has_value()) {
                        return rewrite_expr(*node.value, rules, shadows, depth + 1);
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    return rewrite_expr(node.expr, rules, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                    bool ch = rewrite_expr(node.value, rules, shadows, depth + 1);
                    ch |= maybe_rewrite_var(node.var_name);
                    return ch;
                } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                    bool ch = rewrite_expr(node.value, rules, shadows, depth + 1);
                    ch |= maybe_rewrite_var(node.var_name);
                    return ch;
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    bool ch = rewrite_expr(node.scrutinee, rules, shadows, depth + 1);
                    for (auto& arm : node.arms) {
                        shadows.emplace_back();
                        if (arm.bind_name.has_value()) {
                            shadows.back().insert(*arm.bind_name);
                        }
                        ch |= rewrite_stmt_list(arm.body, rules, shadows, depth + 1);
                        shadows.pop_back();
                    }
                    return ch;
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    bool ch = rewrite_expr(node.index, rules, shadows, depth + 1);
                    ch |= rewrite_expr(node.value, rules, shadows, depth + 1);
                    ch |= maybe_rewrite_var(node.var_name);
                    return ch;
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    bool ch = rewrite_expr(node.offset, rules, shadows, depth + 1);
                    ch |= rewrite_expr(node.value, rules, shadows, depth + 1);
                    ch |= maybe_rewrite_var(node.var_name);
                    return ch;
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    bool ch = rewrite_expr(node.dst, rules, shadows, depth + 1);
                    ch |= rewrite_expr(node.dst_ofs, rules, shadows, depth + 1);
                    ch |= rewrite_expr(node.src, rules, shadows, depth + 1);
                    ch |= rewrite_expr(node.src_ofs, rules, shadows, depth + 1);
                    ch |= rewrite_expr(node.len, rules, shadows, depth + 1);
                    return ch;
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    bool ch = rewrite_expr(node.target, rules, shadows, depth + 1);
                    ch |= rewrite_expr(node.value, rules, shadows, depth + 1);
                    return ch;
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    bool ch = rewrite_expr(node.mutex_expr, rules, shadows, depth + 1);
                    shadows.emplace_back();
                    shadows.back().insert(node.guard_name);
                    ch |= rewrite_stmt_list(node.body, rules, shadows, depth + 1);
                    shadows.pop_back();
                    return ch;
                } else {
                    (void)node;
                    return false;
                }
            },
            stmt.node);
    }

    shadows.pop_back();
    return changed;
}

bool rewrite_func_decl(FuncDecl& fn, const AstRewriteRules& rules) {
    bool ch = false;
    ShadowStack param_shadows(1);
    for (auto& p : fn.params) {
        ch |= rewrite_type(p.type, rules);
        param_shadows[0].insert(p.name);
    }
    ch |= rewrite_type(fn.ret_type, rules);
    for (auto& r : fn.requires_exprs) {
        ch |= rewrite_expr(r, rules, param_shadows);
    }
    ShadowStack ens_shadows = param_shadows;
    ens_shadows[0].insert("result");
    for (auto& e : fn.ensures_exprs) {
        ch |= rewrite_expr(e, rules, ens_shadows);
    }
    ch |= rewrite_stmt_list(fn.body, rules, param_shadows);
    return ch;
}

bool rewrite_global_decl(GlobalDecl& g, const AstRewriteRules& rules) {
    bool ch = rewrite_type(g.type, rules);
    ShadowStack empty_shadows;
    ch |= rewrite_expr(g.init, rules, empty_shadows);
    return ch;
}

bool rewrite_struct_decl(StructDecl& s, const AstRewriteRules& rules) {
    bool ch = false;
    for (auto& f : s.fields) {
        ch |= rewrite_type(f.type, rules);
    }
    return ch;
}

bool rewrite_enum_decl(EnumDecl& e, const AstRewriteRules& rules) {
    bool ch = false;
    for (auto& v : e.variants) {
        if (v.payload.has_value()) {
            ch |= rewrite_type(*v.payload, rules);
        }
    }
    return ch;
}

bool rewrite_extern_decl(ExternFuncDecl& ext, const AstRewriteRules& rules) {
    bool ch = false;
    ShadowStack param_shadows(1);
    for (auto& p : ext.params) {
        ch |= rewrite_type(p.type, rules);
        param_shadows[0].insert(p.name);
    }
    ch |= rewrite_type(ext.ret_type, rules);
    for (auto& r : ext.requires_exprs) {
        ch |= rewrite_expr(r, rules, param_shadows);
    }
    ShadowStack ens_shadows = param_shadows;
    ens_shadows[0].insert("result");
    for (auto& e : ext.ensures_exprs) {
        ch |= rewrite_expr(e, rules, ens_shadows);
    }
    return ch;
}

bool rewrite_test_decl(TestDecl& t, const AstRewriteRules& rules) {
    bool ch = false;
    if (rules.rewrite_callee_id) {
        if (auto repl = rules.rewrite_callee_id(t.target_fn_id);
            repl.has_value() && *repl != t.target_fn_id) {
            t.target_fn_id = std::move(*repl);
            ch = true;
        }
    }
    ShadowStack empty_shadows;
    for (auto& a : t.args) {
        ch |= rewrite_expr(a, rules, empty_shadows);
    }
    if (t.expected_ret.has_value()) {
        ch |= rewrite_expr(*t.expected_ret, rules, empty_shadows);
    }
    return ch;
}

namespace {

bool would_var_be_captured_in_expr_list(const std::vector<Expr>& exprs,
                                        const ShadowStack& base_shadows,
                                        std::string_view old_name,
                                        std::string_view new_name);

struct CaptureChecker {
    std::string_view old_name;
    std::string_view new_name;
    bool captured = false;

    void check_var(std::string_view v, const ShadowStack& shadows) {
        if (v == old_name && !is_shadowed(shadows, old_name) && is_shadowed(shadows, new_name)) {
            captured = true;
        }
    }

    void check_expr(const Expr& expr, const ShadowStack& shadows, uint32_t depth = 0) {
        if (captured || depth > kMaxIrDepth) return;
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::Var>) {
                    check_var(node.name, shadows);
                } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                     std::is_same_v<T, Expr::BorrowMut> ||
                                     std::is_same_v<T, Expr::BufAsSlice> ||
                                     std::is_same_v<T, Expr::BufAsMutSlice>) {
                    check_var(node.var_name, shadows);
                } else if constexpr (std::is_same_v<T, Expr::Join>) {
                    check_var(node.handle_var, shadows);
                } else if constexpr (std::is_same_v<T, Expr::Unary> ||
                                     std::is_same_v<T, Expr::Deref> ||
                                     std::is_same_v<T, Expr::Cast> ||
                                     std::is_same_v<T, Expr::BitCast>) {
                    if (node.operand) check_expr(*node.operand, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (node.lhs) check_expr(*node.lhs, shadows, depth + 1);
                    if (node.rhs) check_expr(*node.rhs, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::Call> ||
                                     std::is_same_v<T, Expr::Spawn>) {
                    for (const auto& a : node.args) check_expr(a, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    for (const auto& fv : node.field_values) check_expr(fv, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (node.base) check_expr(*node.base, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    if (node.payload) check_expr(*node.payload, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr> ||
                                     std::is_same_v<T, Expr::BoxNew>) {
                    if (node.value) check_expr(*node.value, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (node.slice) check_expr(*node.slice, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    if (node.slice) check_expr(*node.slice, shadows, depth + 1);
                    if (node.index) check_expr(*node.index, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                    if (node.slice) check_expr(*node.slice, shadows, depth + 1);
                    if (node.offset) check_expr(*node.offset, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    if (node.slice) check_expr(*node.slice, shadows, depth + 1);
                    if (node.start) check_expr(*node.start, shadows, depth + 1);
                    if (node.len) check_expr(*node.len, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    if (node.len) check_expr(*node.len, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (node.buf) check_expr(*node.buf, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                     std::is_same_v<T, Expr::AtomicNew>) {
                    if (node.init) check_expr(*node.init, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    if (node.target) check_expr(*node.target, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    if (node.target) check_expr(*node.target, shadows, depth + 1);
                    if (node.delta) check_expr(*node.delta, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    if (node.target) check_expr(*node.target, shadows, depth + 1);
                    if (node.expected) check_expr(*node.expected, shadows, depth + 1);
                    if (node.desired) check_expr(*node.desired, shadows, depth + 1);
                }
            },
            expr.node);
    }

    void check_stmts(const std::vector<Stmt>& stmts, ShadowStack& shadows, uint32_t depth = 0) {
        if (captured || depth > kMaxIrDepth) return;
        shadows.emplace_back();
        for (const auto& s : stmts) {
            if (captured) break;
            std::visit(
                [&](const auto& node) {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Stmt::Let>) {
                        if (node.init) check_expr(*node.init, shadows, depth + 1);
                        shadows.back().insert(node.name);
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        check_expr(node.value, shadows, depth + 1);
                        check_var(node.name, shadows);
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        check_expr(node.cond, shadows, depth + 1);
                        check_stmts(node.then_body, shadows, depth + 1);
                        check_stmts(node.else_body, shadows, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::While>) {
                        check_expr(node.cond, shadows, depth + 1);
                        for (const auto& inv : node.invariants) check_expr(inv, shadows, depth + 1);
                        if (node.decreases) check_expr(*node.decreases, shadows, depth + 1);
                        check_stmts(node.body, shadows, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                        if (node.value) check_expr(*node.value, shadows, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                        check_expr(node.expr, shadows, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                         std::is_same_v<T, Stmt::DerefAssign>) {
                        check_expr(node.value, shadows, depth + 1);
                        check_var(node.var_name, shadows);
                    } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                        check_expr(node.scrutinee, shadows, depth + 1);
                        for (const auto& arm : node.arms) {
                            shadows.emplace_back();
                            if (arm.bind_name) shadows.back().insert(*arm.bind_name);
                            check_stmts(arm.body, shadows, depth + 1);
                            shadows.pop_back();
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                        check_expr(node.index, shadows, depth + 1);
                        check_expr(node.value, shadows, depth + 1);
                        check_var(node.var_name, shadows);
                    } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                        check_expr(node.offset, shadows, depth + 1);
                        check_expr(node.value, shadows, depth + 1);
                        check_var(node.var_name, shadows);
                    } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                        check_expr(node.dst, shadows, depth + 1);
                        check_expr(node.dst_ofs, shadows, depth + 1);
                        check_expr(node.src, shadows, depth + 1);
                        check_expr(node.src_ofs, shadows, depth + 1);
                        check_expr(node.len, shadows, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                        check_expr(node.target, shadows, depth + 1);
                        check_expr(node.value, shadows, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                        check_expr(node.mutex_expr, shadows, depth + 1);
                        shadows.emplace_back();
                        shadows.back().insert(node.guard_name);
                        check_stmts(node.body, shadows, depth + 1);
                        shadows.pop_back();
                    }
                },
                s.node);
        }
        shadows.pop_back();
    }
};

bool would_var_be_captured_in_expr_list(const std::vector<Expr>& exprs,
                                        const ShadowStack& base_shadows,
                                        std::string_view old_name,
                                        std::string_view new_name) {
    CaptureChecker cc{old_name, new_name, false};
    for (const auto& e : exprs) {
        cc.check_expr(e, base_shadows);
        if (cc.captured) return true;
    }
    return false;
}

}  // namespace

bool would_var_be_captured_in_func(const FuncDecl& fn,
                                   std::string_view old_name,
                                   std::string_view new_name) {
    if (old_name == new_name) return false;
    ShadowStack shadows(1);
    for (const auto& p : fn.params) shadows[0].insert(p.name);
    if (would_var_be_captured_in_expr_list(fn.requires_exprs, shadows, old_name, new_name)) {
        return true;
    }
    ShadowStack es = shadows;
    es[0].insert("result");
    if (would_var_be_captured_in_expr_list(fn.ensures_exprs, es, old_name, new_name)) {
        return true;
    }
    CaptureChecker cc{old_name, new_name, false};
    cc.check_stmts(fn.body, shadows);
    return cc.captured;
}

bool would_var_be_captured_in_extern(const ExternFuncDecl& ext,
                                     std::string_view old_name,
                                     std::string_view new_name) {
    if (old_name == new_name) return false;
    ShadowStack shadows(1);
    for (const auto& p : ext.params) shadows[0].insert(p.name);
    if (would_var_be_captured_in_expr_list(ext.requires_exprs, shadows, old_name, new_name)) {
        return true;
    }
    ShadowStack es = shadows;
    es[0].insert("result");
    return would_var_be_captured_in_expr_list(ext.ensures_exprs, es, old_name, new_name);
}

bool would_global_rename_be_captured(const TelosModule& mod,
                                     std::string_view old_name,
                                     std::string_view new_name) {
    if (old_name == new_name) {
        return false;
    }
    for (const auto& fn : mod.functions) {
        if (would_var_be_captured_in_func(fn, old_name, new_name)) return true;
    }
    for (const auto& ext : mod.externs) {
        if (would_var_be_captured_in_extern(ext, old_name, new_name)) return true;
    }
    return false;
}

}  // namespace refactor_detail

// ============================================================================
// apply_workspace_patch_in_memory
// ============================================================================

std::vector<TelosModule> apply_workspace_patch_in_memory(const std::vector<TelosModule>& base,
                                                         const WorkspacePatch& patch) {
    std::unordered_set<std::string> removed_mods(patch.remove_modules.begin(),
                                                 patch.remove_modules.end());
    std::vector<TelosModule> out;
    out.reserve(base.size() + patch.add_modules.size());

    for (const auto& m : base) {
        if (removed_mods.contains(m.module_name)) {
            continue;
        }
        TelosModule staged = m;
        if (auto pit = patch.module_patches.find(staged.module_name);
            pit != patch.module_patches.end()) {
            const TelosPatch& p = pit->second;

            // remove_import_modules
            if (!p.remove_import_modules.empty()) {
                std::unordered_set<std::string> rem(p.remove_import_modules.begin(),
                                                    p.remove_import_modules.end());
                staged.imports.erase(
                    std::remove_if(staged.imports.begin(), staged.imports.end(),
                                   [&](const ImportDecl& imp) {
                                       return rem.contains(imp.module_name);
                                   }),
                    staged.imports.end());
            }

            // upsert_imports (match strictly by (module_name, effective_alias))
            for (const auto& imp : p.upsert_imports) {
                auto it = std::find_if(staged.imports.begin(), staged.imports.end(),
                                       [&](const ImportDecl& existing) {
                                           return existing.module_name == imp.module_name &&
                                                  existing.effective_alias() == imp.effective_alias();
                                       });
                if (it != staged.imports.end()) {
                    *it = imp;
                } else {
                    staged.imports.push_back(imp);
                }
            }

            // remove_struct_names / remove_enum_names
            for (const auto& name : p.remove_struct_names) {
                staged.structs.erase(
                    std::remove_if(staged.structs.begin(), staged.structs.end(),
                                   [&](const StructDecl& s) { return s.name == name; }),
                    staged.structs.end());
            }
            for (const auto& name : p.remove_enum_names) {
                staged.enums.erase(
                    std::remove_if(staged.enums.begin(), staged.enums.end(),
                                   [&](const EnumDecl& e) { return e.name == name; }),
                    staged.enums.end());
            }

            // upsert_structs / upsert_enums
            for (const auto& s : p.upsert_structs) {
                auto it = std::find_if(staged.structs.begin(), staged.structs.end(),
                                       [&](const StructDecl& e) { return e.name == s.name; });
                if (it != staged.structs.end()) {
                    *it = s;
                } else {
                    staged.structs.push_back(s);
                }
            }
            for (const auto& e : p.upsert_enums) {
                auto it = std::find_if(staged.enums.begin(), staged.enums.end(),
                                       [&](const EnumDecl& ex) { return ex.name == e.name; });
                if (it != staged.enums.end()) {
                    *it = e;
                } else {
                    staged.enums.push_back(e);
                }
            }

            // remove_global_ids / remove_symbol_ids
            for (const auto& id : p.remove_global_ids) {
                staged.globals.erase(
                    std::remove_if(staged.globals.begin(), staged.globals.end(),
                                   [&](const GlobalDecl& g) { return g.id == id; }),
                    staged.globals.end());
            }
            for (const auto& id : p.remove_symbol_ids) {
                staged.externs.erase(
                    std::remove_if(staged.externs.begin(), staged.externs.end(),
                                   [&](const ExternFuncDecl& ext) { return ext.id == id; }),
                    staged.externs.end());
                staged.functions.erase(
                    std::remove_if(staged.functions.begin(), staged.functions.end(),
                                   [&](const FuncDecl& fn) { return fn.id == id; }),
                    staged.functions.end());
            }

            // upsert_globals / upsert_externs / upsert_functions
            for (const auto& g : p.upsert_globals) {
                auto it = std::find_if(staged.globals.begin(), staged.globals.end(),
                                       [&](const GlobalDecl& ex) { return ex.id == g.id; });
                if (it != staged.globals.end()) {
                    *it = g;
                } else {
                    staged.globals.push_back(g);
                }
            }
            for (const auto& ext : p.upsert_externs) {
                auto it = std::find_if(staged.externs.begin(), staged.externs.end(),
                                       [&](const ExternFuncDecl& ex) { return ex.id == ext.id; });
                if (it != staged.externs.end()) {
                    *it = ext;
                } else {
                    staged.externs.push_back(ext);
                }
            }
            for (const auto& fn : p.upsert_functions) {
                auto it = std::find_if(staged.functions.begin(), staged.functions.end(),
                                       [&](const FuncDecl& ex) { return ex.id == fn.id; });
                if (it != staged.functions.end()) {
                    *it = fn;
                } else {
                    staged.functions.push_back(fn);
                }
            }

            // rename_symbols
            for (const auto& r : p.rename_symbols) {
                for (auto& fn : staged.functions) {
                    if (fn.id == r.id) fn.name = r.new_name;
                }
                for (auto& ext : staged.externs) {
                    if (ext.id == r.id) ext.c_name = r.new_name;
                }
                for (auto& g : staged.globals) {
                    if (g.id == r.id) g.name = r.new_name;
                }
            }

            // remove_test_ids / upsert_tests
            for (const auto& tid : p.remove_test_ids) {
                staged.tests.erase(
                    std::remove_if(staged.tests.begin(), staged.tests.end(),
                                   [&](const TestDecl& t) { return t.id == tid; }),
                    staged.tests.end());
            }
            for (const auto& t : p.upsert_tests) {
                auto it = std::find_if(staged.tests.begin(), staged.tests.end(),
                                       [&](const TestDecl& ex) { return ex.id == t.id; });
                if (it != staged.tests.end()) {
                    *it = t;
                } else {
                    staged.tests.push_back(t);
                }
            }

            if (uses_v6_features(staged) && staged.ir_version < 6) {
                staged.ir_version = 6;
            } else if (uses_v5_features(staged) && staged.ir_version < 5) {
                staged.ir_version = 5;
            } else if (uses_v4_features(staged) && staged.ir_version < 4) {
                staged.ir_version = 4;
            } else if (uses_v3_features(staged) && staged.ir_version < 3) {
                staged.ir_version = 3;
            } else if (uses_v2_features(staged) && staged.ir_version < 2) {
                staged.ir_version = 2;
            }
        }
        out.push_back(std::move(staged));
    }

    for (const auto& add_m : patch.add_modules) {
        auto it = std::find_if(out.begin(), out.end(), [&](const TelosModule& existing) {
            return existing.module_name == add_m.module_name;
        });
        if (it != out.end()) {
            *it = add_m;
        } else {
            out.push_back(add_m);
        }
    }

    return out;
}

// ============================================================================
// TelosRefactorEngine::rename_symbol
// ============================================================================

RefactorResult TelosRefactorEngine::rename_symbol(const std::vector<TelosModule>& mods,
                                                  const RenameSymbolRequest& req) {
    using namespace refactor_detail;
    RefactorResult res;

    const TelosModule* def_mod = find_module(mods, req.module_name);
    if (def_mod == nullptr) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.module_name",
            "Unknown module '" + req.module_name + "'",
            "existing workspace module",
            req.module_name));
        return res;
    }

    std::string resolve_err;
    const auto resolved = resolve_decl_in_module(*def_mod, req.symbol_id_or_name, resolve_err);
    if (!resolved.has_value()) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.symbol_id_or_name",
            resolve_err,
            "existing fn, global, struct, or enum in module '" + req.module_name + "'",
            req.symbol_id_or_name));
        return res;
    }

    std::string target_name = req.new_name;
    std::string target_id = req.new_id;

    if (resolved->kind == SymbolKindTag::Struct || resolved->kind == SymbolKindTag::Enum) {
        if (target_name.empty()) {
            target_name = target_id;
        }
        target_id = target_name;
        if (!is_valid_identifier(target_name) || is_reserved_type_name(target_name)) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DomainValidationFailed,
                "RefactorPreconditionFailed",
                "$.new_name",
                "Invalid type name '" + target_name + "'",
                "valid non-reserved identifier [A-Za-z_][A-Za-z0-9_]*",
                target_name));
            return res;
        }
    } else {
        if (!is_valid_identifier(target_name)) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DomainValidationFailed,
                "RefactorPreconditionFailed",
                "$.new_name",
                "Invalid symbol name '" + target_name + "'",
                "valid identifier [A-Za-z_][A-Za-z0-9_]*",
                target_name));
            return res;
        }
        if (target_id.empty()) {
            target_id = (resolved->kind == SymbolKindTag::Func ? "fn:" : "g:") + target_name;
        }
        if (!is_valid_symbol_id(target_id)) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DomainValidationFailed,
                "RefactorPreconditionFailed",
                "$.new_id",
                "Invalid symbol id '" + target_id + "'",
                "non-empty symbol id without '::' or whitespace",
                target_id));
            return res;
        }
    }

    // Export-C guard
    if (resolved->kind == SymbolKindTag::Func) {
        const auto& fn = def_mod->functions[resolved->index];
        if (fn.export_c && !req.allow_export_c_rename) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DomainValidationFailed,
                "RefactorPreconditionFailed",
                "$.symbol_id_or_name",
                "Cannot rename export_c function '" + fn.id +
                    "' unless allow_export_c_rename is true",
                "allow_export_c_rename == true",
                "false"));
            return res;
        }
    }

    if (resolved->id == target_id && resolved->name == target_name) {
        res.ok = true;
        res.summary.push_back("No-op rename of '" + resolved->id + "'");
        return res;
    }

    // Collision checks in defining module
    if (resolved->kind == SymbolKindTag::Struct || resolved->kind == SymbolKindTag::Enum) {
        for (size_t i = 0; i < def_mod->structs.size(); ++i) {
            if (resolved->kind == SymbolKindTag::Struct && i == resolved->index) continue;
            if (def_mod->structs[i].name == target_name) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.new_name",
                    "Type name '" + target_name + "' collides with existing struct in module '" +
                        def_mod->module_name + "'",
                    "distinct type name",
                    target_name));
                return res;
            }
        }
        for (size_t i = 0; i < def_mod->enums.size(); ++i) {
            if (resolved->kind == SymbolKindTag::Enum && i == resolved->index) continue;
            if (def_mod->enums[i].name == target_name) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.new_name",
                    "Type name '" + target_name + "' collides with existing enum in module '" +
                        def_mod->module_name + "'",
                    "distinct type name",
                    target_name));
                return res;
            }
        }
    } else {
        for (size_t i = 0; i < def_mod->functions.size(); ++i) {
            if (resolved->kind == SymbolKindTag::Func && i == resolved->index) continue;
            if (def_mod->functions[i].id == target_id || def_mod->functions[i].name == target_name) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.new_name",
                    "Symbol '" + target_id + "' / '" + target_name +
                        "' collides with existing function '" + def_mod->functions[i].id +
                        "' in module '" + def_mod->module_name + "'",
                    "distinct symbol id and name",
                    target_name));
                return res;
            }
        }
        for (size_t i = 0; i < def_mod->globals.size(); ++i) {
            if (resolved->kind == SymbolKindTag::Global && i == resolved->index) continue;
            if (def_mod->globals[i].id == target_id || def_mod->globals[i].name == target_name) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.new_name",
                    "Symbol '" + target_id + "' / '" + target_name +
                        "' collides with existing global '" + def_mod->globals[i].id +
                        "' in module '" + def_mod->module_name + "'",
                    "distinct symbol id and name",
                    target_name));
                return res;
            }
        }
        for (const auto& ext : def_mod->externs) {
            if (ext.id == target_id || ext.c_name == target_name) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.new_name",
                    "Symbol '" + target_id + "' / '" + target_name +
                        "' collides with existing extern '" + ext.id + "' in module '" +
                        def_mod->module_name + "'",
                    "distinct symbol id and name",
                    target_name));
                return res;
            }
        }
    }

    // Cross-module export_c C-symbol collision check
    if (resolved->kind == SymbolKindTag::Func && def_mod->functions[resolved->index].export_c) {
        for (const auto& other : mods) {
            if (other.module_name == def_mod->module_name) continue;
            for (const auto& fn : other.functions) {
                if (fn.export_c && fn.name == target_name) {
                    res.diagnostics.push_back(make_diag(
                        dendron::ErrorCode::DuplicateDefinition,
                        "SymbolCollision",
                        "$.new_name",
                        "Renamed export_c symbol '" + target_name +
                            "' collides with export_c function in module '" + other.module_name + "'",
                        "unique export_c C symbol name",
                        target_name));
                    return res;
                }
            }
        }
    }

    // Global capture guard: reject if renaming global old_name -> target_name would be captured
    // by a local binding named target_name in any scope that references the global.
    if (resolved->kind == SymbolKindTag::Global &&
        would_global_rename_be_captured(*def_mod, resolved->name, target_name)) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DuplicateDefinition,
            "SymbolCollision",
            "$.new_name",
            "Renaming global '" + resolved->name + "' to '" + target_name +
                "' would be captured by a local variable named '" + target_name + "'",
            "non-shadowed global name",
            target_name));
        return res;
    }

    // Apply rewrites to defining module and all importing modules
    for (const auto& orig_mod : mods) {
        TelosModule mod = orig_mod;
        AstRewriteRules rules;

        if (mod.module_name == def_mod->module_name) {
            // Update the declaration itself
            switch (resolved->kind) {
                case SymbolKindTag::Func:
                    mod.functions[resolved->index].id = target_id;
                    mod.functions[resolved->index].name = target_name;
                    rules.rewrite_callee_id = [&](std::string_view id) -> std::optional<std::string> {
                        if (id == resolved->id) return target_id;
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Global:
                    mod.globals[resolved->index].id = target_id;
                    mod.globals[resolved->index].name = target_name;
                    rules.rewrite_var_name = [&](std::string_view v) -> std::optional<std::string> {
                        if (v == resolved->name) return target_name;
                        if (v == resolved->id) return target_id;
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Struct:
                    mod.structs[resolved->index].name = target_name;
                    rules.rewrite_struct_type = [&](std::string_view n) -> std::optional<std::string> {
                        if (n == resolved->name) return target_name;
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Enum:
                    mod.enums[resolved->index].name = target_name;
                    rules.rewrite_enum_type = [&](std::string_view n) -> std::optional<std::string> {
                        if (n == resolved->name) return target_name;
                        return std::nullopt;
                    };
                    break;
            }
        } else {
            // Collect aliases in `mod` that bind `def_mod->module_name`
            std::vector<std::string> matching_aliases;
            for (auto& imp : mod.imports) {
                if (imp.module_name == def_mod->module_name) {
                    matching_aliases.emplace_back(imp.effective_alias());
                    for (auto& sym : imp.symbols) {
                        if (import_symbol_matches(sym, resolved->kind, resolved->id, resolved->name)) {
                            sym = rewrite_import_symbol_entry(
                                sym, resolved->kind, resolved->id, resolved->name, target_id, target_name);
                        }
                    }
                }
            }
            if (matching_aliases.empty()) {
                continue;
            }

            std::unordered_set<std::string> alias_set(matching_aliases.begin(), matching_aliases.end());
            switch (resolved->kind) {
                case SymbolKindTag::Func:
                    rules.rewrite_callee_id = [&, alias_set](std::string_view qid) -> std::optional<std::string> {
                        const auto q = split_qualified_name(qid);
                        if (!q.has_value() || !alias_set.contains(std::string(q->alias))) {
                            return std::nullopt;
                        }
                        if (q->local == resolved->id) {
                            return std::string(q->alias) + "::" + target_id;
                        }
                        if (q->local == resolved->name) {
                            return std::string(q->alias) + "::" + target_name;
                        }
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Global:
                    rules.rewrite_var_name = [&, alias_set](std::string_view qv) -> std::optional<std::string> {
                        const auto q = split_qualified_name(qv);
                        if (!q.has_value() || !alias_set.contains(std::string(q->alias))) {
                            return std::nullopt;
                        }
                        if (q->local == resolved->name) {
                            return std::string(q->alias) + "::" + target_name;
                        }
                        if (q->local == resolved->id) {
                            return std::string(q->alias) + "::" + target_id;
                        }
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Struct:
                    rules.rewrite_struct_type = [&, alias_set](std::string_view qn) -> std::optional<std::string> {
                        const auto q = split_qualified_name(qn);
                        if (!q.has_value() || !alias_set.contains(std::string(q->alias))) {
                            return std::nullopt;
                        }
                        if (q->local == resolved->name) {
                            return std::string(q->alias) + "::" + target_name;
                        }
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Enum:
                    rules.rewrite_enum_type = [&, alias_set](std::string_view qn) -> std::optional<std::string> {
                        const auto q = split_qualified_name(qn);
                        if (!q.has_value() || !alias_set.contains(std::string(q->alias))) {
                            return std::nullopt;
                        }
                        if (q->local == resolved->name) {
                            return std::string(q->alias) + "::" + target_name;
                        }
                        return std::nullopt;
                    };
                    break;
            }
        }

        for (auto& s : mod.structs) rewrite_struct_decl(s, rules);
        for (auto& e : mod.enums) rewrite_enum_decl(e, rules);
        for (auto& g : mod.globals) rewrite_global_decl(g, rules);
        for (auto& ext : mod.externs) rewrite_extern_decl(ext, rules);
        for (auto& fn : mod.functions) rewrite_func_decl(fn, rules);
        for (auto& t : mod.tests) rewrite_test_decl(t, rules);

        if (auto p = diff_module_to_patch(orig_mod, mod); p.has_value()) {
            res.patch.module_patches.emplace(mod.module_name, std::move(*p));
        }
    }

    res.ok = true;
    res.summary.push_back("Renamed " + def_mod->module_name + "::" + resolved->id + " -> " +
                          target_id + " (name '" + target_name + "') across " +
                          std::to_string(res.patch.module_patches.size()) + " module(s)");
    return res;
}

// ============================================================================
// TelosRefactorEngine::move_symbol
// ============================================================================

namespace {

using namespace refactor_detail;

struct DeclRefs {
    std::set<std::string> local_funcs;     // local fn ids
    std::set<std::string> local_externs;   // local extern ids
    std::set<std::string> local_globals;   // local global ids
    std::set<std::string> local_structs;   // local struct names
    std::set<std::string> local_enums;     // local enum names
    // alias -> set of local symbol strings ("fn:...", "g:...", "struct:...", "enum:...", or raw local)
    std::unordered_map<std::string, std::set<std::string>> imported_by_alias;
};

void collect_refs_in_type(const TelosType& t,
                          const TelosModule& owner_mod,
                          DeclRefs& refs,
                          uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) return;
    if (t.kind == TypeKind::Struct) {
        if (const auto q = split_qualified_name(t.name); q.has_value()) {
            refs.imported_by_alias[std::string(q->alias)].insert("struct:" + std::string(q->local));
        } else {
            for (const auto& s : owner_mod.structs) {
                if (s.name == t.name) refs.local_structs.insert(s.name);
            }
        }
    } else if (t.kind == TypeKind::Enum) {
        if (const auto q = split_qualified_name(t.name); q.has_value()) {
            refs.imported_by_alias[std::string(q->alias)].insert("enum:" + std::string(q->local));
        } else {
            for (const auto& e : owner_mod.enums) {
                if (e.name == t.name) refs.local_enums.insert(e.name);
            }
        }
    }
    if (t.elem) collect_refs_in_type(*t.elem, owner_mod, refs, depth + 1);
    if (t.err_type) collect_refs_in_type(*t.err_type, owner_mod, refs, depth + 1);
}

void collect_refs_in_expr(const Expr& expr,
                          const TelosModule& owner_mod,
                          const ShadowStack& shadows,
                          DeclRefs& refs,
                          uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    auto record_var = [&](std::string_view v) {
        if (const auto q = split_qualified_name(v); q.has_value()) {
            const std::string local(q->local);
            const std::string tagged =
                (local.starts_with("g:") || local.starts_with("global:"))
                    ? local
                    : ("global:" + local);
            refs.imported_by_alias[std::string(q->alias)].insert(tagged);
            return;
        }
        if (is_shadowed(shadows, v)) return;
        for (const auto& g : owner_mod.globals) {
            if (g.name == v || g.id == v) {
                refs.local_globals.insert(g.id);
            }
        }
    };

    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Var>) {
                record_var(node.name);
            } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                 std::is_same_v<T, Expr::BorrowMut> ||
                                 std::is_same_v<T, Expr::BufAsSlice> ||
                                 std::is_same_v<T, Expr::BufAsMutSlice>) {
                record_var(node.var_name);
            } else if constexpr (std::is_same_v<T, Expr::Join>) {
                record_var(node.handle_var);
            } else if constexpr (std::is_same_v<T, Expr::Unary> ||
                                 std::is_same_v<T, Expr::Deref>) {
                if (node.operand) collect_refs_in_expr(*node.operand, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                collect_refs_in_type(node.target_type, owner_mod, refs);
                if (node.operand) collect_refs_in_expr(*node.operand, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) collect_refs_in_expr(*node.lhs, owner_mod, shadows, refs, depth + 1);
                if (node.rhs) collect_refs_in_expr(*node.rhs, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Call> ||
                                 std::is_same_v<T, Expr::Spawn>) {
                if (const auto q = split_qualified_name(node.callee_id); q.has_value()) {
                    refs.imported_by_alias[std::string(q->alias)].insert(std::string(q->local));
                } else {
                    for (const auto& f : owner_mod.functions) {
                        if (f.id == node.callee_id) refs.local_funcs.insert(f.id);
                    }
                    for (const auto& ext : owner_mod.externs) {
                        if (ext.id == node.callee_id) refs.local_externs.insert(ext.id);
                    }
                }
                for (const auto& a : node.args) {
                    collect_refs_in_expr(a, owner_mod, shadows, refs, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                if (const auto q = split_qualified_name(node.type_name); q.has_value()) {
                    refs.imported_by_alias[std::string(q->alias)].insert(
                        "struct:" + std::string(q->local));
                } else {
                    for (const auto& s : owner_mod.structs) {
                        if (s.name == node.type_name) refs.local_structs.insert(s.name);
                    }
                }
                for (const auto& fv : node.field_values) {
                    collect_refs_in_expr(fv, owner_mod, shadows, refs, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) collect_refs_in_expr(*node.base, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (const auto q = split_qualified_name(node.enum_name); q.has_value()) {
                    refs.imported_by_alias[std::string(q->alias)].insert(
                        "enum:" + std::string(q->local));
                } else {
                    for (const auto& e : owner_mod.enums) {
                        if (e.name == node.enum_name) refs.local_enums.insert(e.name);
                    }
                }
                if (node.payload) {
                    collect_refs_in_expr(*node.payload, owner_mod, shadows, refs, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                collect_refs_in_type(node.ok_type, owner_mod, refs);
                collect_refs_in_type(node.err_type, owner_mod, refs);
                if (node.value) collect_refs_in_expr(*node.value, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) collect_refs_in_expr(*node.slice, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) collect_refs_in_expr(*node.slice, owner_mod, shadows, refs, depth + 1);
                if (node.index) collect_refs_in_expr(*node.index, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                if (node.slice) collect_refs_in_expr(*node.slice, owner_mod, shadows, refs, depth + 1);
                if (node.offset) collect_refs_in_expr(*node.offset, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice) collect_refs_in_expr(*node.slice, owner_mod, shadows, refs, depth + 1);
                if (node.start) collect_refs_in_expr(*node.start, owner_mod, shadows, refs, depth + 1);
                if (node.len) collect_refs_in_expr(*node.len, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                collect_refs_in_type(node.elem_type, owner_mod, refs);
                if (node.value) collect_refs_in_expr(*node.value, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                collect_refs_in_type(node.elem_type, owner_mod, refs);
                if (node.len) collect_refs_in_expr(*node.len, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                collect_refs_in_type(node.elem_type, owner_mod, refs);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                if (node.cap) collect_refs_in_expr(*node.cap, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                collect_refs_in_type(node.elem_type, owner_mod, refs);
                if (node.len) collect_refs_in_expr(*node.len, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                 std::is_same_v<T, Expr::ArenaCap>) {
                if (node.arena) collect_refs_in_expr(*node.arena, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) collect_refs_in_expr(*node.buf, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                collect_refs_in_type(node.elem_type, owner_mod, refs);
                if (node.init) collect_refs_in_expr(*node.init, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                if (node.target) collect_refs_in_expr(*node.target, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                if (node.target) collect_refs_in_expr(*node.target, owner_mod, shadows, refs, depth + 1);
                if (node.delta) collect_refs_in_expr(*node.delta, owner_mod, shadows, refs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                if (node.target) collect_refs_in_expr(*node.target, owner_mod, shadows, refs, depth + 1);
                if (node.expected) collect_refs_in_expr(*node.expected, owner_mod, shadows, refs, depth + 1);
                if (node.desired) collect_refs_in_expr(*node.desired, owner_mod, shadows, refs, depth + 1);
            }
        },
        expr.node);
}

void collect_refs_in_stmts(const std::vector<Stmt>& stmts,
                           const TelosModule& owner_mod,
                           ShadowStack& shadows,
                           DeclRefs& refs,
                           uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    shadows.emplace_back();
    auto record_var = [&](std::string_view v) {
        if (const auto q = split_qualified_name(v); q.has_value()) {
            const std::string local(q->local);
            const std::string tagged =
                (local.starts_with("g:") || local.starts_with("global:"))
                    ? local
                    : ("global:" + local);
            refs.imported_by_alias[std::string(q->alias)].insert(tagged);
            return;
        }
        if (is_shadowed(shadows, v)) return;
        for (const auto& g : owner_mod.globals) {
            if (g.name == v || g.id == v) refs.local_globals.insert(g.id);
        }
    };

    for (const auto& s : stmts) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    collect_refs_in_type(node.type, owner_mod, refs);
                    if (node.init) collect_refs_in_expr(*node.init, owner_mod, shadows, refs, depth + 1);
                    shadows.back().insert(node.name);
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    collect_refs_in_expr(node.value, owner_mod, shadows, refs, depth + 1);
                    record_var(node.name);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    collect_refs_in_expr(node.cond, owner_mod, shadows, refs, depth + 1);
                    collect_refs_in_stmts(node.then_body, owner_mod, shadows, refs, depth + 1);
                    collect_refs_in_stmts(node.else_body, owner_mod, shadows, refs, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    collect_refs_in_expr(node.cond, owner_mod, shadows, refs, depth + 1);
                    for (const auto& inv : node.invariants) {
                        collect_refs_in_expr(inv, owner_mod, shadows, refs, depth + 1);
                    }
                    if (node.decreases) {
                        collect_refs_in_expr(*node.decreases, owner_mod, shadows, refs, depth + 1);
                    }
                    collect_refs_in_stmts(node.body, owner_mod, shadows, refs, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value) collect_refs_in_expr(*node.value, owner_mod, shadows, refs, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    collect_refs_in_expr(node.expr, owner_mod, shadows, refs, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    collect_refs_in_expr(node.value, owner_mod, shadows, refs, depth + 1);
                    record_var(node.var_name);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    collect_refs_in_expr(node.scrutinee, owner_mod, shadows, refs, depth + 1);
                    for (const auto& arm : node.arms) {
                        shadows.emplace_back();
                        if (arm.bind_name) shadows.back().insert(*arm.bind_name);
                        collect_refs_in_stmts(arm.body, owner_mod, shadows, refs, depth + 1);
                        shadows.pop_back();
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    collect_refs_in_expr(node.index, owner_mod, shadows, refs, depth + 1);
                    collect_refs_in_expr(node.value, owner_mod, shadows, refs, depth + 1);
                    record_var(node.var_name);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    collect_refs_in_expr(node.offset, owner_mod, shadows, refs, depth + 1);
                    collect_refs_in_expr(node.value, owner_mod, shadows, refs, depth + 1);
                    record_var(node.var_name);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    collect_refs_in_expr(node.dst, owner_mod, shadows, refs, depth + 1);
                    collect_refs_in_expr(node.dst_ofs, owner_mod, shadows, refs, depth + 1);
                    collect_refs_in_expr(node.src, owner_mod, shadows, refs, depth + 1);
                    collect_refs_in_expr(node.src_ofs, owner_mod, shadows, refs, depth + 1);
                    collect_refs_in_expr(node.len, owner_mod, shadows, refs, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    collect_refs_in_expr(node.target, owner_mod, shadows, refs, depth + 1);
                    collect_refs_in_expr(node.value, owner_mod, shadows, refs, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    collect_refs_in_expr(node.mutex_expr, owner_mod, shadows, refs, depth + 1);
                    shadows.emplace_back();
                    shadows.back().insert(node.guard_name);
                    collect_refs_in_stmts(node.body, owner_mod, shadows, refs, depth + 1);
                    shadows.pop_back();
                }
            },
            s.node);
    }
    shadows.pop_back();
}

void collect_refs_in_extern(const ExternFuncDecl& ext,
                            const TelosModule& owner_mod,
                            DeclRefs& refs) {
    ShadowStack shadows(1);
    for (const auto& p : ext.params) {
        collect_refs_in_type(p.type, owner_mod, refs);
        shadows[0].insert(p.name);
    }
    collect_refs_in_type(ext.ret_type, owner_mod, refs);
    for (const auto& r : ext.requires_exprs) collect_refs_in_expr(r, owner_mod, shadows, refs);
    ShadowStack es = shadows;
    es[0].insert("result");
    for (const auto& e : ext.ensures_exprs) collect_refs_in_expr(e, owner_mod, es, refs);
}

void collect_refs_in_func(const FuncDecl& fn, const TelosModule& owner_mod, DeclRefs& refs) {
    ShadowStack shadows(1);
    for (const auto& p : fn.params) {
        collect_refs_in_type(p.type, owner_mod, refs);
        shadows[0].insert(p.name);
    }
    collect_refs_in_type(fn.ret_type, owner_mod, refs);
    for (const auto& r : fn.requires_exprs) collect_refs_in_expr(r, owner_mod, shadows, refs);
    ShadowStack es = shadows;
    es[0].insert("result");
    for (const auto& e : fn.ensures_exprs) collect_refs_in_expr(e, owner_mod, es, refs);
    collect_refs_in_stmts(fn.body, owner_mod, shadows, refs);
}

void collect_refs_in_module(const TelosModule& mod, DeclRefs& refs) {
    for (const auto& s : mod.structs) {
        for (const auto& f : s.fields) collect_refs_in_type(f.type, mod, refs);
    }
    for (const auto& e : mod.enums) {
        for (const auto& v : e.variants) {
            if (v.payload) collect_refs_in_type(*v.payload, mod, refs);
        }
    }
    ShadowStack empty;
    for (const auto& g : mod.globals) {
        collect_refs_in_type(g.type, mod, refs);
        collect_refs_in_expr(g.init, mod, empty, refs);
    }
    for (const auto& ext : mod.externs) {
        collect_refs_in_extern(ext, mod, refs);
    }
    for (const auto& fn : mod.functions) {
        collect_refs_in_func(fn, mod, refs);
    }
    for (const auto& t : mod.tests) {
        if (const auto q = split_qualified_name(t.target_fn_id); q.has_value()) {
            refs.imported_by_alias[std::string(q->alias)].insert(std::string(q->local));
        } else {
            for (const auto& f : mod.functions) {
                if (f.id == t.target_fn_id) refs.local_funcs.insert(f.id);
            }
        }
        for (const auto& a : t.args) collect_refs_in_expr(a, mod, empty, refs);
        if (t.expected_ret) collect_refs_in_expr(*t.expected_ret, mod, empty, refs);
    }
}

std::string ensure_import_for_module(TelosModule& mod,
                                     const std::string& target_module_name,
                                     const std::string& preferred_alias,
                                     const std::vector<std::string>& required_symbols) {
    for (auto& imp : mod.imports) {
        if (imp.module_name == target_module_name) {
            if (!imp.symbols.empty()) {
                for (const auto& sym : required_symbols) {
                    if (std::find(imp.symbols.begin(), imp.symbols.end(), sym) == imp.symbols.end()) {
                        imp.symbols.push_back(sym);
                    }
                }
            }
            return std::string(imp.effective_alias());
        }
    }

    std::unordered_set<std::string> used_aliases;
    for (const auto& imp : mod.imports) {
        used_aliases.emplace(imp.effective_alias());
    }

    std::string chosen;
    if (is_valid_identifier(target_module_name) && !used_aliases.contains(target_module_name)) {
        chosen = target_module_name;
    } else if (!preferred_alias.empty() && is_valid_identifier(preferred_alias) &&
               !used_aliases.contains(preferred_alias)) {
        chosen = preferred_alias;
    } else {
        std::string base = is_valid_identifier(target_module_name) ? target_module_name : "mod";
        for (size_t suffix = 1;; ++suffix) {
            std::string cand = base + "_" + std::to_string(suffix);
            if (!used_aliases.contains(cand)) {
                chosen = std::move(cand);
                break;
            }
        }
    }

    ImportDecl imp;
    imp.module_name = target_module_name;
    imp.alias = chosen;
    // Empty symbols = wildcard import of public declarations (keeps downstream clean)
    mod.imports.push_back(std::move(imp));
    return chosen;
}

// Transitively promote any Private local structs/enums/globals/functions exposed by
// public signatures or public function contracts (requires/ensures).
bool promote_public_closure(TelosModule& mod,
                            SymbolKindTag root_kind,
                            const std::string& root_key,
                            std::string& err_out) {
    std::vector<std::pair<SymbolKindTag, std::string>> worklist;
    std::set<std::pair<SymbolKindTag, std::string>> seen;
    auto enqueue = [&](SymbolKindTag k, const std::string& key) {
        if (seen.insert({k, key}).second) {
            worklist.emplace_back(k, key);
        }
    };
    enqueue(root_kind, root_key);

    while (!worklist.empty()) {
        const auto [kind, key] = worklist.back();
        worklist.pop_back();
        DeclRefs exposed;

        switch (kind) {
            case SymbolKindTag::Struct: {
                for (auto& s : mod.structs) {
                    if (s.name != key) continue;
                    s.visibility = Visibility::Public;
                    for (const auto& f : s.fields) collect_refs_in_type(f.type, mod, exposed);
                    break;
                }
                break;
            }
            case SymbolKindTag::Enum: {
                for (auto& e : mod.enums) {
                    if (e.name != key) continue;
                    e.visibility = Visibility::Public;
                    for (const auto& v : e.variants) {
                        if (v.payload) collect_refs_in_type(*v.payload, mod, exposed);
                    }
                    break;
                }
                break;
            }
            case SymbolKindTag::Global: {
                for (auto& g : mod.globals) {
                    if (g.id != key) continue;
                    g.visibility = Visibility::Public;
                    collect_refs_in_type(g.type, mod, exposed);
                    break;
                }
                break;
            }
            case SymbolKindTag::Func: {
                for (auto& f : mod.functions) {
                    if (f.id != key) continue;
                    f.visibility = Visibility::Public;
                    f.visibility_explicit = true;
                    ShadowStack shadows(1);
                    for (const auto& p : f.params) {
                        collect_refs_in_type(p.type, mod, exposed);
                        shadows[0].insert(p.name);
                    }
                    collect_refs_in_type(f.ret_type, mod, exposed);
                    for (const auto& r : f.requires_exprs) collect_refs_in_expr(r, mod, shadows, exposed);
                    ShadowStack es = shadows;
                    es[0].insert("result");
                    for (const auto& e : f.ensures_exprs) collect_refs_in_expr(e, mod, es, exposed);
                    break;
                }
                break;
            }
        }

        if (!exposed.local_externs.empty()) {
            err_out = "Cannot promote '" + key + "' to Public because its contract references local extern '" +
                      *exposed.local_externs.begin() + "'";
            return false;
        }
        for (const auto& sn : exposed.local_structs) enqueue(SymbolKindTag::Struct, sn);
        for (const auto& en : exposed.local_enums) enqueue(SymbolKindTag::Enum, en);
        for (const auto& gi : exposed.local_globals) enqueue(SymbolKindTag::Global, gi);
        for (const auto& fi : exposed.local_funcs) enqueue(SymbolKindTag::Func, fi);
    }
    return true;
}

std::string canonical_import_symbol_entry(SymbolKindTag kind,
                                          const std::string& id,
                                          const std::string& name) {
    switch (kind) {
        case SymbolKindTag::Struct: return "struct:" + name;
        case SymbolKindTag::Enum: return "enum:" + name;
        case SymbolKindTag::Func: return id;
        case SymbolKindTag::Global: return id;
    }
    return id;
}

}  // namespace

RefactorResult TelosRefactorEngine::move_symbol(const std::vector<TelosModule>& mods,
                                                const MoveSymbolRequest& req) {
    using namespace refactor_detail;
    RefactorResult res;

    if (req.from_module == req.to_module) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.to_module",
            "Source and destination modules must be distinct ('" + req.from_module + "')",
            "distinct from_module and to_module",
            req.to_module));
        return res;
    }

    const TelosModule* from_orig = find_module(mods, req.from_module);
    const TelosModule* to_orig = find_module(mods, req.to_module);
    if (from_orig == nullptr) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.from_module",
            "Unknown source module '" + req.from_module + "'",
            "existing workspace module",
            req.from_module));
        return res;
    }
    if (to_orig == nullptr) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.to_module",
            "Unknown destination module '" + req.to_module + "'",
            "existing workspace module",
            req.to_module));
        return res;
    }

    std::string resolve_err;
    const auto resolved = resolve_decl_in_module(*from_orig, req.symbol_id_or_name, resolve_err);
    if (!resolved.has_value()) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.symbol_id_or_name",
            resolve_err,
            "existing fn, global, struct, or enum in module '" + req.from_module + "'",
            req.symbol_id_or_name));
        return res;
    }

    // Check collision in destination module
    if (resolved->kind == SymbolKindTag::Struct || resolved->kind == SymbolKindTag::Enum) {
        for (const auto& s : to_orig->structs) {
            if (s.name == resolved->name) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.symbol_id_or_name",
                    "Destination module '" + to_orig->module_name + "' already defines struct '" +
                        resolved->name + "'",
                    "unique type name in destination module",
                    resolved->name));
                return res;
            }
        }
        for (const auto& e : to_orig->enums) {
            if (e.name == resolved->name) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.symbol_id_or_name",
                    "Destination module '" + to_orig->module_name + "' already defines enum '" +
                        resolved->name + "'",
                    "unique type name in destination module",
                    resolved->name));
                return res;
            }
        }
    } else {
        for (const auto& f : to_orig->functions) {
            if (f.id == resolved->id || f.name == resolved->name) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.symbol_id_or_name",
                    "Destination module '" + to_orig->module_name + "' already defines function '" +
                        f.id + "'",
                    "unique symbol id/name in destination module",
                    resolved->id));
                return res;
            }
        }
        for (const auto& g : to_orig->globals) {
            if (g.id == resolved->id || g.name == resolved->name) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.symbol_id_or_name",
                    "Destination module '" + to_orig->module_name + "' already defines global '" +
                        g.id + "'",
                    "unique symbol id/name in destination module",
                    resolved->id));
                return res;
            }
        }
        for (const auto& ext : to_orig->externs) {
            if (ext.id == resolved->id || ext.c_name == resolved->name) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.symbol_id_or_name",
                    "Destination module '" + to_orig->module_name + "' already defines extern '" +
                        ext.id + "'",
                    "unique symbol id/name in destination module",
                    resolved->id));
                return res;
            }
        }
    }

    // Clone all workspace modules for mutation
    std::vector<TelosModule> staged = mods;
    auto find_staged = [&](std::string_view mname) -> TelosModule& {
        for (auto& m : staged) {
            if (m.module_name == mname) return m;
        }
        return staged[0];
    };

    TelosModule& from_mod = find_staged(req.from_module);
    TelosModule& to_mod = find_staged(req.to_module);

    // 1. Collect dependencies of the moved declaration (before removing it from from_mod)
    DeclRefs moved_deps;
    if (resolved->kind == SymbolKindTag::Func) {
        collect_refs_in_func(from_orig->functions[resolved->index], *from_orig, moved_deps);
        moved_deps.local_funcs.erase(resolved->id);
    } else if (resolved->kind == SymbolKindTag::Global) {
        ShadowStack empty;
        collect_refs_in_type(from_orig->globals[resolved->index].type, *from_orig, moved_deps);
        collect_refs_in_expr(from_orig->globals[resolved->index].init, *from_orig, empty, moved_deps);
        moved_deps.local_globals.erase(resolved->id);
    } else if (resolved->kind == SymbolKindTag::Struct) {
        for (const auto& f : from_orig->structs[resolved->index].fields) {
            collect_refs_in_type(f.type, *from_orig, moved_deps);
        }
        moved_deps.local_structs.erase(resolved->name);
    } else if (resolved->kind == SymbolKindTag::Enum) {
        for (const auto& v : from_orig->enums[resolved->index].variants) {
            if (v.payload) collect_refs_in_type(*v.payload, *from_orig, moved_deps);
        }
        moved_deps.local_enums.erase(resolved->name);
    }

    // Collect dependencies of any referenced local externs too (so their signature/contract types
    // and upstream imports are promoted/rewritten when copied into to_mod!).
    std::vector<ExternFuncDecl> externs_to_copy;
    for (const auto& ext_id : moved_deps.local_externs) {
        const ExternFuncDecl* src_ext = nullptr;
        for (const auto& e : from_orig->externs) {
            if (e.id == ext_id) {
                src_ext = &e;
                break;
            }
        }
        if (src_ext == nullptr) continue;

        // Check collisions with existing functions/globals in to_mod!
        for (const auto& tf : to_mod.functions) {
            if (tf.id == src_ext->id || tf.name == src_ext->c_name) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.symbol_id_or_name",
                    "Moved symbol depends on extern '" + src_ext->id +
                        "' which collides with function '" + tf.id + "' in '" +
                        to_mod.module_name + "'",
                    "non-colliding extern declaration",
                    src_ext->id));
                return res;
            }
        }
        for (const auto& tg : to_mod.globals) {
            if (tg.id == src_ext->id || tg.name == src_ext->c_name) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.symbol_id_or_name",
                    "Moved symbol depends on extern '" + src_ext->id +
                        "' which collides with global '" + tg.id + "' in '" +
                        to_mod.module_name + "'",
                    "non-colliding extern declaration",
                    src_ext->id));
                return res;
            }
        }
        externs_to_copy.push_back(*src_ext);
    }
    for (const auto& src_ext : externs_to_copy) {
        collect_refs_in_extern(src_ext, *from_orig, moved_deps);
    }
    if (resolved->kind == SymbolKindTag::Func) moved_deps.local_funcs.erase(resolved->id);
    if (resolved->kind == SymbolKindTag::Global) moved_deps.local_globals.erase(resolved->id);
    if (resolved->kind == SymbolKindTag::Struct) moved_deps.local_structs.erase(resolved->name);
    if (resolved->kind == SymbolKindTag::Enum) moved_deps.local_enums.erase(resolved->name);

    // Build alias -> module_name map for from_orig
    std::unordered_map<std::string, std::string> from_alias_to_mod;
    for (const auto& imp : from_orig->imports) {
        from_alias_to_mod[std::string(imp.effective_alias())] = imp.module_name;
    }

    // Determine how each referenced upstream alias in moved declaration maps inside to_mod
    std::unordered_map<std::string, std::optional<std::string>> moved_alias_remap;
    // nullopt => unqualify (target is to_mod itself!)
    for (const auto& [old_alias, syms] : moved_deps.imported_by_alias) {
        auto it = from_alias_to_mod.find(old_alias);
        if (it == from_alias_to_mod.end()) continue;
        const std::string& upstream_mod = it->second;
        if (upstream_mod == to_mod.module_name) {
            moved_alias_remap[old_alias] = std::nullopt;
        } else {
            const TelosModule* up_ptr = find_module(mods, upstream_mod);
            std::vector<std::string> req_syms;
            for (const auto& raw_sym : syms) {
                // Canonicalize "global:<name_or_id>" to exact upstream g.id when available
                if (raw_sym.starts_with("global:") && up_ptr != nullptr) {
                    const std::string_view local = std::string_view(raw_sym).substr(7);
                    bool found_g = false;
                    for (const auto& ug : up_ptr->globals) {
                        if (ug.name == local || ug.id == local) {
                            req_syms.push_back(ug.id);
                            found_g = true;
                            break;
                        }
                    }
                    if (!found_g) req_syms.push_back(raw_sym);
                } else {
                    req_syms.push_back(raw_sym);
                }
            }
            const std::string new_alias =
                ensure_import_for_module(to_mod, upstream_mod, old_alias, req_syms);
            moved_alias_remap[old_alias] = new_alias;
        }
    }

    // Handle local dependencies in from_mod: promote them (plus public signature/contract closure!)
    // to Public and import from_mod in to_mod
    std::string from_alias_in_to;
    const bool has_local_deps = !moved_deps.local_funcs.empty() ||
                                !moved_deps.local_globals.empty() ||
                                !moved_deps.local_structs.empty() ||
                                !moved_deps.local_enums.empty();
    std::unordered_set<std::string> local_dep_global_names;
    if (has_local_deps) {
        std::vector<std::string> req_syms;
        std::string prom_err;
        for (const auto& fid : moved_deps.local_funcs) {
            req_syms.push_back(fid);
            if (!promote_public_closure(from_mod, SymbolKindTag::Func, fid, prom_err)) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DomainValidationFailed,
                    "RefactorPreconditionFailed",
                    "$.symbol_id_or_name",
                    prom_err,
                    "promotable local dependency",
                    fid));
                return res;
            }
        }
        for (const auto& gid : moved_deps.local_globals) {
            req_syms.push_back(gid);
            if (!promote_public_closure(from_mod, SymbolKindTag::Global, gid, prom_err)) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DomainValidationFailed,
                    "RefactorPreconditionFailed",
                    "$.symbol_id_or_name",
                    prom_err,
                    "promotable local dependency",
                    gid));
                return res;
            }
            for (const auto& g : from_mod.globals) {
                if (g.id == gid) {
                    local_dep_global_names.insert(g.name);
                    local_dep_global_names.insert(g.id);
                }
            }
        }
        for (const auto& sname : moved_deps.local_structs) {
            req_syms.push_back("struct:" + sname);
            if (!promote_public_closure(from_mod, SymbolKindTag::Struct, sname, prom_err)) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DomainValidationFailed,
                    "RefactorPreconditionFailed",
                    "$.symbol_id_or_name",
                    prom_err,
                    "promotable local dependency",
                    sname));
                return res;
            }
        }
        for (const auto& ename : moved_deps.local_enums) {
            req_syms.push_back("enum:" + ename);
            if (!promote_public_closure(from_mod, SymbolKindTag::Enum, ename, prom_err)) {
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DomainValidationFailed,
                    "RefactorPreconditionFailed",
                    "$.symbol_id_or_name",
                    prom_err,
                    "promotable local dependency",
                    ename));
                return res;
            }
        }
        from_alias_in_to =
            ensure_import_for_module(to_mod, from_mod.module_name, from_mod.module_name, req_syms);
    }

    // Build rewrite rules for the moved declaration (and any copied externs)
    AstRewriteRules moved_rules;
    moved_rules.rewrite_struct_type = [&](std::string_view n) -> std::optional<std::string> {
        if (const auto q = split_qualified_name(n); q.has_value()) {
            if (auto it = moved_alias_remap.find(std::string(q->alias));
                it != moved_alias_remap.end()) {
                if (!it->second.has_value()) return std::string(q->local);
                return *it->second + "::" + std::string(q->local);
            }
            return std::nullopt;
        }
        if (moved_deps.local_structs.contains(std::string(n))) {
            return from_alias_in_to + "::" + std::string(n);
        }
        return std::nullopt;
    };
    moved_rules.rewrite_enum_type = [&](std::string_view n) -> std::optional<std::string> {
        if (const auto q = split_qualified_name(n); q.has_value()) {
            if (auto it = moved_alias_remap.find(std::string(q->alias));
                it != moved_alias_remap.end()) {
                if (!it->second.has_value()) return std::string(q->local);
                return *it->second + "::" + std::string(q->local);
            }
            return std::nullopt;
        }
        if (moved_deps.local_enums.contains(std::string(n))) {
            return from_alias_in_to + "::" + std::string(n);
        }
        return std::nullopt;
    };
    moved_rules.rewrite_callee_id = [&](std::string_view cid) -> std::optional<std::string> {
        if (const auto q = split_qualified_name(cid); q.has_value()) {
            if (auto it = moved_alias_remap.find(std::string(q->alias));
                it != moved_alias_remap.end()) {
                if (!it->second.has_value()) {
                    for (const auto& tf : to_mod.functions) {
                        if (tf.id == q->local || tf.name == q->local) return tf.id;
                    }
                    return std::string(q->local);
                }
                return *it->second + "::" + std::string(q->local);
            }
            return std::nullopt;
        }
        if (moved_deps.local_funcs.contains(std::string(cid))) {
            return from_alias_in_to + "::" + std::string(cid);
        }
        return std::nullopt;
    };
    moved_rules.rewrite_var_name = [&](std::string_view v) -> std::optional<std::string> {
        if (const auto q = split_qualified_name(v); q.has_value()) {
            if (auto it = moved_alias_remap.find(std::string(q->alias));
                it != moved_alias_remap.end()) {
                if (!it->second.has_value()) {
                    // Resolve against to_mod.globals so `alias::g:foo` unqualifies to `g.name`!
                    for (const auto& tg : to_mod.globals) {
                        if (tg.name == q->local || tg.id == q->local) return tg.name;
                    }
                    return std::string(q->local);
                }
                return *it->second + "::" + std::string(q->local);
            }
            return std::nullopt;
        }
        if (local_dep_global_names.contains(std::string(v))) {
            return from_alias_in_to + "::" + std::string(v);
        }
        return std::nullopt;
    };

    // Rewrite and insert copied externs into to_mod (verifying compatibility against existing externs!)
    for (auto ext_copy : externs_to_copy) {
        // Check capture when unqualifying globals in extern contracts
        for (const auto& [old_alias, remapped] : moved_alias_remap) {
            if (remapped.has_value()) continue;
            for (const auto& tg : to_mod.globals) {
                if (would_var_be_captured_in_extern(ext_copy, old_alias + "::" + tg.name, tg.name) ||
                    (tg.id != tg.name &&
                     would_var_be_captured_in_extern(ext_copy, old_alias + "::" + tg.id, tg.name))) {
                    res.diagnostics.push_back(make_diag(
                        dendron::ErrorCode::DuplicateDefinition,
                        "SymbolCollision",
                        "$.symbol_id_or_name",
                        "Unqualifying global '" + tg.name + "' in copied extern '" + ext_copy.id +
                            "' would be captured by parameter '" + tg.name + "'",
                        "non-shadowed global name",
                        tg.name));
                    return res;
                }
            }
        }
        rewrite_extern_decl(ext_copy, moved_rules);
        bool exists = false;
        for (const auto& te : to_mod.externs) {
            if (te.id == ext_copy.id || te.c_name == ext_copy.c_name) {
                if (te == ext_copy) {
                    exists = true;
                    break;
                }
                res.diagnostics.push_back(make_diag(
                    dendron::ErrorCode::DuplicateDefinition,
                    "SymbolCollision",
                    "$.symbol_id_or_name",
                    "Moved symbol depends on extern '" + ext_copy.id +
                        "' which conflicts with an incompatible extern in '" +
                        to_mod.module_name + "'",
                    "compatible extern declaration",
                    ext_copy.id));
                return res;
            }
        }
        if (!exists) {
            to_mod.externs.push_back(std::move(ext_copy));
        }
    }

    // 2. Extract declaration from from_mod, guard against global capture on unqualification,
    //    rewrite it, and insert into to_mod
    bool moved_needs_public = false;
    switch (resolved->kind) {
        case SymbolKindTag::Func: {
            FuncDecl moved = from_mod.functions[resolved->index];
            for (const auto& [old_alias, remapped] : moved_alias_remap) {
                if (remapped.has_value()) continue;
                for (const auto& tg : to_mod.globals) {
                    if (would_var_be_captured_in_func(moved, old_alias + "::" + tg.name, tg.name) ||
                        (tg.id != tg.name &&
                         would_var_be_captured_in_func(moved, old_alias + "::" + tg.id, tg.name))) {
                        res.diagnostics.push_back(make_diag(
                            dendron::ErrorCode::DuplicateDefinition,
                            "SymbolCollision",
                            "$.symbol_id_or_name",
                            "Moving '" + moved.id + "' into '" + to_mod.module_name +
                                "' would unqualify global '" + tg.name +
                                "' into a scope shadowed by local variable '" + tg.name + "'",
                            "non-shadowed global name",
                            tg.name));
                        return res;
                    }
                }
            }
            from_mod.functions.erase(from_mod.functions.begin() +
                                     static_cast<std::ptrdiff_t>(resolved->index));
            rewrite_func_decl(moved, moved_rules);
            to_mod.functions.push_back(std::move(moved));
            break;
        }
        case SymbolKindTag::Global: {
            GlobalDecl moved = from_mod.globals[resolved->index];
            from_mod.globals.erase(from_mod.globals.begin() +
                                   static_cast<std::ptrdiff_t>(resolved->index));
            rewrite_global_decl(moved, moved_rules);
            to_mod.globals.push_back(std::move(moved));
            break;
        }
        case SymbolKindTag::Struct: {
            StructDecl moved = from_mod.structs[resolved->index];
            from_mod.structs.erase(from_mod.structs.begin() +
                                   static_cast<std::ptrdiff_t>(resolved->index));
            rewrite_struct_decl(moved, moved_rules);
            to_mod.structs.push_back(std::move(moved));
            break;
        }
        case SymbolKindTag::Enum: {
            EnumDecl moved = from_mod.enums[resolved->index];
            from_mod.enums.erase(from_mod.enums.begin() +
                                 static_cast<std::ptrdiff_t>(resolved->index));
            rewrite_enum_decl(moved, moved_rules);
            to_mod.enums.push_back(std::move(moved));
            break;
        }
    }

    // 3. Rewrite existing references to the moved symbol in to_mod itself (unqualify if to_mod imported from_mod)
    {
        std::unordered_set<std::string> from_aliases_in_to;
        for (const auto& imp : to_mod.imports) {
            if (imp.module_name == from_mod.module_name) {
                from_aliases_in_to.emplace(imp.effective_alias());
            }
        }
        if (!from_aliases_in_to.empty()) {
            if (resolved->kind == SymbolKindTag::Global) {
                for (const auto& fa : from_aliases_in_to) {
                    if (would_global_rename_be_captured(to_mod, fa + "::" + resolved->name,
                                                        resolved->name) ||
                        (resolved->id != resolved->name &&
                         would_global_rename_be_captured(to_mod, fa + "::" + resolved->id,
                                                         resolved->name))) {
                        res.diagnostics.push_back(make_diag(
                            dendron::ErrorCode::DuplicateDefinition,
                            "SymbolCollision",
                            "$.symbol_id_or_name",
                            "Moving global '" + resolved->id + "' into '" + to_mod.module_name +
                                "' would unqualify '" + fa + "::" + resolved->name +
                                "' into a scope shadowed by local variable '" + resolved->name + "'",
                            "non-shadowed global name in destination module",
                            resolved->name));
                        return res;
                    }
                }
            }
            AstRewriteRules unqual_rules;
            switch (resolved->kind) {
                case SymbolKindTag::Func:
                    unqual_rules.rewrite_callee_id = [&](std::string_view qid) -> std::optional<std::string> {
                        const auto q = split_qualified_name(qid);
                        if (q.has_value() && from_aliases_in_to.contains(std::string(q->alias)) &&
                            (q->local == resolved->id || q->local == resolved->name)) {
                            return resolved->id;
                        }
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Global:
                    unqual_rules.rewrite_var_name = [&](std::string_view qv) -> std::optional<std::string> {
                        const auto q = split_qualified_name(qv);
                        if (q.has_value() && from_aliases_in_to.contains(std::string(q->alias)) &&
                            (q->local == resolved->name || q->local == resolved->id)) {
                            return resolved->name;
                        }
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Struct:
                    unqual_rules.rewrite_struct_type = [&](std::string_view qn) -> std::optional<std::string> {
                        const auto q = split_qualified_name(qn);
                        if (q.has_value() && from_aliases_in_to.contains(std::string(q->alias)) &&
                            q->local == resolved->name) {
                            return resolved->name;
                        }
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Enum:
                    unqual_rules.rewrite_enum_type = [&](std::string_view qn) -> std::optional<std::string> {
                        const auto q = split_qualified_name(qn);
                        if (q.has_value() && from_aliases_in_to.contains(std::string(q->alias)) &&
                            q->local == resolved->name) {
                            return resolved->name;
                        }
                        return std::nullopt;
                    };
                    break;
            }
            for (auto& s : to_mod.structs) rewrite_struct_decl(s, unqual_rules);
            for (auto& e : to_mod.enums) rewrite_enum_decl(e, unqual_rules);
            for (auto& g : to_mod.globals) rewrite_global_decl(g, unqual_rules);
            for (auto& ext : to_mod.externs) rewrite_extern_decl(ext, unqual_rules);
            for (auto& fn : to_mod.functions) rewrite_func_decl(fn, unqual_rules);
            for (auto& t : to_mod.tests) rewrite_test_decl(t, unqual_rules);

            // Prune moved symbol from to_mod's selective import of from_mod (and drop dead import)
            DeclRefs to_remaining_refs;
            collect_refs_in_module(to_mod, to_remaining_refs);
            for (auto it = to_mod.imports.begin(); it != to_mod.imports.end();) {
                if (it->module_name == from_mod.module_name) {
                    const std::string eff(it->effective_alias());
                    if (!it->symbols.empty()) {
                        it->symbols.erase(
                            std::remove_if(it->symbols.begin(), it->symbols.end(),
                                           [&](const std::string& sym) {
                                               return import_symbol_matches(sym, resolved->kind,
                                                                            resolved->id,
                                                                            resolved->name);
                                           }),
                            it->symbols.end());
                        if (it->symbols.empty()) {
                            it = to_mod.imports.erase(it);
                            continue;
                        }
                    } else if (!to_remaining_refs.imported_by_alias.contains(eff)) {
                        it = to_mod.imports.erase(it);
                        continue;
                    }
                }
                ++it;
            }
        }
    }

    // 4. Check if remaining code in from_mod references the moved symbol
    {
        bool from_uses_moved = false;
        AstRewriteRules probe;
        switch (resolved->kind) {
            case SymbolKindTag::Func:
                probe.rewrite_callee_id = [&](std::string_view cid) -> std::optional<std::string> {
                    if (cid == resolved->id) from_uses_moved = true;
                    return std::nullopt;
                };
                break;
            case SymbolKindTag::Global:
                probe.rewrite_var_name = [&](std::string_view v) -> std::optional<std::string> {
                    if (v == resolved->name || v == resolved->id) from_uses_moved = true;
                    return std::nullopt;
                };
                break;
            case SymbolKindTag::Struct:
                probe.rewrite_struct_type = [&](std::string_view n) -> std::optional<std::string> {
                    if (n == resolved->name) from_uses_moved = true;
                    return std::nullopt;
                };
                break;
            case SymbolKindTag::Enum:
                probe.rewrite_enum_type = [&](std::string_view n) -> std::optional<std::string> {
                    if (n == resolved->name) from_uses_moved = true;
                    return std::nullopt;
                };
                break;
        }
        TelosModule probe_copy = from_mod;
        for (auto& s : probe_copy.structs) rewrite_struct_decl(s, probe);
        for (auto& e : probe_copy.enums) rewrite_enum_decl(e, probe);
        for (auto& g : probe_copy.globals) rewrite_global_decl(g, probe);
        for (auto& ext : probe_copy.externs) rewrite_extern_decl(ext, probe);
        for (auto& fn : probe_copy.functions) rewrite_func_decl(fn, probe);
        for (auto& t : probe_copy.tests) rewrite_test_decl(t, probe);

        if (from_uses_moved) {
            moved_needs_public = true;
            const std::string sym_entry =
                canonical_import_symbol_entry(resolved->kind, resolved->id, resolved->name);
            const std::string to_alias =
                ensure_import_for_module(from_mod, to_mod.module_name, to_mod.module_name, {sym_entry});

            AstRewriteRules qual_rules;
            switch (resolved->kind) {
                case SymbolKindTag::Func:
                    qual_rules.rewrite_callee_id = [&](std::string_view cid) -> std::optional<std::string> {
                        if (cid == resolved->id) return to_alias + "::" + resolved->id;
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Global:
                    qual_rules.rewrite_var_name = [&](std::string_view v) -> std::optional<std::string> {
                        if (v == resolved->name) return to_alias + "::" + resolved->name;
                        if (v == resolved->id) return to_alias + "::" + resolved->id;
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Struct:
                    qual_rules.rewrite_struct_type = [&](std::string_view n) -> std::optional<std::string> {
                        if (n == resolved->name) return to_alias + "::" + resolved->name;
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Enum:
                    qual_rules.rewrite_enum_type = [&](std::string_view n) -> std::optional<std::string> {
                        if (n == resolved->name) return to_alias + "::" + resolved->name;
                        return std::nullopt;
                    };
                    break;
            }
            for (auto& s : from_mod.structs) rewrite_struct_decl(s, qual_rules);
            for (auto& e : from_mod.enums) rewrite_enum_decl(e, qual_rules);
            for (auto& g : from_mod.globals) rewrite_global_decl(g, qual_rules);
            for (auto& ext : from_mod.externs) rewrite_extern_decl(ext, qual_rules);
            for (auto& fn : from_mod.functions) rewrite_func_decl(fn, qual_rules);
            for (auto& t : from_mod.tests) rewrite_test_decl(t, qual_rules);
        }
    }

    // 5. Rewrite third-party modules importing from_mod and referencing the moved symbol
    for (auto& other : staged) {
        if (other.module_name == from_mod.module_name || other.module_name == to_mod.module_name) {
            continue;
        }
        std::unordered_set<std::string> from_aliases;
        bool selectively_imported = false;
        for (const auto& imp : other.imports) {
            if (imp.module_name == from_mod.module_name) {
                from_aliases.emplace(imp.effective_alias());
                for (const auto& sym : imp.symbols) {
                    if (import_symbol_matches(sym, resolved->kind, resolved->id, resolved->name)) {
                        selectively_imported = true;
                    }
                }
            }
        }
        if (from_aliases.empty()) continue;

        bool uses_moved = false;
        AstRewriteRules probe;
        switch (resolved->kind) {
            case SymbolKindTag::Func:
                probe.rewrite_callee_id = [&](std::string_view qid) -> std::optional<std::string> {
                    const auto q = split_qualified_name(qid);
                    if (q.has_value() && from_aliases.contains(std::string(q->alias)) &&
                        (q->local == resolved->id || q->local == resolved->name)) {
                        uses_moved = true;
                    }
                    return std::nullopt;
                };
                break;
            case SymbolKindTag::Global:
                probe.rewrite_var_name = [&](std::string_view qv) -> std::optional<std::string> {
                    const auto q = split_qualified_name(qv);
                    if (q.has_value() && from_aliases.contains(std::string(q->alias)) &&
                        (q->local == resolved->name || q->local == resolved->id)) {
                        uses_moved = true;
                    }
                    return std::nullopt;
                };
                break;
            case SymbolKindTag::Struct:
                probe.rewrite_struct_type = [&](std::string_view qn) -> std::optional<std::string> {
                    const auto q = split_qualified_name(qn);
                    if (q.has_value() && from_aliases.contains(std::string(q->alias)) &&
                        q->local == resolved->name) {
                        uses_moved = true;
                    }
                    return std::nullopt;
                };
                break;
            case SymbolKindTag::Enum:
                probe.rewrite_enum_type = [&](std::string_view qn) -> std::optional<std::string> {
                    const auto q = split_qualified_name(qn);
                    if (q.has_value() && from_aliases.contains(std::string(q->alias)) &&
                        q->local == resolved->name) {
                        uses_moved = true;
                    }
                    return std::nullopt;
                };
                break;
        }
        TelosModule probe_copy = other;
        for (auto& s : probe_copy.structs) rewrite_struct_decl(s, probe);
        for (auto& e : probe_copy.enums) rewrite_enum_decl(e, probe);
        for (auto& g : probe_copy.globals) rewrite_global_decl(g, probe);
        for (auto& ext : probe_copy.externs) rewrite_extern_decl(ext, probe);
        for (auto& fn : probe_copy.functions) rewrite_func_decl(fn, probe);
        for (auto& t : probe_copy.tests) rewrite_test_decl(t, probe);

        if (!uses_moved && !selectively_imported) {
            continue;
        }

        if (uses_moved) {
            moved_needs_public = true;
            const std::string sym_entry =
                canonical_import_symbol_entry(resolved->kind, resolved->id, resolved->name);
            const std::string to_alias =
                ensure_import_for_module(other, to_mod.module_name, to_mod.module_name, {sym_entry});

            AstRewriteRules remap;
            switch (resolved->kind) {
                case SymbolKindTag::Func:
                    remap.rewrite_callee_id = [&](std::string_view qid) -> std::optional<std::string> {
                        const auto q = split_qualified_name(qid);
                        if (q.has_value() && from_aliases.contains(std::string(q->alias))) {
                            if (q->local == resolved->id) return to_alias + "::" + resolved->id;
                            if (q->local == resolved->name) return to_alias + "::" + resolved->name;
                        }
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Global:
                    remap.rewrite_var_name = [&](std::string_view qv) -> std::optional<std::string> {
                        const auto q = split_qualified_name(qv);
                        if (q.has_value() && from_aliases.contains(std::string(q->alias))) {
                            if (q->local == resolved->name) return to_alias + "::" + resolved->name;
                            if (q->local == resolved->id) return to_alias + "::" + resolved->id;
                        }
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Struct:
                    remap.rewrite_struct_type = [&](std::string_view qn) -> std::optional<std::string> {
                        const auto q = split_qualified_name(qn);
                        if (q.has_value() && from_aliases.contains(std::string(q->alias)) &&
                            q->local == resolved->name) {
                            return to_alias + "::" + resolved->name;
                        }
                        return std::nullopt;
                    };
                    break;
                case SymbolKindTag::Enum:
                    remap.rewrite_enum_type = [&](std::string_view qn) -> std::optional<std::string> {
                        const auto q = split_qualified_name(qn);
                        if (q.has_value() && from_aliases.contains(std::string(q->alias)) &&
                            q->local == resolved->name) {
                            return to_alias + "::" + resolved->name;
                        }
                        return std::nullopt;
                    };
                    break;
            }
            for (auto& s : other.structs) rewrite_struct_decl(s, remap);
            for (auto& e : other.enums) rewrite_enum_decl(e, remap);
            for (auto& g : other.globals) rewrite_global_decl(g, remap);
            for (auto& ext : other.externs) rewrite_extern_decl(ext, remap);
            for (auto& fn : other.functions) rewrite_func_decl(fn, remap);
            for (auto& t : other.tests) rewrite_test_decl(t, remap);
        }

        // Clean up moved symbol from other's import of from_mod
        DeclRefs other_remaining;
        collect_refs_in_module(other, other_remaining);
        for (auto it = other.imports.begin(); it != other.imports.end();) {
            if (it->module_name == from_mod.module_name) {
                const std::string eff(it->effective_alias());
                if (!it->symbols.empty()) {
                    it->symbols.erase(
                        std::remove_if(it->symbols.begin(), it->symbols.end(),
                                       [&](const std::string& sym) {
                                           return import_symbol_matches(sym, resolved->kind,
                                                                        resolved->id,
                                                                        resolved->name);
                                       }),
                        it->symbols.end());
                    if (it->symbols.empty()) {
                        it = other.imports.erase(it);
                        continue;
                    }
                } else if (!other_remaining.imported_by_alias.contains(eff)) {
                    it = other.imports.erase(it);
                    continue;
                }
            }
            ++it;
        }
    }

    // 6. Promote moved symbol (plus its signature/contract closure) in to_mod to Public if referenced externally
    if (moved_needs_public) {
        std::string prom_err;
        const std::string root_key =
            (resolved->kind == SymbolKindTag::Struct || resolved->kind == SymbolKindTag::Enum)
                ? resolved->name
                : resolved->id;
        if (!promote_public_closure(to_mod, resolved->kind, root_key, prom_err)) {
            res.diagnostics.push_back(make_diag(
                dendron::ErrorCode::DomainValidationFailed,
                "RefactorPreconditionFailed",
                "$.symbol_id_or_name",
                prom_err,
                "promotable public symbol",
                root_key));
            return res;
        }
    }

    // 7. Fail-closed topological acyclicity check (rejects CircularModuleImport!)
    const TopoSortResult topo = resolve_topological_order(staged);
    if (!topo.ok) {
        res.ok = false;
        res.diagnostics = topo.diagnostics;
        return res;
    }

    // 8. Emit minimal WorkspacePatch diffs
    for (size_t i = 0; i < mods.size(); ++i) {
        if (auto p = diff_module_to_patch(mods[i], staged[i]); p.has_value()) {
            res.patch.module_patches.emplace(mods[i].module_name, std::move(*p));
        }
    }

    res.ok = true;
    res.summary.push_back("Moved '" + resolved->id + "' from '" + req.from_module + "' to '" +
                          req.to_module + "' (updated " +
                          std::to_string(res.patch.module_patches.size()) + " module(s))");
    return res;
}

}  // namespace telos
