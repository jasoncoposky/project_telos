#include "refactor_internal.hpp"

#include "insight/analysis/modref_cluster.hpp"

#include <algorithm>
#include <queue>
#include <set>
#include <string>
#include <tuple>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace telos {

namespace {

using namespace refactor_detail;

enum class DceKind : uint8_t {
    Func,
    Extern,
    Global,
    Struct,
    Enum,
};

struct DceNode {
    std::string mod;
    DceKind kind = DceKind::Func;
    std::string key;  // id for Func/Extern/Global; name for Struct/Enum

    bool operator==(const DceNode&) const = default;
};

struct DceNodeHash {
    size_t operator()(const DceNode& n) const noexcept {
        const size_t h1 = std::hash<std::string>{}(n.mod);
        const size_t h2 = std::hash<uint8_t>{}(static_cast<uint8_t>(n.kind));
        const size_t h3 = std::hash<std::string>{}(n.key);
        return h1 ^ (h2 * 0x9e3779b97f4a7c15ULL) ^ (h3 + 0x9e3779b9 + (h1 << 6) + (h1 >> 2));
    }
};

struct UsedImportRef {
    SymbolKindTag kind = SymbolKindTag::Func;
    std::string local_id_or_name;
};

struct WorkspaceDceContext {
    std::unordered_map<std::string, const TelosModule*> mod_by_name;
    // mod_name -> (alias -> target_mod_name)
    std::unordered_map<std::string, std::unordered_map<std::string, std::string>> alias_map;

    std::unordered_set<DceNode, DceNodeHash> live;
    std::queue<DceNode> worklist;

    void mark_live(const std::string& mod, DceKind kind, const std::string& key) {
        DceNode n{mod, kind, key};
        if (live.insert(n).second) {
            worklist.push(std::move(n));
        }
    }

    const TelosModule* resolve_alias(const std::string& cur_mod, std::string_view alias) const {
        auto mit = alias_map.find(cur_mod);
        if (mit == alias_map.end()) return nullptr;
        auto ait = mit->second.find(std::string(alias));
        if (ait == mit->second.end()) return nullptr;
        auto tit = mod_by_name.find(ait->second);
        return tit != mod_by_name.end() ? tit->second : nullptr;
    }

    void mark_callee_ref(const std::string& cur_mod, std::string_view callee_id) {
        if (const auto q = split_qualified_name(callee_id); q.has_value()) {
            const TelosModule* tgt = resolve_alias(cur_mod, q->alias);
            if (!tgt) return;
            for (const auto& f : tgt->functions) {
                if (f.id == q->local || f.name == q->local) {
                    mark_live(tgt->module_name, DceKind::Func, f.id);
                    return;
                }
            }
            return;
        }
        auto it = mod_by_name.find(cur_mod);
        if (it == mod_by_name.end()) return;
        const TelosModule* m = it->second;
        for (const auto& f : m->functions) {
            if (f.id == callee_id) {
                mark_live(cur_mod, DceKind::Func, f.id);
                return;
            }
        }
        for (const auto& e : m->externs) {
            if (e.id == callee_id) {
                mark_live(cur_mod, DceKind::Extern, e.id);
                return;
            }
        }
    }

    void mark_global_ref(const std::string& cur_mod, std::string_view var_name) {
        if (const auto q = split_qualified_name(var_name); q.has_value()) {
            const TelosModule* tgt = resolve_alias(cur_mod, q->alias);
            if (!tgt) return;
            for (const auto& g : tgt->globals) {
                if (g.name == q->local || g.id == q->local) {
                    mark_live(tgt->module_name, DceKind::Global, g.id);
                    return;
                }
            }
            return;
        }
        auto it = mod_by_name.find(cur_mod);
        if (it == mod_by_name.end()) return;
        for (const auto& g : it->second->globals) {
            if (g.name == var_name || g.id == var_name) {
                mark_live(cur_mod, DceKind::Global, g.id);
                return;
            }
        }
    }

    void mark_type_ref(const std::string& cur_mod, const TelosType& t, uint32_t depth = 0) {
        if (depth > kMaxTypeDepth) return;
        if (t.kind == TypeKind::Struct) {
            if (const auto q = split_qualified_name(t.name); q.has_value()) {
                if (const TelosModule* tgt = resolve_alias(cur_mod, q->alias)) {
                    mark_live(tgt->module_name, DceKind::Struct, std::string(q->local));
                }
            } else {
                mark_live(cur_mod, DceKind::Struct, t.name);
            }
        } else if (t.kind == TypeKind::Enum) {
            if (const auto q = split_qualified_name(t.name); q.has_value()) {
                if (const TelosModule* tgt = resolve_alias(cur_mod, q->alias)) {
                    mark_live(tgt->module_name, DceKind::Enum, std::string(q->local));
                }
            } else {
                mark_live(cur_mod, DceKind::Enum, t.name);
            }
        }
        if (t.elem) mark_type_ref(cur_mod, *t.elem, depth + 1);
        if (t.err_type) mark_type_ref(cur_mod, *t.err_type, depth + 1);
    }

    void visit_expr(const std::string& cur_mod,
                    const Expr& expr,
                    const ShadowStack& shadows,
                    uint32_t depth = 0) {
        if (depth > kMaxIrDepth) return;
        auto check_var = [&](std::string_view v) {
            if (!is_shadowed(shadows, v)) {
                mark_global_ref(cur_mod, v);
            }
        };
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::Var>) {
                    check_var(node.name);
                } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                     std::is_same_v<T, Expr::BorrowMut> ||
                                     std::is_same_v<T, Expr::BufAsSlice> ||
                                     std::is_same_v<T, Expr::BufAsMutSlice>) {
                    check_var(node.var_name);
                } else if constexpr (std::is_same_v<T, Expr::Join>) {
                    check_var(node.handle_var);
                } else if constexpr (std::is_same_v<T, Expr::Unary> ||
                                     std::is_same_v<T, Expr::Deref>) {
                    if (node.operand) visit_expr(cur_mod, *node.operand, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                     std::is_same_v<T, Expr::BitCast>) {
                    mark_type_ref(cur_mod, node.target_type);
                    if (node.operand) visit_expr(cur_mod, *node.operand, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (node.lhs) visit_expr(cur_mod, *node.lhs, shadows, depth + 1);
                    if (node.rhs) visit_expr(cur_mod, *node.rhs, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::Call> ||
                                     std::is_same_v<T, Expr::Spawn>) {
                    mark_callee_ref(cur_mod, node.callee_id);
                    for (const auto& a : node.args) visit_expr(cur_mod, a, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    mark_type_ref(cur_mod, TelosType::make_struct(node.type_name));
                    for (const auto& fv : node.field_values) {
                        visit_expr(cur_mod, fv, shadows, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (node.base) visit_expr(cur_mod, *node.base, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    mark_type_ref(cur_mod, TelosType::make_enum(node.enum_name));
                    if (node.payload) visit_expr(cur_mod, *node.payload, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr>) {
                    mark_type_ref(cur_mod, node.ok_type);
                    mark_type_ref(cur_mod, node.err_type);
                    if (node.value) visit_expr(cur_mod, *node.value, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                    mark_type_ref(cur_mod, node.elem_type);
                    if (node.value) visit_expr(cur_mod, *node.value, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    mark_type_ref(cur_mod, node.elem_type);
                    if (node.len) visit_expr(cur_mod, *node.len, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                    mark_type_ref(cur_mod, node.elem_type);
                } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                    if (node.cap) visit_expr(cur_mod, *node.cap, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                    mark_type_ref(cur_mod, node.elem_type);
                    if (node.len) visit_expr(cur_mod, *node.len, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                     std::is_same_v<T, Expr::ArenaCap>) {
                    if (node.arena) visit_expr(cur_mod, *node.arena, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (node.slice) visit_expr(cur_mod, *node.slice, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    if (node.slice) visit_expr(cur_mod, *node.slice, shadows, depth + 1);
                    if (node.index) visit_expr(cur_mod, *node.index, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                    if (node.slice) visit_expr(cur_mod, *node.slice, shadows, depth + 1);
                    if (node.offset) visit_expr(cur_mod, *node.offset, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    if (node.slice) visit_expr(cur_mod, *node.slice, shadows, depth + 1);
                    if (node.start) visit_expr(cur_mod, *node.start, shadows, depth + 1);
                    if (node.len) visit_expr(cur_mod, *node.len, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (node.buf) visit_expr(cur_mod, *node.buf, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                     std::is_same_v<T, Expr::AtomicNew>) {
                    mark_type_ref(cur_mod, node.elem_type);
                    if (node.init) visit_expr(cur_mod, *node.init, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    if (node.target) visit_expr(cur_mod, *node.target, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    if (node.target) visit_expr(cur_mod, *node.target, shadows, depth + 1);
                    if (node.delta) visit_expr(cur_mod, *node.delta, shadows, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    if (node.target) visit_expr(cur_mod, *node.target, shadows, depth + 1);
                    if (node.expected) visit_expr(cur_mod, *node.expected, shadows, depth + 1);
                    if (node.desired) visit_expr(cur_mod, *node.desired, shadows, depth + 1);
                }
            },
            expr.node);
    }

    void visit_stmts(const std::string& cur_mod,
                     const std::vector<Stmt>& stmts,
                     ShadowStack& shadows,
                     uint32_t depth = 0) {
        if (depth > kMaxIrDepth) return;
        shadows.emplace_back();
        auto check_var = [&](std::string_view v) {
            if (!is_shadowed(shadows, v)) {
                mark_global_ref(cur_mod, v);
            }
        };
        for (const auto& s : stmts) {
            std::visit(
                [&](const auto& node) {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Stmt::Let>) {
                        mark_type_ref(cur_mod, node.type);
                        if (node.init) visit_expr(cur_mod, *node.init, shadows, depth + 1);
                        shadows.back().insert(node.name);
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        visit_expr(cur_mod, node.value, shadows, depth + 1);
                        check_var(node.name);
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        visit_expr(cur_mod, node.cond, shadows, depth + 1);
                        visit_stmts(cur_mod, node.then_body, shadows, depth + 1);
                        visit_stmts(cur_mod, node.else_body, shadows, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::While>) {
                        visit_expr(cur_mod, node.cond, shadows, depth + 1);
                        for (const auto& inv : node.invariants) {
                            visit_expr(cur_mod, inv, shadows, depth + 1);
                        }
                        if (node.decreases) {
                            visit_expr(cur_mod, *node.decreases, shadows, depth + 1);
                        }
                        visit_stmts(cur_mod, node.body, shadows, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                        if (node.value) visit_expr(cur_mod, *node.value, shadows, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                        visit_expr(cur_mod, node.expr, shadows, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                         std::is_same_v<T, Stmt::DerefAssign>) {
                        visit_expr(cur_mod, node.value, shadows, depth + 1);
                        check_var(node.var_name);
                    } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                        visit_expr(cur_mod, node.scrutinee, shadows, depth + 1);
                        for (const auto& arm : node.arms) {
                            shadows.emplace_back();
                            if (arm.bind_name) shadows.back().insert(*arm.bind_name);
                            visit_stmts(cur_mod, arm.body, shadows, depth + 1);
                            shadows.pop_back();
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                        visit_expr(cur_mod, node.index, shadows, depth + 1);
                        visit_expr(cur_mod, node.value, shadows, depth + 1);
                        check_var(node.var_name);
                    } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                        visit_expr(cur_mod, node.offset, shadows, depth + 1);
                        visit_expr(cur_mod, node.value, shadows, depth + 1);
                        check_var(node.var_name);
                    } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                        visit_expr(cur_mod, node.dst, shadows, depth + 1);
                        visit_expr(cur_mod, node.dst_ofs, shadows, depth + 1);
                        visit_expr(cur_mod, node.src, shadows, depth + 1);
                        visit_expr(cur_mod, node.src_ofs, shadows, depth + 1);
                        visit_expr(cur_mod, node.len, shadows, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                        visit_expr(cur_mod, node.target, shadows, depth + 1);
                        visit_expr(cur_mod, node.value, shadows, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                        visit_expr(cur_mod, node.mutex_expr, shadows, depth + 1);
                        shadows.emplace_back();
                        shadows.back().insert(node.guard_name);
                        visit_stmts(cur_mod, node.body, shadows, depth + 1);
                        shadows.pop_back();
                    }
                },
                s.node);
        }
        shadows.pop_back();
    }

    void run_worklist() {
        while (!worklist.empty()) {
            const DceNode cur = worklist.front();
            worklist.pop();
            auto mit = mod_by_name.find(cur.mod);
            if (mit == mod_by_name.end()) continue;
            const TelosModule& m = *mit->second;

            switch (cur.kind) {
                case DceKind::Func: {
                    for (const auto& fn : m.functions) {
                        if (fn.id != cur.key) continue;
                        ShadowStack shadows(1);
                        for (const auto& p : fn.params) {
                            mark_type_ref(cur.mod, p.type);
                            shadows[0].insert(p.name);
                        }
                        mark_type_ref(cur.mod, fn.ret_type);
                        for (const auto& r : fn.requires_exprs) visit_expr(cur.mod, r, shadows);
                        ShadowStack es = shadows;
                        es[0].insert("result");
                        for (const auto& e : fn.ensures_exprs) visit_expr(cur.mod, e, es);
                        visit_stmts(cur.mod, fn.body, shadows);
                        break;
                    }
                    break;
                }
                case DceKind::Extern: {
                    for (const auto& ext : m.externs) {
                        if (ext.id != cur.key) continue;
                        ShadowStack shadows(1);
                        for (const auto& p : ext.params) {
                            mark_type_ref(cur.mod, p.type);
                            shadows[0].insert(p.name);
                        }
                        mark_type_ref(cur.mod, ext.ret_type);
                        for (const auto& r : ext.requires_exprs) visit_expr(cur.mod, r, shadows);
                        ShadowStack es = shadows;
                        es[0].insert("result");
                        for (const auto& e : ext.ensures_exprs) visit_expr(cur.mod, e, es);
                        break;
                    }
                    break;
                }
                case DceKind::Global: {
                    ShadowStack empty;
                    for (const auto& g : m.globals) {
                        if (g.id != cur.key) continue;
                        mark_type_ref(cur.mod, g.type);
                        visit_expr(cur.mod, g.init, empty);
                        break;
                    }
                    break;
                }
                case DceKind::Struct: {
                    for (const auto& s : m.structs) {
                        if (s.name != cur.key) continue;
                        for (const auto& f : s.fields) mark_type_ref(cur.mod, f.type);
                        break;
                    }
                    break;
                }
                case DceKind::Enum: {
                    for (const auto& e : m.enums) {
                        if (e.name != cur.key) continue;
                        for (const auto& v : e.variants) {
                            if (v.payload) mark_type_ref(cur.mod, *v.payload);
                        }
                        break;
                    }
                    break;
                }
            }
        }
    }
};

// Collect qualified alias references in a module after pruning dead declarations.
void collect_alias_refs_in_module(
    const TelosModule& mod,
    std::unordered_map<std::string, std::vector<UsedImportRef>>& out_refs) {
    AstRewriteRules probe;
    probe.rewrite_struct_type = [&](std::string_view n) -> std::optional<std::string> {
        if (const auto q = split_qualified_name(n); q.has_value()) {
            out_refs[std::string(q->alias)].push_back(
                UsedImportRef{SymbolKindTag::Struct, std::string(q->local)});
        }
        return std::nullopt;
    };
    probe.rewrite_enum_type = [&](std::string_view n) -> std::optional<std::string> {
        if (const auto q = split_qualified_name(n); q.has_value()) {
            out_refs[std::string(q->alias)].push_back(
                UsedImportRef{SymbolKindTag::Enum, std::string(q->local)});
        }
        return std::nullopt;
    };
    probe.rewrite_callee_id = [&](std::string_view cid) -> std::optional<std::string> {
        if (const auto q = split_qualified_name(cid); q.has_value()) {
            out_refs[std::string(q->alias)].push_back(
                UsedImportRef{SymbolKindTag::Func, std::string(q->local)});
        }
        return std::nullopt;
    };
    probe.rewrite_var_name = [&](std::string_view v) -> std::optional<std::string> {
        if (const auto q = split_qualified_name(v); q.has_value()) {
            out_refs[std::string(q->alias)].push_back(
                UsedImportRef{SymbolKindTag::Global, std::string(q->local)});
        }
        return std::nullopt;
    };

    TelosModule copy = mod;
    for (auto& s : copy.structs) rewrite_struct_decl(s, probe);
    for (auto& e : copy.enums) rewrite_enum_decl(e, probe);
    for (auto& g : copy.globals) rewrite_global_decl(g, probe);
    for (auto& ext : copy.externs) rewrite_extern_decl(ext, probe);
    for (auto& fn : copy.functions) rewrite_func_decl(fn, probe);
    for (auto& t : copy.tests) rewrite_test_decl(t, probe);
}

bool import_entry_used_by_refs(const std::string& entry,
                               const TelosModule& target_mod,
                               const std::vector<UsedImportRef>& refs) {
    // Resolve `entry` in `target_mod` to its declaration (kind, id, name) and check if any ref matches.
    std::string err;
    const auto resolved = resolve_decl_in_module(target_mod, entry, err);
    if (!resolved.has_value()) {
        // Conservatively preserve unknown entries so DCE never masks an invalid selective import.
        return true;
    }
    for (const auto& r : refs) {
        if (r.kind != resolved->kind) continue;
        if (r.local_id_or_name == resolved->id || r.local_id_or_name == resolved->name) {
            return true;
        }
    }
    return false;
}

}  // namespace

// ============================================================================
// TelosRefactorEngine::dead_code_elimination
// ============================================================================

RefactorResult TelosRefactorEngine::dead_code_elimination(const std::vector<TelosModule>& mods,
                                                          const DeadCodeElimRequest& req) {
    using namespace refactor_detail;
    RefactorResult res;

    if (!req.module_name.empty() && find_module(mods, req.module_name) == nullptr) {
        res.diagnostics.push_back(make_diag(
            dendron::ErrorCode::DomainValidationFailed,
            "RefactorPreconditionFailed",
            "$.module_name",
            "Unknown module '" + req.module_name + "'",
            "existing workspace module or empty string",
            req.module_name));
        return res;
    }

    WorkspaceDceContext ctx;
    for (const auto& m : mods) {
        ctx.mod_by_name[m.module_name] = &m;
        for (const auto& imp : m.imports) {
            ctx.alias_map[m.module_name][std::string(imp.effective_alias())] = imp.module_name;
        }
    }

    // Seed liveness roots across workspace
    ShadowStack empty_shadows;
    for (const auto& m : mods) {
        const bool is_targeted = req.module_name.empty() || m.module_name == req.module_name;

        for (const auto& fn : m.functions) {
            if (!is_targeted || fn.export_c || fn.name == "main" ||
                fn.visibility == Visibility::Public) {
                ctx.mark_live(m.module_name, DceKind::Func, fn.id);
            }
        }
        for (const auto& ext : m.externs) {
            // Externs are not deleted by DCE; seed their signature types so referenced types stay live.
            ctx.mark_live(m.module_name, DceKind::Extern, ext.id);
        }
        for (const auto& g : m.globals) {
            if (!is_targeted || g.visibility == Visibility::Public) {
                ctx.mark_live(m.module_name, DceKind::Global, g.id);
            }
        }
        for (const auto& s : m.structs) {
            if (!is_targeted || s.visibility == Visibility::Public) {
                ctx.mark_live(m.module_name, DceKind::Struct, s.name);
            }
        }
        for (const auto& e : m.enums) {
            if (!is_targeted || e.visibility == Visibility::Public) {
                ctx.mark_live(m.module_name, DceKind::Enum, e.name);
            }
        }
        for (const auto& t : m.tests) {
            ctx.mark_callee_ref(m.module_name, t.target_fn_id);
            for (const auto& a : t.args) ctx.visit_expr(m.module_name, a, empty_shadows);
            if (t.expected_ret) ctx.visit_expr(m.module_name, *t.expected_ret, empty_shadows);
        }
    }

    ctx.run_worklist();

    size_t removed_fns = 0;
    size_t removed_globals = 0;
    size_t removed_structs = 0;
    size_t removed_enums = 0;
    size_t removed_imports = 0;

    for (const auto& orig : mods) {
        if (!req.module_name.empty() && orig.module_name != req.module_name) {
            continue;
        }
        TelosModule pruned = orig;

        // Prune unreachable Private functions (never export_c or main)
        pruned.functions.erase(
            std::remove_if(pruned.functions.begin(), pruned.functions.end(),
                           [&](const FuncDecl& fn) {
                               if (fn.visibility == Visibility::Public || fn.export_c ||
                                   fn.name == "main") {
                                   return false;
                               }
                               const bool keep = ctx.live.contains(
                                   DceNode{orig.module_name, DceKind::Func, fn.id});
                               if (!keep) ++removed_fns;
                               return !keep;
                           }),
            pruned.functions.end());

        // Prune unused Private globals
        pruned.globals.erase(
            std::remove_if(pruned.globals.begin(), pruned.globals.end(),
                           [&](const GlobalDecl& g) {
                               if (g.visibility == Visibility::Public) return false;
                               const bool keep = ctx.live.contains(
                                   DceNode{orig.module_name, DceKind::Global, g.id});
                               if (!keep) ++removed_globals;
                               return !keep;
                           }),
            pruned.globals.end());

        // Prune unused Private structs
        pruned.structs.erase(
            std::remove_if(pruned.structs.begin(), pruned.structs.end(),
                           [&](const StructDecl& s) {
                               if (s.visibility == Visibility::Public) return false;
                               const bool keep = ctx.live.contains(
                                   DceNode{orig.module_name, DceKind::Struct, s.name});
                               if (!keep) ++removed_structs;
                               return !keep;
                           }),
            pruned.structs.end());

        // Prune unused Private enums
        pruned.enums.erase(
            std::remove_if(pruned.enums.begin(), pruned.enums.end(),
                           [&](const EnumDecl& e) {
                               if (e.visibility == Visibility::Public) return false;
                               const bool keep = ctx.live.contains(
                                   DceNode{orig.module_name, DceKind::Enum, e.name});
                               if (!keep) ++removed_enums;
                               return !keep;
                           }),
            pruned.enums.end());

        // Prune dead ImportDecls and unused entries in ImportDecl::symbols
        std::unordered_map<std::string, std::vector<UsedImportRef>> surviving_refs;
        collect_alias_refs_in_module(pruned, surviving_refs);

        for (auto it = pruned.imports.begin(); it != pruned.imports.end();) {
            const std::string eff(it->effective_alias());
            auto rit = surviving_refs.find(eff);
            if (rit == surviving_refs.end() || rit->second.empty()) {
                it = pruned.imports.erase(it);
                ++removed_imports;
                continue;
            }
            if (!it->symbols.empty()) {
                auto tmit = ctx.mod_by_name.find(it->module_name);
                if (tmit != ctx.mod_by_name.end()) {
                    const TelosModule& tgt = *tmit->second;
                    const size_t before_sz = it->symbols.size();
                    it->symbols.erase(
                        std::remove_if(it->symbols.begin(), it->symbols.end(),
                                       [&](const std::string& entry) {
                                           return !import_entry_used_by_refs(entry, tgt,
                                                                             rit->second);
                                       }),
                        it->symbols.end());
                    removed_imports += (before_sz - it->symbols.size());
                    if (it->symbols.empty()) {
                        it = pruned.imports.erase(it);
                        continue;
                    }
                }
            }
            ++it;
        }

        if (auto p = diff_module_to_patch(orig, pruned); p.has_value()) {
            res.patch.module_patches.emplace(orig.module_name, std::move(*p));
        }
    }

    res.ok = true;
    res.summary.push_back("Dead code elimination pruned " + std::to_string(removed_fns) +
                          " fn(s), " + std::to_string(removed_globals) + " global(s), " +
                          std::to_string(removed_structs) + " struct(s), " +
                          std::to_string(removed_enums) + " enum(s), " +
                          std::to_string(removed_imports) + " dead import item(s)");
    return res;
}

// ============================================================================
// TelosRefactorEngine::modref_cluster
// ============================================================================

RefactorResult TelosRefactorEngine::modref_cluster(const VerifiedWorkspace& ws,
                                                   size_t min_cluster_size) {
    RefactorResult res;

    insight::ModRefClusterer clusterer;
    const std::vector<insight::ClassCandidate> candidates = clusterer.cluster_classes(ws.graph());
    const auto& sym_info_map = ws.node_id_to_symbol_info();

    auto format_node = [&](insight::NodeId nid) -> std::optional<std::string> {
        if (auto it = sym_info_map.find(nid); it != sym_info_map.end()) {
            return it->second.module_name + "::" + it->second.symbol_id;
        }
        if (const insight::Node* node = ws.graph().get_node(nid); node != nullptr && !node->name.empty()) {
            return node->name;
        }
        return std::nullopt;
    };

    for (const auto& cand : candidates) {
        ClusterRecommendation rec;
        rec.suggested_name = cand.suggested_name;

        for (insight::NodeId vid : cand.member_variables) {
            if (auto s = format_node(vid); s.has_value()) {
                rec.member_globals_or_types.push_back(std::move(*s));
            }
        }
        for (insight::NodeId fid : cand.member_methods) {
            if (auto s = format_node(fid); s.has_value()) {
                rec.member_functions.push_back(std::move(*s));
            }
        }

        std::sort(rec.member_globals_or_types.begin(), rec.member_globals_or_types.end());
        rec.member_globals_or_types.erase(
            std::unique(rec.member_globals_or_types.begin(), rec.member_globals_or_types.end()),
            rec.member_globals_or_types.end());

        std::sort(rec.member_functions.begin(), rec.member_functions.end());
        rec.member_functions.erase(
            std::unique(rec.member_functions.begin(), rec.member_functions.end()),
            rec.member_functions.end());

        const size_t total_members =
            rec.member_globals_or_types.size() + rec.member_functions.size();
        if (total_members < min_cluster_size) {
            continue;
        }
        res.clusters.push_back(std::move(rec));
    }

    std::sort(res.clusters.begin(), res.clusters.end(),
              [](const ClusterRecommendation& a, const ClusterRecommendation& b) {
                  return std::tie(a.suggested_name, a.member_globals_or_types, a.member_functions) <
                         std::tie(b.suggested_name, b.member_globals_or_types, b.member_functions);
              });

    res.ok = true;
    res.summary.push_back("ModRefClusterer discovered " + std::to_string(res.clusters.size()) +
                          " cluster recommendation(s) (min_cluster_size=" +
                          std::to_string(min_cluster_size) + ")");
    return res;
}

}  // namespace telos
