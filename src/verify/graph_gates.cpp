#include "telos/graph_gates.hpp"

#include "insight/analysis/context_sensitive_alias.hpp"
#include "insight/analysis/control_dependence.hpp"
#include "insight/analysis/icfg.hpp"
#include "insight/analysis/ide_solver.hpp"
#include "insight/analysis/lcp_analysis.hpp"
#include "insight/analysis/memory_ssa.hpp"
#include "insight/analysis/modref_cluster.hpp"
#include "insight/analysis/provenance.hpp"
#include "insight/analysis/svfg.hpp"

#include <algorithm>
#include <cstdint>
#include <functional>
#include <optional>
#include <queue>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace telos {

namespace {

using dendron::ErrorCode;
using dendron::synth::RepairDiagnostic;
using dendron::synth::SynthStage;

constexpr uint32_t kMaxWalkDepth = 256;

RepairDiagnostic make_diag(SynthStage stage,
                           ErrorCode error_code,
                           std::string code,
                           std::string json_path,
                           std::string message,
                           std::string expected = {},
                           std::string actual = {}) {
    RepairDiagnostic d;
    d.stage = stage;
    d.error_code = error_code;
    d.code = std::move(code);
    d.json_path = std::move(json_path);
    d.message = std::move(message);
    d.expected = std::move(expected);
    d.actual = std::move(actual);
    return d;
}

std::string canonical_lock_target_key(const Expr& expr, uint32_t depth = 0) {
    if (depth > kMaxWalkDepth) {
        return {};
    }
    return std::visit(
        [&](const auto& node) -> std::string {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Var>) {
                return node.name;
            } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                 std::is_same_v<T, Expr::BorrowMut>) {
                return node.var_name;
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                return node.operand ? canonical_lock_target_key(*node.operand, depth + 1)
                                    : std::string{};
            } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                return node.arc ? canonical_lock_target_key(*node.arc, depth + 1)
                                : std::string{};
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                const std::string base =
                    node.base ? canonical_lock_target_key(*node.base, depth + 1) : std::string{};
                return base.empty() ? node.field_name : (base + "." + node.field_name);
            } else {
                return {};
            }
        },
        expr.node);
}

std::string root_var_of_expr(const Expr& expr, uint32_t depth = 0) {
    if (depth > kMaxWalkDepth) {
        return {};
    }
    return std::visit(
        [&](const auto& node) -> std::string {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Var>) {
                return node.name;
            } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                 std::is_same_v<T, Expr::BorrowMut> ||
                                 std::is_same_v<T, Expr::BufAsSlice> ||
                                 std::is_same_v<T, Expr::BufAsMutSlice> ||
                                 std::is_same_v<T, Expr::VarAddrMut>) {
                return node.var_name;
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                return node.operand ? root_var_of_expr(*node.operand, depth + 1) : std::string{};
            } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                return node.arc ? root_var_of_expr(*node.arc, depth + 1) : std::string{};
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base ? root_var_of_expr(*node.base, depth + 1) : std::string{};
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                return node.slice ? root_var_of_expr(*node.slice, depth + 1) : std::string{};
            } else if constexpr (std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice> ||
                                 std::is_same_v<T, Expr::VecBorrow> ||
                                 std::is_same_v<T, Expr::VecBorrowMut>) {
                return node.vec ? root_var_of_expr(*node.vec, depth + 1) : std::string{};
            } else {
                return {};
            }
        },
        expr.node);
}

// Generic child-expression visitor so every AST walk stays exhaustive across all IR v1..v13 nodes.
template <typename Fn>
void visit_expr_children(const Expr& expr, Fn&& fn) {
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Unary> || std::is_same_v<T, Expr::Deref> ||
                          std::is_same_v<T, Expr::Cast> || std::is_same_v<T, Expr::BitCast> ||
                          std::is_same_v<T, Expr::FnPtrIsNull> ||
                          std::is_same_v<T, Expr::HandleIsNull> ||
                          std::is_same_v<T, Expr::StrzAsSlice>) {
                if (node.operand) fn(*node.operand);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) fn(*node.lhs);
                if (node.rhs) fn(*node.rhs);
            } else if constexpr (std::is_same_v<T, Expr::Call> || std::is_same_v<T, Expr::Spawn>) {
                for (const auto& a : node.args) fn(a);
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                if (node.callee) fn(*node.callee);
                for (const auto& a : node.args) fn(a);
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) fn(fv);
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) fn(*node.base);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.payload) fn(*node.payload);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew> ||
                                 std::is_same_v<T, Expr::ArcNew>) {
                if (node.value) fn(*node.value);
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                if (node.value) fn(*node.value);
                if (node.drop_fn) fn(*node.drop_fn);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen> ||
                                 std::is_same_v<T, Expr::SliceAsRawPtr>) {
                if (node.slice) fn(*node.slice);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) fn(*node.slice);
                if (node.index) fn(*node.index);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice) fn(*node.slice);
                if (node.start) fn(*node.start);
                if (node.len) fn(*node.len);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe> ||
                                 std::is_same_v<T, Expr::SliceLoadBe> ||
                                 std::is_same_v<T, Expr::SliceLoadU16>) {
                if (node.slice) fn(*node.slice);
                if (node.offset) fn(*node.offset);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc> ||
                                 std::is_same_v<T, Expr::ArenaAlloc>) {
                if (node.len) fn(*node.len);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                if (node.cap) fn(*node.cap);
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                 std::is_same_v<T, Expr::ArenaCap>) {
                if (node.arena) fn(*node.arena);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) fn(*node.buf);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew> ||
                                 std::is_same_v<T, Expr::RwLockNew>) {
                if (node.init) fn(*node.init);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                if (node.target) fn(*node.target);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd> ||
                                 std::is_same_v<T, Expr::AtomicFetchSub>) {
                if (node.target) fn(*node.target);
                if (node.delta) fn(*node.delta);
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                if (node.target) fn(*node.target);
                if (node.value) fn(*node.value);
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                if (node.target) fn(*node.target);
                if (node.expected) fn(*node.expected);
                if (node.desired) fn(*node.desired);
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                if (node.condvar) fn(*node.condvar);
                if (node.mutex) fn(*node.mutex);
                if (node.timeout_ns) fn(*node.timeout_ns);
            } else if constexpr (std::is_same_v<T, Expr::ArcClone> ||
                                 std::is_same_v<T, Expr::ArcDeref> ||
                                 std::is_same_v<T, Expr::ArcStrongCount> ||
                                 std::is_same_v<T, Expr::ArcIntoRaw>) {
                if (node.arc) fn(*node.arc);
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> ||
                                 std::is_same_v<T, Expr::ArcBorrowRaw> ||
                                 std::is_same_v<T, Expr::ArcCloneRaw>) {
                if (node.raw) fn(*node.raw);
            } else if constexpr (std::is_same_v<T, Expr::VecLen> ||
                                 std::is_same_v<T, Expr::VecCap> ||
                                 std::is_same_v<T, Expr::VecPop> ||
                                 std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice>) {
                if (node.vec) fn(*node.vec);
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                if (node.vec) fn(*node.vec);
                if (node.value) fn(*node.value);
            } else if constexpr (std::is_same_v<T, Expr::VecGet> ||
                                 std::is_same_v<T, Expr::VecBorrow> ||
                                 std::is_same_v<T, Expr::VecBorrowMut> ||
                                 std::is_same_v<T, Expr::VecRemove>) {
                if (node.vec) fn(*node.vec);
                if (node.index) fn(*node.index);
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                if (node.vec) fn(*node.vec);
                if (node.additional) fn(*node.additional);
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                if (node.vec) fn(*node.vec);
                if (node.src) fn(*node.src);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> ||
                                 std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                if (node.ptr) fn(*node.ptr);
                if (node.len) fn(*node.len);
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                if (node.align) fn(*node.align);
                if (node.size) fn(*node.size);
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp> ||
                                 std::is_same_v<T, Expr::SliceEq>) {
                if (node.a) fn(*node.a);
                if (node.b) fn(*node.b);
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                if (node.slice) fn(*node.slice);
                if (node.needle) fn(*node.needle);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                if (node.ptr) fn(*node.ptr);
                if (node.byte_offset) fn(*node.byte_offset);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr> ||
                                 std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                if (node.ptr) fn(*node.ptr);
            }
        },
        expr.node);
}

template <typename ExprFn>
void visit_stmt_exprs(const Stmt& stmt, ExprFn&& fn) {
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Stmt::Let>) {
                if (node.init.has_value()) fn(*node.init);
            } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                 std::is_same_v<T, Stmt::FieldSet> ||
                                 std::is_same_v<T, Stmt::DerefAssign> ||
                                 std::is_same_v<T, Stmt::OsErrnoSet>) {
                fn(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::If>) {
                fn(node.cond);
            } else if constexpr (std::is_same_v<T, Stmt::While>) {
                fn(node.cond);
            } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                if (node.value.has_value()) fn(*node.value);
            } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                fn(node.expr);
            } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                fn(node.scrutinee);
            } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                fn(node.index);
                fn(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                fn(node.dst);
                fn(node.dst_ofs);
                fn(node.src);
                fn(node.src_ofs);
                fn(node.len);
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe> ||
                                 std::is_same_v<T, Stmt::SliceStoreBe> ||
                                 std::is_same_v<T, Stmt::SliceStoreU16>) {
                fn(node.offset);
                fn(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                fn(node.target);
                fn(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                fn(node.mutex_expr);
            } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                 std::is_same_v<T, Stmt::WithWriteLock>) {
                fn(node.rwlock_expr);
            } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                fn(node.condvar);
                fn(node.mutex);
            } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                fn(node.condvar);
            } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                fn(node.vec);
                fn(node.index);
                fn(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                fn(node.vec);
            } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                fn(node.ptr);
            } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                fn(node.dst);
                fn(node.value);
            } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                fn(node.vec);
                fn(node.new_len);
            } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                fn(node.ns);
            } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                 std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                fn(node.ptr);
                fn(node.value);
            }
        },
        stmt.node);
}

struct FnRecord {
    size_t mod_idx = 0;
    size_t fn_idx = 0;
    const TelosModule* mod = nullptr;
    const FuncDecl* fn = nullptr;
    std::string key;        // fn.id (single-module) or mod::fn.id (workspace)
    std::string json_path;  // $.functions[i] or mod:$.functions[i]
};

struct ResolvedCallee {
    enum class Kind : uint8_t { Unknown, LocalFn, Extern, Imported };
    Kind kind = Kind::Unknown;
    size_t fn_rec_idx = 0;
    const ExternFuncDecl* ext = nullptr;
    const ImportedFuncView* imp = nullptr;
};

struct GateContext {
    std::vector<const TelosModule*> modules;
    std::unordered_map<std::string, const ImportedSymbolTable*> imports_by_mod;
    bool qualify_keys = false;

    std::vector<FnRecord> fns;
    std::unordered_map<std::string, size_t> fn_idx_by_key;
    // Per-module quick lookups
    std::vector<std::unordered_map<std::string, size_t>> local_fn_by_id;
    std::vector<std::unordered_map<std::string, size_t>> local_fn_by_name;
    std::vector<std::unordered_map<std::string, const ExternFuncDecl*>> local_ext_by_id;
    std::vector<std::unordered_set<std::string>> local_global_names;
    std::unordered_map<std::string, size_t> mod_idx_by_name;

    void build_indices() {
        const size_t n_mods = modules.size();
        local_fn_by_id.resize(n_mods);
        local_fn_by_name.resize(n_mods);
        local_ext_by_id.resize(n_mods);
        local_global_names.resize(n_mods);

        for (size_t mi = 0; mi < n_mods; ++mi) {
            const TelosModule& m = *modules[mi];
            mod_idx_by_name.emplace(m.module_name, mi);
            for (const auto& g : m.globals) {
                local_global_names[mi].insert(g.name);
            }
            for (const auto& ext : m.externs) {
                local_ext_by_id[mi].emplace(ext.id, &ext);
            }
            const std::string jp_prefix = qualify_keys ? (m.module_name + ":") : std::string{};
            for (size_t fi = 0; fi < m.functions.size(); ++fi) {
                const FuncDecl& fn = m.functions[fi];
                const size_t idx = fns.size();
                FnRecord rec;
                rec.mod_idx = mi;
                rec.fn_idx = fi;
                rec.mod = &m;
                rec.fn = &fn;
                rec.key = qualify_keys ? (m.module_name + "::" + fn.id) : fn.id;
                rec.json_path = jp_prefix + "$.functions[" + std::to_string(fi) + "]";
                fn_idx_by_key.emplace(rec.key, idx);
                local_fn_by_id[mi].emplace(fn.id, idx);
                local_fn_by_name[mi].emplace(fn.name, idx);
                fns.push_back(std::move(rec));
            }
        }
    }

    [[nodiscard]] ResolvedCallee resolve_callee(size_t caller_mod_idx,
                                                std::string_view callee_id) const {
        if (const auto q = split_qualified_name(callee_id); q.has_value()) {
            const std::string& mod_name = modules[caller_mod_idx]->module_name;
            if (const auto imp_it = imports_by_mod.find(mod_name);
                imp_it != imports_by_mod.end() && imp_it->second != nullptr) {
                if (const ImportedModuleView* view = imp_it->second->find_module_by_alias(q->alias);
                    view != nullptr) {
                    if (const ImportedFuncView* ifn = view->find_func(q->local); ifn != nullptr) {
                        if (qualify_keys) {
                            const std::string target_key = view->module_name + "::" + ifn->id;
                            if (const auto fit = fn_idx_by_key.find(target_key);
                                fit != fn_idx_by_key.end()) {
                                return ResolvedCallee{
                                    ResolvedCallee::Kind::LocalFn, fit->second, nullptr, ifn};
                            }
                        }
                        return ResolvedCallee{ResolvedCallee::Kind::Imported, 0, nullptr, ifn};
                    }
                }
            }
            return {};
        }

        const std::string cid(callee_id);
        if (const auto it = local_fn_by_id[caller_mod_idx].find(cid);
            it != local_fn_by_id[caller_mod_idx].end()) {
            return ResolvedCallee{ResolvedCallee::Kind::LocalFn, it->second, nullptr, nullptr};
        }
        if (const auto it = local_ext_by_id[caller_mod_idx].find(cid);
            it != local_ext_by_id[caller_mod_idx].end()) {
            return ResolvedCallee{ResolvedCallee::Kind::Extern, 0, it->second, nullptr};
        }
        if (const auto it = local_fn_by_name[caller_mod_idx].find(cid);
            it != local_fn_by_name[caller_mod_idx].end()) {
            return ResolvedCallee{ResolvedCallee::Kind::LocalFn, it->second, nullptr, nullptr};
        }
        return {};
    }

    [[nodiscard]] bool is_global_var_name(size_t mod_idx, const std::string& name) const {
        if (local_global_names[mod_idx].contains(name)) {
            return true;
        }
        if (const auto q = split_qualified_name(name); q.has_value()) {
            const std::string& mod_name = modules[mod_idx]->module_name;
            if (const auto imp_it = imports_by_mod.find(mod_name);
                imp_it != imports_by_mod.end() && imp_it->second != nullptr) {
                return imp_it->second->find_global(name) != nullptr;
            }
        }
        return false;
    }

    [[nodiscard]] std::string canonical_global_lock_key(size_t mod_idx,
                                                        const std::string& raw_key) const {
        if (raw_key.empty()) {
            return {};
        }
        // Extract root identifier before first '.'
        const size_t dot = raw_key.find('.');
        const std::string root = (dot == std::string::npos) ? raw_key : raw_key.substr(0, dot);
        const std::string suffix = (dot == std::string::npos) ? std::string{} : raw_key.substr(dot);

        if (local_global_names[mod_idx].contains(root)) {
            return "global::" + modules[mod_idx]->module_name + "::" + root + suffix;
        }
        if (const auto q = split_qualified_name(root); q.has_value()) {
            const std::string& mod_name = modules[mod_idx]->module_name;
            if (const auto imp_it = imports_by_mod.find(mod_name);
                imp_it != imports_by_mod.end() && imp_it->second != nullptr) {
                if (const ImportedGlobalView* gv = imp_it->second->find_global(root);
                    gv != nullptr) {
                    return "global::" + gv->owner_module + "::" + gv->name + suffix;
                }
            }
        }
        return {};
    }
};

// Collect variables whose address / mutable borrow is ever taken in a function,
// plus candidate local variables and mut-borrowed call arguments (for LCP soundness & Stage 2).
struct FnVarProfile {
    std::unordered_set<std::string> mut_borrowed_or_addr_taken;
    std::unordered_set<std::string> call_result_vars;
    std::unordered_set<std::string> call_mut_arg_vars;
    std::unordered_set<std::string> raw_ptr_vars;
    std::unordered_set<std::string> addr_taken_vars;
    std::unordered_set<std::string> tracked_raw_ptr_vars;
    std::unordered_set<std::string> pure_const_locals;
    std::unordered_set<std::string> local_and_param_vars;
    std::unordered_map<std::string, TypeKind> var_type_kinds;
};

bool expr_contains_call(const Expr& e, uint32_t depth = 0) {
    if (depth > kMaxWalkDepth) return false;
    if (std::holds_alternative<Expr::Call>(e.node) ||
        std::holds_alternative<Expr::CallIndirect>(e.node)) {
        return true;
    }
    bool found = false;
    visit_expr_children(e, [&](const Expr& child) {
        if (!found && expr_contains_call(child, depth + 1)) found = true;
    });
    return found;
}

bool is_pure_const_int_expr(const Expr& e,
                            const std::unordered_set<std::string>& pure_vars,
                            uint32_t depth = 0) {
    if (depth > kMaxWalkDepth) return false;
    return std::visit(
        [&](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitI32> || std::is_same_v<T, Expr::LitI64>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                return pure_vars.contains(node.name);
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                return node.op == UnaryOp::Neg && node.operand &&
                       is_pure_const_int_expr(*node.operand, pure_vars, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (!node.lhs || !node.rhs) return false;
                if (node.op != BinaryOp::Add && node.op != BinaryOp::Sub &&
                    node.op != BinaryOp::Mul) {
                    return false;
                }
                return is_pure_const_int_expr(*node.lhs, pure_vars, depth + 1) &&
                       is_pure_const_int_expr(*node.rhs, pure_vars, depth + 1);
            } else {
                return false;
            }
        },
        e.node);
}

bool is_tracked_ptr_source_expr(const Expr& e,
                                const std::unordered_set<std::string>& tracked_ptrs,
                                uint32_t depth = 0) {
    if (depth > kMaxWalkDepth) return false;
    return std::visit(
        [&](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::VarAddrMut> ||
                          std::is_same_v<T, Expr::SliceAsRawPtr>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                return node.ptr && is_tracked_ptr_source_expr(*node.ptr, tracked_ptrs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                return tracked_ptrs.contains(node.name);
            } else {
                return false;
            }
        },
        e.node);
}

void collect_fn_var_profile(const FuncDecl& fn, FnVarProfile& out) {
    std::unordered_set<std::string> param_names;
    std::unordered_set<std::string> match_or_guard_names;
    std::unordered_set<std::string> uninit_let_names;
    std::unordered_set<std::string> let_names;
    std::unordered_map<std::string, std::vector<const Expr*>> var_write_exprs;
    std::unordered_set<std::string> raw_buf_local_names;

    for (const auto& p : fn.params) {
        param_names.insert(p.name);
        out.local_and_param_vars.insert(p.name);
        out.var_type_kinds[p.name] = p.type.kind;
        if (p.type.kind == TypeKind::Handle && p.type.name == "RawBuf") {
            out.raw_ptr_vars.insert(p.name);
        }
    }

    auto walk_expr = [&](auto& self_e, const Expr& e, uint32_t depth) -> void {
        if (depth > kMaxWalkDepth) return;
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                    out.mut_borrowed_or_addr_taken.insert(node.var_name);
                } else if constexpr (std::is_same_v<T, Expr::VarAddrMut>) {
                    out.mut_borrowed_or_addr_taken.insert(node.var_name);
                    out.raw_ptr_vars.insert(node.var_name);
                    out.addr_taken_vars.insert(node.var_name);
                    out.call_mut_arg_vars.insert(node.var_name);
                } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                    if (node.slice) {
                        const std::string rv = root_var_of_expr(*node.slice);
                        if (!rv.empty()) {
                            out.raw_ptr_vars.insert(rv);
                            out.addr_taken_vars.insert(rv);
                        }
                    }
                } else if constexpr (std::is_same_v<T, Expr::Call> ||
                                     std::is_same_v<T, Expr::CallIndirect>) {
                    for (const auto& arg : node.args) {
                        if (const auto* bm = std::get_if<Expr::BorrowMut>(&arg.node)) {
                            out.call_mut_arg_vars.insert(bm->var_name);
                        } else if (const auto* va = std::get_if<Expr::VarAddrMut>(&arg.node)) {
                            out.call_mut_arg_vars.insert(va->var_name);
                        } else if (const auto* bms = std::get_if<Expr::BufAsMutSlice>(&arg.node)) {
                            out.call_mut_arg_vars.insert(bms->var_name);
                            out.mut_borrowed_or_addr_taken.insert(bms->var_name);
                        } else if (const auto* vms = std::get_if<Expr::VecAsMutSlice>(&arg.node)) {
                            if (vms->vec) {
                                const std::string rv = root_var_of_expr(*vms->vec);
                                if (!rv.empty()) {
                                    out.call_mut_arg_vars.insert(rv);
                                    out.mut_borrowed_or_addr_taken.insert(rv);
                                }
                            }
                        } else if (const auto* vbm = std::get_if<Expr::VecBorrowMut>(&arg.node)) {
                            if (vbm->vec) {
                                const std::string rv = root_var_of_expr(*vbm->vec);
                                if (!rv.empty()) {
                                    out.call_mut_arg_vars.insert(rv);
                                    out.mut_borrowed_or_addr_taken.insert(rv);
                                }
                            }
                        } else if (const auto* v = std::get_if<Expr::Var>(&arg.node)) {
                            if (const auto tit = out.var_type_kinds.find(v->name);
                                tit != out.var_type_kinds.end() &&
                                (tit->second == TypeKind::MutRef ||
                                 tit->second == TypeKind::MutSlice)) {
                                out.call_mut_arg_vars.insert(v->name);
                                out.mut_borrowed_or_addr_taken.insert(v->name);
                            }
                        }
                    }
                }
            },
            e.node);
        visit_expr_children(e, [&](const Expr& child) { self_e(self_e, child, depth + 1); });
    };

    auto walk_stmts = [&](auto& self_s, const std::vector<Stmt>& stmts, uint32_t depth) -> void {
        if (depth > kMaxWalkDepth) return;
        for (const auto& s : stmts) {
            visit_stmt_exprs(s, [&](const Expr& e) { walk_expr(walk_expr, e, 0); });
            std::visit(
                [&](const auto& node) {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Stmt::Let>) {
                        out.local_and_param_vars.insert(node.name);
                        out.var_type_kinds[node.name] = node.type.kind;
                        let_names.insert(node.name);
                        if (node.init.has_value()) {
                            var_write_exprs[node.name].push_back(&(*node.init));
                            if (expr_contains_call(*node.init)) {
                                out.call_result_vars.insert(node.name);
                            }
                        } else {
                            uninit_let_names.insert(node.name);
                        }
                        if (node.type.kind == TypeKind::Handle && node.type.name == "RawBuf") {
                            out.raw_ptr_vars.insert(node.name);
                            raw_buf_local_names.insert(node.name);
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        var_write_exprs[node.name].push_back(&node.value);
                        if (expr_contains_call(node.value)) {
                            out.call_result_vars.insert(node.name);
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                        out.mut_borrowed_or_addr_taken.insert(node.var_name);
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        self_s(self_s, node.then_body, depth + 1);
                        self_s(self_s, node.else_body, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::While>) {
                        self_s(self_s, node.body, depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                        for (const auto& arm : node.arms) {
                            if (arm.bind_name.has_value()) {
                                out.local_and_param_vars.insert(*arm.bind_name);
                                match_or_guard_names.insert(*arm.bind_name);
                            }
                            self_s(self_s, arm.body, depth + 1);
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::WithLock> ||
                                         std::is_same_v<T, Stmt::WithReadLock> ||
                                         std::is_same_v<T, Stmt::WithWriteLock>) {
                        out.mut_borrowed_or_addr_taken.insert(node.guard_name);
                        match_or_guard_names.insert(node.guard_name);
                        self_s(self_s, node.body, depth + 1);
                    }
                },
                s.node);
        }
    };

    walk_stmts(walk_stmts, fn.body, 0);

    // Greatest fixed point for pure_const_locals: only locals whose EVERY write is a pure
    // signed-integer constant/affine expression over other pure_const_locals (eliminates Top
    // lattice leaks from uninitialized/parameter-derived locals in LCP dead-branch pruning).
    for (const auto& v : let_names) {
        if (param_names.contains(v) || match_or_guard_names.contains(v) ||
            uninit_let_names.contains(v) || out.mut_borrowed_or_addr_taken.contains(v) ||
            out.call_result_vars.contains(v)) {
            continue;
        }
        if (const auto wit = var_write_exprs.find(v);
            wit != var_write_exprs.end() && !wit->second.empty()) {
            out.pure_const_locals.insert(v);
        }
    }
    bool pure_changed = true;
    while (pure_changed) {
        pure_changed = false;
        for (auto it = out.pure_const_locals.begin(); it != out.pure_const_locals.end();) {
            bool all_pure = true;
            if (const auto wit = var_write_exprs.find(*it); wit != var_write_exprs.end()) {
                for (const Expr* rhs : wit->second) {
                    if (!is_pure_const_int_expr(*rhs, out.pure_const_locals)) {
                        all_pure = false;
                        break;
                    }
                }
            } else {
                all_pure = false;
            }
            if (!all_pure) {
                it = out.pure_const_locals.erase(it);
                pure_changed = true;
            } else {
                ++it;
            }
        }
    }

    // Greatest fixed point for tracked_raw_ptr_vars: RawBuf locals whose EVERY write comes from
    // VarAddrMut, SliceAsRawPtr, RawPtrOffset, or another tracked_raw_ptr_var (never opaque FFI/params).
    for (const auto& pv : raw_buf_local_names) {
        if (param_names.contains(pv) || match_or_guard_names.contains(pv) ||
            uninit_let_names.contains(pv) || out.mut_borrowed_or_addr_taken.contains(pv)) {
            continue;
        }
        if (const auto wit = var_write_exprs.find(pv);
            wit != var_write_exprs.end() && !wit->second.empty()) {
            out.tracked_raw_ptr_vars.insert(pv);
        }
    }
    bool ptr_changed = true;
    while (ptr_changed) {
        ptr_changed = false;
        for (auto it = out.tracked_raw_ptr_vars.begin(); it != out.tracked_raw_ptr_vars.end();) {
            bool all_tracked = true;
            if (const auto wit = var_write_exprs.find(*it); wit != var_write_exprs.end()) {
                for (const Expr* rhs : wit->second) {
                    if (!is_tracked_ptr_source_expr(*rhs, out.tracked_raw_ptr_vars)) {
                        all_tracked = false;
                        break;
                    }
                }
            } else {
                all_tracked = false;
            }
            if (!all_tracked) {
                it = out.tracked_raw_ptr_vars.erase(it);
                ptr_changed = true;
            } else {
                ++it;
            }
        }
    }
}

// ============================================================================
// Direct Effect Classification for Statements & Expressions
// ============================================================================

uint32_t direct_expr_effects(const Expr& expr, uint32_t depth = 0) {
    if (depth > kMaxWalkDepth) return EffectBits::Pure;
    uint32_t eff = EffectBits::Pure;
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::BoxNew> || std::is_same_v<T, Expr::BufAlloc> ||
                          std::is_same_v<T, Expr::ArenaCreate> ||
                          std::is_same_v<T, Expr::ArenaAlloc> || std::is_same_v<T, Expr::VecNew> ||
                          std::is_same_v<T, Expr::VecPush> || std::is_same_v<T, Expr::VecReserve> ||
                          std::is_same_v<T, Expr::VecExtendSlice> ||
                          std::is_same_v<T, Expr::ArcNew> ||
                          std::is_same_v<T, Expr::ArcNewWithDrop> ||
                          std::is_same_v<T, Expr::AlignedAllocBytes>) {
                eff |= EffectBits::Alloc;
            } else if constexpr (std::is_same_v<T, Expr::Spawn> || std::is_same_v<T, Expr::Join>) {
                eff |= EffectBits::Thread;
            } else if constexpr (std::is_same_v<T, Expr::ClockMonotonicNs> ||
                                 std::is_same_v<T, Expr::ClockRealtimeNs> ||
                                 std::is_same_v<T, Expr::OsErrnoGet>) {
                eff |= EffectBits::Io;
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout> ||
                                 std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::RwLockNew> ||
                                 std::is_same_v<T, Expr::CondVarNew>) {
                eff |= EffectBits::Lock;
            }
        },
        expr.node);
    visit_expr_children(expr, [&](const Expr& child) { eff |= direct_expr_effects(child, depth + 1); });
    return eff;
}

uint32_t direct_stmt_own_effects(const Stmt& stmt) {
    uint32_t eff = EffectBits::Pure;
    visit_stmt_exprs(stmt, [&](const Expr& e) { eff |= direct_expr_effects(e, 0); });
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Stmt::WithLock> ||
                          std::is_same_v<T, Stmt::WithReadLock> ||
                          std::is_same_v<T, Stmt::WithWriteLock> ||
                          std::is_same_v<T, Stmt::CondVarWait> ||
                          std::is_same_v<T, Stmt::CondVarNotify>) {
                eff |= EffectBits::Lock;
            } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                eff |= EffectBits::Io;
            } else if constexpr (std::is_same_v<T, Stmt::ThreadYield> ||
                                 std::is_same_v<T, Stmt::ThreadSleepNs>) {
                eff |= EffectBits::Thread;
            } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                eff |= EffectBits::Alloc;
            }
        },
        stmt.node);
    return eff;
}

// ============================================================================
// Stage 3: Constant-Time & Secret Implicit-Flow Analysis
// ============================================================================

bool is_public_metadata_expr(const Expr& expr) {
    return std::holds_alternative<Expr::SliceLen>(expr.node) ||
           std::holds_alternative<Expr::VecLen>(expr.node) ||
           std::holds_alternative<Expr::VecCap>(expr.node) ||
           std::holds_alternative<Expr::BufLen>(expr.node) ||
           std::holds_alternative<Expr::ArenaUsed>(expr.node) ||
           std::holds_alternative<Expr::ArenaCap>(expr.node) ||
           std::holds_alternative<Expr::ArcStrongCount>(expr.node) ||
           std::holds_alternative<Expr::SizeofType>(expr.node);
}

struct CallReturnSecretSummary {
    // True if function i returns a secret originating from its OWN explicit secret/CT params.
    std::vector<bool> returns_own_secret;
    // param_flows_to_ret[i][p] == true if parameter p of function i can flow to its return value.
    std::vector<std::vector<bool>> param_flows_to_ret;
};

bool is_expr_secret(const Expr& expr,
                    size_t caller_mod_idx,
                    const GateContext& ctx,
                    const std::unordered_set<std::string>& secret_vars,
                    const CallReturnSecretSummary& ret_summary,
                    uint32_t depth = 0) {
    if (depth > kMaxWalkDepth) {
        return false;
    }
    if (is_public_metadata_expr(expr)) {
        return false;
    }
    return std::visit(
        [&](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool> || std::is_same_v<T, Expr::LitI32> ||
                          std::is_same_v<T, Expr::LitI64> || std::is_same_v<T, Expr::LitU32> ||
                          std::is_same_v<T, Expr::LitU64> || std::is_same_v<T, Expr::LitF32> ||
                          std::is_same_v<T, Expr::LitF64> || std::is_same_v<T, Expr::LitStrZ> ||
                          std::is_same_v<T, Expr::StackBufZero> ||
                          std::is_same_v<T, Expr::FnAddr> || std::is_same_v<T, Expr::FnPtrNull> ||
                          std::is_same_v<T, Expr::CondVarNew> ||
                          std::is_same_v<T, Expr::ClockMonotonicNs> ||
                          std::is_same_v<T, Expr::ClockRealtimeNs> ||
                          std::is_same_v<T, Expr::VecNew> || std::is_same_v<T, Expr::HandleNull> ||
                          std::is_same_v<T, Expr::OsErrnoGet> ||
                          std::is_same_v<T, Expr::CpuCount> ||
                          std::is_same_v<T, Expr::SizeofType>) {
                return false;
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                return secret_vars.contains(node.name);
            } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                 std::is_same_v<T, Expr::BorrowMut> ||
                                 std::is_same_v<T, Expr::BufAsSlice> ||
                                 std::is_same_v<T, Expr::BufAsMutSlice> ||
                                 std::is_same_v<T, Expr::VarAddrMut>) {
                return secret_vars.contains(node.var_name);
            } else if constexpr (std::is_same_v<T, Expr::Join>) {
                return secret_vars.contains(node.handle_var);
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                const ResolvedCallee rc = ctx.resolve_callee(caller_mod_idx, node.callee_id);
                if (rc.kind == ResolvedCallee::Kind::LocalFn) {
                    // Callsite-sensitive return taint: secret iff callee returns its own secret
                    // OR any secret actual arg flows to callee's return value!
                    if (ret_summary.returns_own_secret[rc.fn_rec_idx]) {
                        return true;
                    }
                    const auto& p2r = ret_summary.param_flows_to_ret[rc.fn_rec_idx];
                    for (size_t a = 0; a < node.args.size() && a < p2r.size(); ++a) {
                        if (p2r[a] && is_expr_secret(node.args[a], caller_mod_idx, ctx, secret_vars,
                                                     ret_summary, depth + 1)) {
                            return true;
                        }
                    }
                    return false;
                }
                // For extern / imported callees, if any argument is secret, conservatively treat
                // the return value as secret-dependent.
                for (const auto& a : node.args) {
                    if (is_expr_secret(a, caller_mod_idx, ctx, secret_vars, ret_summary,
                                       depth + 1)) {
                        return true;
                    }
                }
                return false;
            } else {
                bool any_secret = false;
                visit_expr_children(expr, [&](const Expr& child) {
                    if (!any_secret &&
                        is_expr_secret(child, caller_mod_idx, ctx, secret_vars, ret_summary,
                                       depth + 1)) {
                        any_secret = true;
                    }
                });
                return any_secret;
            }
        },
        expr.node);
}

void run_constant_time_stage(
    const GateContext& ctx,
    const insight::InsightGraph& graph,
    const insight::ContextSensitiveAliasAnalysis* cs_alias,
    const insight::SparseValueFlowGraph* svfg,
    const std::vector<FnVarProfile>& fn_profiles,
    const std::unordered_map<std::string, std::unordered_map<std::string, std::vector<insight::NodeId>>>&
        fn_var_nodes,
    const GraphGateOptions& opts,
    GraphGateSummary& summary,
    std::vector<RepairDiagnostic>& diagnostics,
    bool& ok) {
    const size_t n_fns = ctx.fns.size();
    if (n_fns == 0) {
        return;
    }

    // Seed explicit/own secret parameters per function
    std::vector<std::vector<bool>> fn_own_param_secret(n_fns);
    std::vector<std::vector<bool>> fn_param_secret(n_fns);
    CallReturnSecretSummary ret_summary;
    ret_summary.returns_own_secret.assign(n_fns, false);
    ret_summary.param_flows_to_ret.resize(n_fns);

    std::vector<std::unordered_set<std::string>> fn_secret_vars(n_fns);
    std::vector<std::unordered_set<std::string>> fn_public_meta_only_vars(n_fns);

    for (size_t i = 0; i < n_fns; ++i) {
        const FuncDecl& fn = *ctx.fns[i].fn;
        fn_own_param_secret[i].assign(fn.params.size(), false);
        fn_param_secret[i].assign(fn.params.size(), false);
        ret_summary.param_flows_to_ret[i].assign(fn.params.size(), false);
        bool any_explicit_secret = false;
        for (size_t p = 0; p < fn.params.size(); ++p) {
            if (fn.params[p].secret) {
                any_explicit_secret = true;
                fn_own_param_secret[i][p] = true;
                fn_param_secret[i][p] = true;
            }
        }
        if (fn.constant_time && !any_explicit_secret) {
            for (size_t p = 0; p < fn.params.size(); ++p) {
                fn_own_param_secret[i][p] = true;
                fn_param_secret[i][p] = true;
            }
        }
        // Identify variables assigned exclusively from public metadata ops (SliceLen, VecLen, etc.)
        // so graph-level VFG edges don't falsely taint length variables.
        std::unordered_set<std::string> assigned_pub_meta;
        std::unordered_set<std::string> assigned_non_pub_meta;
        auto scan_meta = [&](auto& self_s, const std::vector<Stmt>& stmts, uint32_t d) -> void {
            if (d > kMaxWalkDepth) return;
            for (const auto& s : stmts) {
                if (const auto* ls = std::get_if<Stmt::Let>(&s.node)) {
                    if (ls->init.has_value() && is_public_metadata_expr(*ls->init)) {
                        assigned_pub_meta.insert(ls->name);
                    } else if (ls->init.has_value()) {
                        assigned_non_pub_meta.insert(ls->name);
                    }
                } else if (const auto* as = std::get_if<Stmt::Assign>(&s.node)) {
                    if (is_public_metadata_expr(as->value)) {
                        assigned_pub_meta.insert(as->name);
                    } else {
                        assigned_non_pub_meta.insert(as->name);
                    }
                } else if (const auto* ifs = std::get_if<Stmt::If>(&s.node)) {
                    self_s(self_s, ifs->then_body, d + 1);
                    self_s(self_s, ifs->else_body, d + 1);
                } else if (const auto* ws = std::get_if<Stmt::While>(&s.node)) {
                    self_s(self_s, ws->body, d + 1);
                } else if (const auto* ms = std::get_if<Stmt::Match>(&s.node)) {
                    for (const auto& arm : ms->arms) self_s(self_s, arm.body, d + 1);
                } else if (const auto* wl = std::get_if<Stmt::WithLock>(&s.node)) {
                    self_s(self_s, wl->body, d + 1);
                } else if (const auto* wr = std::get_if<Stmt::WithReadLock>(&s.node)) {
                    self_s(self_s, wr->body, d + 1);
                } else if (const auto* ww = std::get_if<Stmt::WithWriteLock>(&s.node)) {
                    self_s(self_s, ww->body, d + 1);
                }
            }
        };
        scan_meta(scan_meta, fn.body, 0);
        for (const auto& v : assigned_pub_meta) {
            if (!assigned_non_pub_meta.contains(v)) {
                fn_public_meta_only_vars[i].insert(v);
            }
        }
    }

    // Compute callsite-sensitive return summaries: returns_own_secret[i] and param_flows_to_ret[i][p]
    // Origin IDs: -1 = own secret source, >= 0 = parameter index p.
    {
        std::vector<std::unordered_map<std::string, std::unordered_set<int>>> fn_var_deps(n_fns);
        for (size_t i = 0; i < n_fns; ++i) {
            const FuncDecl& fn = *ctx.fns[i].fn;
            for (size_t p = 0; p < fn.params.size(); ++p) {
                fn_var_deps[i][fn.params[p].name].insert(static_cast<int>(p));
                if (fn_own_param_secret[i][p]) {
                    fn_var_deps[i][fn.params[p].name].insert(-1);
                }
            }
        }
        auto collect_expr_deps = [&](auto& self_e, const Expr& e, size_t mod_idx,
                                     const std::unordered_map<std::string, std::unordered_set<int>>& vdeps,
                                     std::unordered_set<int>& out_deps, uint32_t d) -> void {
            if (d > kMaxWalkDepth || is_public_metadata_expr(e)) return;
            std::visit(
                [&](const auto& node) {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Expr::Var>) {
                        if (const auto it = vdeps.find(node.name); it != vdeps.end()) {
                            out_deps.insert(it->second.begin(), it->second.end());
                        }
                    } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                         std::is_same_v<T, Expr::BorrowMut> ||
                                         std::is_same_v<T, Expr::BufAsSlice> ||
                                         std::is_same_v<T, Expr::BufAsMutSlice> ||
                                         std::is_same_v<T, Expr::VarAddrMut>) {
                        if (const auto it = vdeps.find(node.var_name); it != vdeps.end()) {
                            out_deps.insert(it->second.begin(), it->second.end());
                        }
                    } else if constexpr (std::is_same_v<T, Expr::Join>) {
                        if (const auto it = vdeps.find(node.handle_var); it != vdeps.end()) {
                            out_deps.insert(it->second.begin(), it->second.end());
                        }
                    } else if constexpr (std::is_same_v<T, Expr::Call>) {
                        const ResolvedCallee rc = ctx.resolve_callee(mod_idx, node.callee_id);
                        if (rc.kind == ResolvedCallee::Kind::LocalFn) {
                            if (ret_summary.returns_own_secret[rc.fn_rec_idx]) {
                                out_deps.insert(-1);
                            }
                            const auto& p2r = ret_summary.param_flows_to_ret[rc.fn_rec_idx];
                            for (size_t a = 0; a < node.args.size() && a < p2r.size(); ++a) {
                                if (p2r[a]) {
                                    self_e(self_e, node.args[a], mod_idx, vdeps, out_deps, d + 1);
                                }
                            }
                        } else {
                            for (const auto& a : node.args) {
                                self_e(self_e, a, mod_idx, vdeps, out_deps, d + 1);
                            }
                        }
                    } else {
                        visit_expr_children(e, [&](const Expr& child) {
                            self_e(self_e, child, mod_idx, vdeps, out_deps, d + 1);
                        });
                    }
                },
                e.node);
        };

        bool dep_changed = true;
        for (size_t iter = 0; dep_changed && iter < 32; ++iter) {
            dep_changed = false;
            for (size_t i = 0; i < n_fns; ++i) {
                const FnRecord& rec = ctx.fns[i];
                auto& vdeps = fn_var_deps[i];
                auto add_var_deps = [&](const std::string& vname, const std::unordered_set<int>& ds) {
                    if (vname.empty() || ds.empty()) return;
                    auto& dst = vdeps[vname];
                    for (int x : ds) {
                        if (dst.insert(x).second) dep_changed = true;
                    }
                };
                auto walk_dep_stmts = [&](auto& self_s, const std::vector<Stmt>& stmts,
                                          uint32_t d) -> void {
                    if (d > kMaxWalkDepth) return;
                    for (const auto& s : stmts) {
                        std::visit(
                            [&](const auto& node) {
                                using T = std::decay_t<decltype(node)>;
                                if constexpr (std::is_same_v<T, Stmt::Let>) {
                                    if (node.init.has_value()) {
                                        std::unordered_set<int> ds;
                                        collect_expr_deps(collect_expr_deps, *node.init, rec.mod_idx,
                                                          vdeps, ds, 0);
                                        add_var_deps(node.name, ds);
                                    }
                                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                                    std::unordered_set<int> ds;
                                    collect_expr_deps(collect_expr_deps, node.value, rec.mod_idx,
                                                      vdeps, ds, 0);
                                    add_var_deps(node.name, ds);
                                } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                                     std::is_same_v<T, Stmt::DerefAssign> ||
                                                     std::is_same_v<T, Stmt::SliceSet> ||
                                                     std::is_same_v<T, Stmt::SliceStoreLe> ||
                                                     std::is_same_v<T, Stmt::SliceStoreBe> ||
                                                     std::is_same_v<T, Stmt::SliceStoreU16>) {
                                    std::unordered_set<int> ds;
                                    collect_expr_deps(collect_expr_deps, node.value, rec.mod_idx,
                                                      vdeps, ds, 0);
                                    add_var_deps(node.var_name, ds);
                                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                                    if (node.value.has_value()) {
                                        std::unordered_set<int> ds;
                                        collect_expr_deps(collect_expr_deps, *node.value, rec.mod_idx,
                                                          vdeps, ds, 0);
                                        for (int x : ds) {
                                            if (x < 0) {
                                                if (!ret_summary.returns_own_secret[i]) {
                                                    ret_summary.returns_own_secret[i] = true;
                                                    dep_changed = true;
                                                }
                                            } else if (static_cast<size_t>(x) <
                                                       ret_summary.param_flows_to_ret[i].size()) {
                                                if (!ret_summary.param_flows_to_ret[i][x]) {
                                                    ret_summary.param_flows_to_ret[i][x] = true;
                                                    dep_changed = true;
                                                }
                                            }
                                        }
                                    }
                                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                                    self_s(self_s, node.then_body, d + 1);
                                    self_s(self_s, node.else_body, d + 1);
                                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                                    self_s(self_s, node.body, d + 1);
                                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                                    std::unordered_set<int> ds;
                                    collect_expr_deps(collect_expr_deps, node.scrutinee, rec.mod_idx,
                                                      vdeps, ds, 0);
                                    for (const auto& arm : node.arms) {
                                        if (arm.bind_name.has_value()) {
                                            add_var_deps(*arm.bind_name, ds);
                                        }
                                        self_s(self_s, arm.body, d + 1);
                                    }
                                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                                    std::unordered_set<int> ds;
                                    collect_expr_deps(collect_expr_deps, node.mutex_expr, rec.mod_idx,
                                                      vdeps, ds, 0);
                                    add_var_deps(node.guard_name, ds);
                                    self_s(self_s, node.body, d + 1);
                                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                                    std::unordered_set<int> ds;
                                    collect_expr_deps(collect_expr_deps, node.rwlock_expr,
                                                      rec.mod_idx, vdeps, ds, 0);
                                    add_var_deps(node.guard_name, ds);
                                    self_s(self_s, node.body, d + 1);
                                }
                            },
                            s.node);
                    }
                };
                walk_dep_stmts(walk_dep_stmts, rec.fn->body, 0);
            }
        }
    }

    // Track which functions pass secret arguments to which local callees (for in_ct_context & verified count)
    std::vector<std::unordered_set<size_t>> secret_callees(n_fns);

    // Build quick node_id -> (fn_rec_idx, var_name) map for VFG & CSAlias secret propagation
    std::unordered_map<insight::NodeId, std::pair<size_t, std::string>> node_to_fn_var;
    if (svfg != nullptr || cs_alias != nullptr) {
        for (size_t i = 0; i < n_fns; ++i) {
            if (const auto fit = fn_var_nodes.find(ctx.fns[i].key); fit != fn_var_nodes.end()) {
                for (const auto& [vname, nids] : fit->second) {
                    for (insight::NodeId nid : nids) {
                        node_to_fn_var.emplace(nid, std::pair{i, vname});
                    }
                }
            }
        }
    }

    // Fixed-point interprocedural + intraprocedural secret propagation
    bool changed = true;
    for (size_t iter = 0; changed && iter < 32; ++iter) {
        changed = false;
        for (size_t i = 0; i < n_fns; ++i) {
            const FnRecord& rec = ctx.fns[i];
            const FuncDecl& fn = *rec.fn;
            const FnVarProfile& prof = fn_profiles[i];
            auto& sec = fn_secret_vars[i];

            for (size_t p = 0; p < fn.params.size(); ++p) {
                if (fn_param_secret[i][p]) {
                    if (sec.insert(fn.params[p].name).second) {
                        changed = true;
                    }
                }
            }

            auto prop_expr = [&](auto& self_e, const Expr& e, uint32_t d) -> void {
                if (d > kMaxWalkDepth) return;
                if (const auto* call = std::get_if<Expr::Call>(&e.node)) {
                    const ResolvedCallee rc = ctx.resolve_callee(rec.mod_idx, call->callee_id);
                    bool any_arg_secret = false;
                    for (size_t a = 0; a < call->args.size(); ++a) {
                        if (is_expr_secret(call->args[a], rec.mod_idx, ctx, sec, ret_summary, 0)) {
                            any_arg_secret = true;
                            if (rc.kind == ResolvedCallee::Kind::LocalFn) {
                                secret_callees[i].insert(rc.fn_rec_idx);
                                if (a < fn_param_secret[rc.fn_rec_idx].size() &&
                                    !fn_param_secret[rc.fn_rec_idx][a]) {
                                    fn_param_secret[rc.fn_rec_idx][a] = true;
                                    changed = true;
                                }
                            }
                        }
                    }
                    // If a call receives a secret argument and also takes a mutable borrow/pointer arg,
                    // conservatively taint the mutable target.
                    if (any_arg_secret) {
                        for (const auto& arg : call->args) {
                            if (const auto* bm = std::get_if<Expr::BorrowMut>(&arg.node)) {
                                if (sec.insert(bm->var_name).second) changed = true;
                            } else if (const auto* va = std::get_if<Expr::VarAddrMut>(&arg.node)) {
                                if (sec.insert(va->var_name).second) changed = true;
                            } else if (const auto* bms = std::get_if<Expr::BufAsMutSlice>(&arg.node)) {
                                if (sec.insert(bms->var_name).second) changed = true;
                            } else if (const auto* vms = std::get_if<Expr::VecAsMutSlice>(&arg.node)) {
                                if (vms->vec) {
                                    const std::string rv = root_var_of_expr(*vms->vec);
                                    if (!rv.empty() && sec.insert(rv).second) changed = true;
                                }
                            } else if (const auto* vbm = std::get_if<Expr::VecBorrowMut>(&arg.node)) {
                                if (vbm->vec) {
                                    const std::string rv = root_var_of_expr(*vbm->vec);
                                    if (!rv.empty() && sec.insert(rv).second) changed = true;
                                }
                            } else if (const auto* v = std::get_if<Expr::Var>(&arg.node)) {
                                if (const auto tit = prof.var_type_kinds.find(v->name);
                                    tit != prof.var_type_kinds.end() &&
                                    (tit->second == TypeKind::MutRef ||
                                     tit->second == TypeKind::MutSlice)) {
                                    if (sec.insert(v->name).second) changed = true;
                                }
                            }
                        }
                    }
                } else if (const auto* sp = std::get_if<Expr::Spawn>(&e.node)) {
                    const ResolvedCallee rc = ctx.resolve_callee(rec.mod_idx, sp->callee_id);
                    if (rc.kind == ResolvedCallee::Kind::LocalFn) {
                        for (size_t a = 0; a < sp->args.size(); ++a) {
                            if (is_expr_secret(sp->args[a], rec.mod_idx, ctx, sec, ret_summary, 0)) {
                                secret_callees[i].insert(rc.fn_rec_idx);
                                if (a < fn_param_secret[rc.fn_rec_idx].size() &&
                                    !fn_param_secret[rc.fn_rec_idx][a]) {
                                    fn_param_secret[rc.fn_rec_idx][a] = true;
                                    changed = true;
                                }
                            }
                        }
                    }
                } else if (const auto* vp = std::get_if<Expr::VecPush>(&e.node)) {
                    if (vp->vec && vp->value &&
                        is_expr_secret(*vp->value, rec.mod_idx, ctx, sec, ret_summary, 0)) {
                        const std::string rv = root_var_of_expr(*vp->vec);
                        if (!rv.empty() && sec.insert(rv).second) changed = true;
                    }
                } else if (const auto* ve = std::get_if<Expr::VecExtendSlice>(&e.node)) {
                    if (ve->vec && ve->src &&
                        is_expr_secret(*ve->src, rec.mod_idx, ctx, sec, ret_summary, 0)) {
                        const std::string rv = root_var_of_expr(*ve->vec);
                        if (!rv.empty() && sec.insert(rv).second) changed = true;
                    }
                }
                visit_expr_children(e, [&](const Expr& child) { self_e(self_e, child, d + 1); });
            };

            auto prop_stmts = [&](auto& self_s, const std::vector<Stmt>& stmts, uint32_t d) -> void {
                if (d > kMaxWalkDepth) return;
                for (const auto& s : stmts) {
                    visit_stmt_exprs(s, [&](const Expr& e) { prop_expr(prop_expr, e, 0); });
                    std::visit(
                        [&](const auto& node) {
                            using T = std::decay_t<decltype(node)>;
                            if constexpr (std::is_same_v<T, Stmt::Let>) {
                                if (node.init.has_value() &&
                                    is_expr_secret(*node.init, rec.mod_idx, ctx, sec,
                                                   ret_summary, 0)) {
                                    if (sec.insert(node.name).second) changed = true;
                                }
                            } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                                if (is_expr_secret(node.value, rec.mod_idx, ctx, sec,
                                                   ret_summary, 0)) {
                                    if (sec.insert(node.name).second) changed = true;
                                }
                            } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                                 std::is_same_v<T, Stmt::DerefAssign> ||
                                                 std::is_same_v<T, Stmt::SliceSet> ||
                                                 std::is_same_v<T, Stmt::SliceStoreLe> ||
                                                 std::is_same_v<T, Stmt::SliceStoreBe> ||
                                                 std::is_same_v<T, Stmt::SliceStoreU16>) {
                                if (is_expr_secret(node.value, rec.mod_idx, ctx, sec,
                                                   ret_summary, 0)) {
                                    if (sec.insert(node.var_name).second) changed = true;
                                }
                            } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                                if (is_expr_secret(node.value, rec.mod_idx, ctx, sec,
                                                   ret_summary, 0)) {
                                    const std::string rv = root_var_of_expr(node.target);
                                    if (!rv.empty() && sec.insert(rv).second) changed = true;
                                }
                            } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                                 std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                                if (is_expr_secret(node.value, rec.mod_idx, ctx, sec,
                                                   ret_summary, 0)) {
                                    const std::string rv = root_var_of_expr(node.ptr);
                                    if (!rv.empty()) {
                                        if (sec.insert(rv).second) changed = true;
                                        if (cs_alias != nullptr) {
                                            if (const auto fit = fn_var_nodes.find(rec.key);
                                                fit != fn_var_nodes.end()) {
                                                if (const auto pit = fit->second.find(rv);
                                                    pit != fit->second.end()) {
                                                    for (insight::NodeId pnid : pit->second) {
                                                        for (const auto& loc :
                                                             cs_alias->get_points_to_set(pnid)) {
                                                            if (const auto mit =
                                                                    node_to_fn_var.find(loc.base_object);
                                                                mit != node_to_fn_var.end()) {
                                                                if (fn_secret_vars[mit->second.first]
                                                                        .insert(mit->second.second)
                                                                        .second) {
                                                                    changed = true;
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                                if (is_expr_secret(node.src, rec.mod_idx, ctx, sec,
                                                   ret_summary, 0)) {
                                    const std::string rv = root_var_of_expr(node.dst);
                                    if (!rv.empty() && sec.insert(rv).second) changed = true;
                                }
                            } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                                if (is_expr_secret(node.value, rec.mod_idx, ctx, sec,
                                                   ret_summary, 0)) {
                                    const std::string rv = root_var_of_expr(node.dst);
                                    if (!rv.empty() && sec.insert(rv).second) changed = true;
                                }
                            } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                                if (is_expr_secret(node.value, rec.mod_idx, ctx, sec,
                                                   ret_summary, 0)) {
                                    const std::string rv = root_var_of_expr(node.vec);
                                    if (!rv.empty() && sec.insert(rv).second) changed = true;
                                }
                            } else if constexpr (std::is_same_v<T, Stmt::If>) {
                                self_s(self_s, node.then_body, d + 1);
                                self_s(self_s, node.else_body, d + 1);
                            } else if constexpr (std::is_same_v<T, Stmt::While>) {
                                self_s(self_s, node.body, d + 1);
                            } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                                const bool scrut_sec = is_expr_secret(
                                    node.scrutinee, rec.mod_idx, ctx, sec, ret_summary, 0);
                                for (const auto& arm : node.arms) {
                                    if (scrut_sec && arm.bind_name.has_value()) {
                                        if (sec.insert(*arm.bind_name).second) changed = true;
                                    }
                                    self_s(self_s, arm.body, d + 1);
                                }
                            } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                                if (is_expr_secret(node.mutex_expr, rec.mod_idx, ctx, sec,
                                                   ret_summary, 0)) {
                                    if (sec.insert(node.guard_name).second) changed = true;
                                }
                                self_s(self_s, node.body, d + 1);
                            } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                                 std::is_same_v<T, Stmt::WithWriteLock>) {
                                if (is_expr_secret(node.rwlock_expr, rec.mod_idx, ctx, sec,
                                                   ret_summary, 0)) {
                                    if (sec.insert(node.guard_name).second) changed = true;
                                }
                                self_s(self_s, node.body, d + 1);
                            }
                        },
                        s.node);
                }
            };

            prop_stmts(prop_stmts, fn.body, 0);
        }

        // Supplement with SVFG value-flow propagation (for aliased memory loads/stores),
        // strictly skipping public-metadata-only variables (SliceLen / VecLen / BufLen)
        // and skipping interprocedural VFG_RET so callsite-sensitive return taint stays precise.
        if (svfg != nullptr) {
            std::queue<insight::NodeId> work;
            std::unordered_set<insight::NodeId> visited;
            for (size_t i = 0; i < n_fns; ++i) {
                if (fn_secret_vars[i].empty()) continue;
                const auto fit = fn_var_nodes.find(ctx.fns[i].key);
                if (fit == fn_var_nodes.end()) continue;
                for (const auto& vname : fn_secret_vars[i]) {
                    const auto vit = fit->second.find(vname);
                    if (vit == fit->second.end()) continue;
                    for (insight::NodeId nid : vit->second) {
                        if (visited.insert(nid).second) {
                            work.push(nid);
                        }
                    }
                }
            }
            while (!work.empty()) {
                const insight::NodeId cur = work.front();
                work.pop();
                const auto cur_fn_it = node_to_fn_var.find(cur);
                for (insight::NodeId dst : svfg->get_downstream_uses(cur)) {
                    if (!visited.insert(dst).second) continue;
                    if (const auto mit = node_to_fn_var.find(dst); mit != node_to_fn_var.end()) {
                        // Only propagate intraprocedurally along SVFG so callsite-sensitive
                        // return taint does not bleed across distinct callers of a pure helper.
                        if (cur_fn_it != node_to_fn_var.end() &&
                            cur_fn_it->second.first != mit->second.first) {
                            continue;
                        }
                        const size_t target_fn = mit->second.first;
                        const std::string& target_var = mit->second.second;
                        if (fn_public_meta_only_vars[target_fn].contains(target_var)) {
                            continue;
                        }
                        if (fn_secret_vars[target_fn].insert(target_var).second) {
                            changed = true;
                        }
                    }
                    work.push(dst);
                }
            }
        }
    }
    (void)graph;

    // Compute in_ct_context[i]: true for every constant_time function AND every helper function
    // transitively called with a secret argument from a constant_time function!
    std::vector<bool> in_ct_context(n_fns, false);
    {
        std::queue<size_t> q;
        for (size_t i = 0; i < n_fns; ++i) {
            if (ctx.fns[i].fn->constant_time) {
                in_ct_context[i] = true;
                q.push(i);
            }
        }
        while (!q.empty()) {
            const size_t u = q.front();
            q.pop();
            for (size_t v : secret_callees[u]) {
                if (!in_ct_context[v]) {
                    in_ct_context[v] = true;
                    q.push(v);
                }
            }
        }
    }

    // Now audit every function for Constant-Time & Secret Implicit-Flow violations
    std::vector<size_t> fn_violation_count(n_fns, 0);

    for (size_t i = 0; i < n_fns; ++i) {
        const FnRecord& rec = ctx.fns[i];
        const FuncDecl& fn = *rec.fn;
        const auto& sec = fn_secret_vars[i];
        if (sec.empty() && !fn.constant_time && !in_ct_context[i]) {
            continue;
        }

        const std::string default_diag_code =
            fn.constant_time ? "ConstantTimeViolation" : "SecretImplicitFlow";

        auto report_ct_coded = [&](const std::string& code,
                                   const std::string& path,
                                   const std::string& msg,
                                   const std::string& expected,
                                   const std::string& actual) {
            ++fn_violation_count[i];
            ++summary.constant_time_violations;
            if (opts.strict_constant_time) {
                ok = false;
                diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DomainValidationFailed,
                    code,
                    path,
                    msg,
                    expected,
                    actual));
            }
        };

        auto report_ct = [&](const std::string& path,
                             const std::string& msg,
                             const std::string& expected,
                             const std::string& actual) {
            report_ct_coded(default_diag_code, path, msg, expected, actual);
        };

        auto audit_expr = [&](auto& self_e, const Expr& e, const std::string& epath,
                              uint32_t d) -> void {
            if (d > kMaxWalkDepth) return;
            std::visit(
                [&](const auto& node) {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Expr::Binary>) {
                        if (node.lhs && node.rhs) {
                            const bool lsec = is_expr_secret(
                                *node.lhs, rec.mod_idx, ctx, sec, ret_summary, 0);
                            const bool rsec = is_expr_secret(
                                *node.rhs, rec.mod_idx, ctx, sec, ret_summary, 0);
                            if ((node.op == BinaryOp::And || node.op == BinaryOp::Or) &&
                                (lsec || rsec)) {
                                report_ct(
                                    epath,
                                    "Secret-dependent short-circuit logical operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' leaks secret via conditional branch in '" + fn.name + "'",
                                    "branchless bitwise operation on secret values",
                                    std::string(binary_op_to_string(node.op)));
                            }
                            if (in_ct_context[i] &&
                                (node.op == BinaryOp::Div || node.op == BinaryOp::Rem) &&
                                (lsec || rsec)) {
                                report_ct_coded(
                                    "ConstantTimeViolation",
                                    epath,
                                    "Variable-time integer '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' on secret operand in constant_time context ('" +
                                        fn.name + "')",
                                    "constant-time arithmetic (no div/rem on secrets)",
                                    std::string(binary_op_to_string(node.op)));
                            }
                        }
                    } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                        if (node.index &&
                            is_expr_secret(*node.index, rec.mod_idx, ctx, sec, ret_summary, 0)) {
                            report_ct(
                                epath,
                                "Secret-dependent slice index lookup leaks secret via cache timing in '" +
                                    fn.name + "'",
                                "public index for slice_index",
                                "slice_index");
                        }
                    } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                        if ((node.start &&
                             is_expr_secret(*node.start, rec.mod_idx, ctx, sec, ret_summary, 0)) ||
                            (node.len &&
                             is_expr_secret(*node.len, rec.mod_idx, ctx, sec, ret_summary, 0))) {
                            report_ct(
                                epath,
                                "Secret-dependent subslice offset/length leaks secret via memory addressing in '" +
                                    fn.name + "'",
                                "public offset and length for subslice",
                                "subslice");
                        }
                    } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe> ||
                                         std::is_same_v<T, Expr::SliceLoadBe> ||
                                         std::is_same_v<T, Expr::SliceLoadU16>) {
                        if (node.offset &&
                            is_expr_secret(*node.offset, rec.mod_idx, ctx, sec, ret_summary, 0)) {
                            report_ct(
                                epath,
                                "Secret-dependent slice load offset leaks secret via cache timing in '" +
                                    fn.name + "'",
                                "public offset for slice_load",
                                "slice_load");
                        }
                    } else if constexpr (std::is_same_v<T, Expr::VecGet> ||
                                         std::is_same_v<T, Expr::VecBorrow> ||
                                         std::is_same_v<T, Expr::VecBorrowMut> ||
                                         std::is_same_v<T, Expr::VecRemove>) {
                        if (node.index &&
                            is_expr_secret(*node.index, rec.mod_idx, ctx, sec, ret_summary, 0)) {
                            report_ct(
                                epath,
                                "Secret-dependent vector index lookup leaks secret via cache timing in '" +
                                    fn.name + "'",
                                "public index for vector access",
                                "vec_index");
                        }
                    } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                        if (node.byte_offset &&
                            is_expr_secret(*node.byte_offset, rec.mod_idx, ctx, sec,
                                           ret_summary, 0)) {
                            report_ct(
                                epath,
                                "Secret-dependent raw pointer offset leaks secret via cache timing in '" +
                                    fn.name + "'",
                                "public byte offset for raw_ptr_offset",
                                "raw_ptr_offset");
                        }
                    } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr> ||
                                         std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                        if (node.ptr &&
                            is_expr_secret(*node.ptr, rec.mod_idx, ctx, sec, ret_summary, 0)) {
                            report_ct(
                                epath,
                                "Secret-dependent raw pointer load leaks secret via cache timing in '" +
                                    fn.name + "'",
                                "public address for raw_ptr_load",
                                "raw_ptr_load");
                        }
                    } else if constexpr (std::is_same_v<T, Expr::Call>) {
                        if (in_ct_context[i]) {
                            bool any_arg_secret = false;
                            for (const auto& a : node.args) {
                                if (is_expr_secret(a, rec.mod_idx, ctx, sec, ret_summary, 0)) {
                                    any_arg_secret = true;
                                    break;
                                }
                            }
                            if (any_arg_secret) {
                                const ResolvedCallee rc =
                                    ctx.resolve_callee(rec.mod_idx, node.callee_id);
                                if (rc.kind == ResolvedCallee::Kind::Extern) {
                                    report_ct_coded(
                                        "ConstantTimeViolation",
                                        epath,
                                        "Opaque extern call '" + node.callee_id +
                                            "' with secret argument in constant_time context ('" +
                                            fn.name + "') cannot be proven constant-time",
                                        "pure Telos constant_time callee",
                                        node.callee_id);
                                } else if (rc.kind == ResolvedCallee::Kind::Imported &&
                                           rc.imp != nullptr && !rc.imp->constant_time) {
                                    report_ct_coded(
                                        "ConstantTimeViolation",
                                        epath,
                                        "Imported non-constant_time call '" + node.callee_id +
                                            "' with secret argument in constant_time context ('" +
                                            fn.name + "')",
                                        "imported callee marked (constant_time true)",
                                        node.callee_id);
                                }
                            }
                        }
                    } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                        if (in_ct_context[i]) {
                            bool any_secret = node.callee &&
                                              is_expr_secret(*node.callee, rec.mod_idx, ctx, sec,
                                                             ret_summary, 0);
                            for (const auto& a : node.args) {
                                if (!any_secret &&
                                    is_expr_secret(a, rec.mod_idx, ctx, sec, ret_summary, 0)) {
                                    any_secret = true;
                                }
                            }
                            if (any_secret) {
                                report_ct_coded(
                                    "ConstantTimeViolation",
                                    epath,
                                    "Opaque indirect call with secret argument in constant_time context ('" +
                                        fn.name + "')",
                                    "direct constant_time call",
                                    "call_indirect");
                            }
                        }
                    } else if constexpr (std::is_same_v<T, Expr::SliceCmp> ||
                                         std::is_same_v<T, Expr::SliceEq>) {
                        if (in_ct_context[i] &&
                            ((node.a && is_expr_secret(*node.a, rec.mod_idx, ctx, sec,
                                                       ret_summary, 0)) ||
                             (node.b && is_expr_secret(*node.b, rec.mod_idx, ctx, sec,
                                                       ret_summary, 0)))) {
                            report_ct_coded(
                                "ConstantTimeViolation",
                                epath,
                                "Short-circuiting slice_cmp/slice_eq on secret slice in constant_time context ('" +
                                    fn.name + "') leaks timing",
                                "branchless byte-by-byte XOR-OR comparison loop",
                                "slice_eq");
                        }
                    } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                        if (in_ct_context[i] &&
                            ((node.slice && is_expr_secret(*node.slice, rec.mod_idx, ctx, sec,
                                                           ret_summary, 0)) ||
                             (node.needle && is_expr_secret(*node.needle, rec.mod_idx, ctx, sec,
                                                            ret_summary, 0)))) {
                            report_ct_coded(
                                "ConstantTimeViolation",
                                epath,
                                "Short-circuiting slice_find_byte on secret data in constant_time context ('" +
                                    fn.name + "') leaks timing",
                                "constant-time full scan without early exit",
                                "slice_find_byte");
                        }
                    }
                },
                e.node);
            visit_expr_children(e, [&](const Expr& child) { self_e(self_e, child, epath, d + 1); });
        };

        auto audit_stmts = [&](auto& self_s, const std::vector<Stmt>& stmts,
                               const std::string& base_path, uint32_t d) -> void {
            if (d > kMaxWalkDepth) return;
            for (size_t si = 0; si < stmts.size(); ++si) {
                const std::string spath = base_path + "[" + std::to_string(si) + "]";
                visit_stmt_exprs(stmts[si], [&](const Expr& e) { audit_expr(audit_expr, e, spath, 0); });
                std::visit(
                    [&](const auto& node) {
                        using T = std::decay_t<decltype(node)>;
                        if constexpr (std::is_same_v<T, Stmt::If>) {
                            if (is_expr_secret(node.cond, rec.mod_idx, ctx, sec, ret_summary,
                                               0)) {
                                report_ct(
                                    spath + ".cond",
                                    "Secret-dependent 'if' branch condition in function '" +
                                        fn.name + "' leaks secret via control-flow timing",
                                    "branchless expression (e.g. bitwise ops / cast) without secret-dependent branch",
                                    "if");
                            }
                            self_s(self_s, node.then_body, spath + ".then_body", d + 1);
                            self_s(self_s, node.else_body, spath + ".else_body", d + 1);
                        } else if constexpr (std::is_same_v<T, Stmt::While>) {
                            if (is_expr_secret(node.cond, rec.mod_idx, ctx, sec, ret_summary,
                                               0)) {
                                report_ct(
                                    spath + ".cond",
                                    "Secret-dependent 'while' loop condition in function '" +
                                        fn.name + "' leaks secret via iteration-count timing",
                                    "public loop bound independent of secret values",
                                    "while");
                            }
                            self_s(self_s, node.body, spath + ".body", d + 1);
                        } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                            if (is_expr_secret(node.scrutinee, rec.mod_idx, ctx, sec,
                                               ret_summary, 0)) {
                                report_ct(
                                    spath + ".scrutinee",
                                    "Secret-dependent 'match' scrutinee in function '" + fn.name +
                                        "' leaks secret via control-flow timing",
                                    "public match scrutinee",
                                    "match");
                            }
                            for (size_t ai = 0; ai < node.arms.size(); ++ai) {
                                self_s(self_s, node.arms[ai].body,
                                       spath + ".arms[" + std::to_string(ai) + "].body", d + 1);
                            }
                        } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                            if (is_expr_secret(node.index, rec.mod_idx, ctx, sec, ret_summary,
                                               0)) {
                                report_ct(
                                    spath + ".index",
                                    "Secret-dependent slice_set index leaks secret via cache timing in '" +
                                        fn.name + "'",
                                    "public index for slice_set",
                                    "slice_set");
                            }
                        } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe> ||
                                             std::is_same_v<T, Stmt::SliceStoreBe> ||
                                             std::is_same_v<T, Stmt::SliceStoreU16>) {
                            if (is_expr_secret(node.offset, rec.mod_idx, ctx, sec,
                                               ret_summary, 0)) {
                                report_ct(
                                    spath + ".offset",
                                    "Secret-dependent slice_store offset leaks secret via cache timing in '" +
                                        fn.name + "'",
                                    "public offset for slice_store",
                                    "slice_store");
                            }
                        } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                            if (is_expr_secret(node.dst_ofs, rec.mod_idx, ctx, sec,
                                               ret_summary, 0) ||
                                is_expr_secret(node.src_ofs, rec.mod_idx, ctx, sec,
                                               ret_summary, 0) ||
                                is_expr_secret(node.len, rec.mod_idx, ctx, sec, ret_summary,
                                               0)) {
                                report_ct(
                                    spath,
                                    "Secret-dependent slice_copy offset/length leaks secret via memory timing in '" +
                                        fn.name + "'",
                                    "public offsets and length for slice_copy",
                                    "slice_copy");
                            }
                        } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                            if (is_expr_secret(node.index, rec.mod_idx, ctx, sec, ret_summary,
                                               0)) {
                                report_ct(
                                    spath + ".index",
                                    "Secret-dependent vec_set index leaks secret via cache timing in '" +
                                        fn.name + "'",
                                    "public index for vec_set",
                                    "vec_set");
                            }
                        } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                             std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                            if (is_expr_secret(node.ptr, rec.mod_idx, ctx, sec, ret_summary,
                                               0)) {
                                report_ct(
                                    spath + ".ptr",
                                    "Secret-dependent raw_ptr_store address leaks secret via cache timing in '" +
                                        fn.name + "'",
                                    "public address for raw_ptr_store",
                                    "raw_ptr_store");
                            }
                        } else if constexpr (std::is_same_v<T, Stmt::WithLock> ||
                                             std::is_same_v<T, Stmt::WithReadLock> ||
                                             std::is_same_v<T, Stmt::WithWriteLock>) {
                            self_s(self_s, node.body, spath + ".body", d + 1);
                        }
                    },
                    stmts[si].node);
            }
        };

        audit_stmts(audit_stmts, fn.body, rec.json_path + ".body", 0);
    }

    // Count constant_time_fns_verified (0 own violations AND 0 violations in secret-receiving callees)
    for (size_t i = 0; i < n_fns; ++i) {
        if (!ctx.fns[i].fn->constant_time) {
            continue;
        }
        bool clean = (fn_violation_count[i] == 0);
        if (clean) {
            std::queue<size_t> q;
            std::unordered_set<size_t> seen = {i};
            for (size_t c : secret_callees[i]) {
                if (seen.insert(c).second) q.push(c);
            }
            while (!q.empty()) {
                const size_t u = q.front();
                q.pop();
                if (fn_violation_count[u] > 0) {
                    clean = false;
                    break;
                }
                for (size_t c : secret_callees[u]) {
                    if (seen.insert(c).second) q.push(c);
                }
            }
        }
        if (clean) {
            ++summary.constant_time_fns_verified;
        }
    }
}

// ============================================================================
// Unified Runner for Both Single-Module and Workspace Graph Gates
// ============================================================================

GraphGateOutcome run_graph_gates_impl(
    const GateContext& ctx,
    insight::InsightGraph& graph,
    const std::unordered_map<insight::NodeId, std::string>& node_to_jp,
    const std::unordered_map<std::string, insight::NodeId>& fn_entry_nodes,
    const std::vector<WorkspaceBranchRecord>& branches,
    const GraphGateOptions& opts) {
    GraphGateOutcome outcome;
    const size_t n_fns = ctx.fns.size();

    // Precompute per-function variable profiles (mut_borrowed / call_mut_arg / raw_ptr)
    std::vector<FnVarProfile> fn_profiles(n_fns);
    for (size_t i = 0; i < n_fns; ++i) {
        collect_fn_var_profile(*ctx.fns[i].fn, fn_profiles[i]);
    }

    // Pre-index graph function ownership & variable nodes in ONE O(V+E) pass
    std::unordered_map<insight::NodeId, std::pair<std::string, std::string>> node_owner;
    std::unordered_map<std::string, std::unordered_map<std::string, std::vector<insight::NodeId>>>
        fn_var_nodes;

    for (const auto& [nid, node] : graph.nodes()) {
        if (node.category != insight::NodeCategory::Symbol ||
            node.subkind != static_cast<uint32_t>(insight::SymbolKind::Function)) {
            continue;
        }
        const std::string sym_id = node.get_attribute("telos.symbol_id");
        const std::string mod_name = node.get_attribute("telos.module_name");
        if (sym_id.empty()) {
            continue;
        }
        const std::string fkey =
            ctx.qualify_keys ? (mod_name + "::" + sym_id) : sym_id;
        auto& vmap = fn_var_nodes[fkey];
        const std::pair<std::string, std::string> owner{mod_name, sym_id};
        node_owner.emplace(nid, owner);

        for (const auto& e : graph.get_outgoing_edges(nid, insight::EdgeKind::CONTAINS)) {
            const insight::Node* child = graph.get_node(e.target);
            if (child == nullptr) continue;
            node_owner.emplace(e.target, owner);
            if (child->category == insight::NodeCategory::Data &&
                (child->subkind == static_cast<uint32_t>(insight::DataKind::Variable) ||
                 child->subkind == static_cast<uint32_t>(insight::DataKind::Parameter))) {
                const std::string vname =
                    child->get_attribute("var_name").empty() ? child->name
                                                             : child->get_attribute("var_name");
                if (!vname.empty()) {
                    vmap[vname].push_back(e.target);
                }
            } else if (child->category == insight::NodeCategory::Control &&
                       child->subkind == static_cast<uint32_t>(insight::ControlKind::BasicBlock)) {
                for (const auto& bbe :
                     graph.get_outgoing_edges(e.target, insight::EdgeKind::CONTAINS)) {
                    node_owner.emplace(bbe.target, owner);
                }
            }
        }
    }

    // ========================================================================
    // Stage 1 & Stage 2: Insight Deep-Analysis Bundle + VC Feed-Forward
    // ========================================================================
    std::unique_ptr<insight::ContextSensitiveAliasAnalysis> cs_alias_ptr;
    std::unique_ptr<insight::MemorySSA> mem_ssa_ptr;
    std::unique_ptr<insight::SparseValueFlowGraph> svfg_ptr;

    if (opts.enable_insight_deep_analysis) {
        const insight::InterproceduralCFG icfg(graph);

        // 1a. LCPProblem + IDESolver
        {
            insight::LCPProblem lcp(graph, icfg);
            insight::IDESolver<insight::LCPFact, insight::LCPValue> lcp_solver(lcp, icfg);
            lcp_solver.solve();

            for (size_t i = 0; i < n_fns; ++i) {
                const std::string& fkey = ctx.fns[i].key;
                const auto eit = fn_entry_nodes.find(fkey);
                if (eit == fn_entry_nodes.end()) {
                    continue;
                }
                const auto fn_consts = lcp.collect_function_constants(lcp_solver, eit->second);
                const auto& mut_vars = fn_profiles[i].mut_borrowed_or_addr_taken;
                for (const auto& [vname, lval] : fn_consts) {
                    if (lval.kind != insight::LCPValue::Kind::Constant) {
                        continue;
                    }
                    if (mut_vars.contains(vname)) {
                        continue;
                    }
                    outcome.summary.lcp_fn_constants[fkey][vname] = lval.constant_value;
                    ++outcome.summary.lcp_constants_found;
                }
            }

            // Collect per-branch-node constants for O(1) dead-branch pruning in verifier.cpp.
            // Soundness: ONLY expose pure_const_locals (variables with zero transitive dependence
            // on parameters, globals, call results, uninit paths, or mut borrows), preventing
            // Top-lattice leaks (meet(Constant, Top) == Constant) and external-caller over-pruning.
            for (const auto& wb : branches) {
                const insight::NodeId bnode = wb.branch.branch_node;
                if (bnode == 0) continue;
                const auto node_consts = lcp.collect_constants(lcp_solver, bnode);
                if (node_consts.empty()) continue;

                const std::string br_fkey =
                    ctx.qualify_keys ? (wb.module_name + "::" + wb.branch.function_id)
                                     : wb.branch.function_id;
                const auto fit = ctx.fn_idx_by_key.find(br_fkey);
                if (fit == ctx.fn_idx_by_key.end()) continue;
                const auto& pure_locals = fn_profiles[fit->second].pure_const_locals;
                if (pure_locals.empty()) continue;

                std::unordered_map<std::string, size_t> name_counts;
                for (const auto& [vnid, lval] : node_consts) {
                    if (lval.kind != insight::LCPValue::Kind::Constant) continue;
                    const insight::Node* vn = graph.get_node(vnid);
                    if (vn == nullptr || vn->category != insight::NodeCategory::Data) continue;
                    if (vn->subkind != static_cast<uint32_t>(insight::DataKind::Variable)) {
                        continue;
                    }
                    const std::string vname =
                        vn->get_attribute("var_name").empty() ? vn->name
                                                              : vn->get_attribute("var_name");
                    if (!vname.empty() && pure_locals.contains(vname)) {
                        ++name_counts[vname];
                    }
                }

                auto& out_map = outcome.summary.lcp_node_constants[bnode];
                for (const auto& [vnid, lval] : node_consts) {
                    if (lval.kind != insight::LCPValue::Kind::Constant) continue;
                    const insight::Node* vn = graph.get_node(vnid);
                    if (vn == nullptr || vn->category != insight::NodeCategory::Data) continue;
                    if (vn->subkind != static_cast<uint32_t>(insight::DataKind::Variable)) {
                        continue;
                    }
                    const std::string vname =
                        vn->get_attribute("var_name").empty() ? vn->name
                                                              : vn->get_attribute("var_name");
                    if (!pure_locals.contains(vname)) {
                        continue;
                    }
                    out_map["__n" + std::to_string(vnid)] = lval.constant_value;
                    if (!vname.empty() && name_counts[vname] == 1) {
                        out_map[vname] = lval.constant_value;
                    }
                }
            }
        }

        // 1b. ContextSensitiveAliasAnalysis
        cs_alias_ptr = std::make_unique<insight::ContextSensitiveAliasAnalysis>(graph);
        outcome.summary.alias_edges_materialized = cs_alias_ptr->materialize_edges(graph);

        // 1c. MemorySSA
        mem_ssa_ptr = std::make_unique<insight::MemorySSA>(graph, *cs_alias_ptr);
        outcome.summary.memory_ssa_annotations = mem_ssa_ptr->total_annotations();

        // 1d. SparseValueFlowGraph
        svfg_ptr = std::make_unique<insight::SparseValueFlowGraph>(
            graph, *cs_alias_ptr, *mem_ssa_ptr);
        outcome.summary.svfg_edges_materialized = svfg_ptr->materialize_vfg_edges(graph);

        // 1e. ControlDependenceAnalysis
        {
            insight::ControlDependenceAnalysis cdg(graph);
            outcome.summary.cdg_edges_materialized = cdg.materialize_edges(graph);
        }

        // 1f. ProvenanceAnalyzer on every DataKind::AllocationSite node
        {
            insight::ProvenanceAnalyzer prov;
            for (const auto& [nid, node] : graph.nodes()) {
                if (node.category != insight::NodeCategory::Data ||
                    node.subkind != static_cast<uint32_t>(insight::DataKind::AllocationSite)) {
                    continue;
                }
                const insight::RAIITypeRecommendation rec = prov.infer_ownership(nid, graph);
                ProvenanceFinding pf;
                if (const auto oit = node_owner.find(nid); oit != node_owner.end()) {
                    pf.module_name = oit->second.first;
                    pf.fn_id = oit->second.second;
                }
                pf.alloc_kind = node.get_attribute("alloc_kind");
                if (const auto jpit = node_to_jp.find(nid); jpit != node_to_jp.end()) {
                    pf.json_path = jpit->second;
                }
                pf.recommended_type = rec.recommended_type;
                pf.escapes_scope = rec.escapes_scope;
                pf.has_shared_ownership = rec.has_shared_ownership;
                pf.is_read_only = rec.is_read_only;
                outcome.summary.provenance_findings.push_back(std::move(pf));
            }
            std::sort(outcome.summary.provenance_findings.begin(),
                      outcome.summary.provenance_findings.end(),
                      [](const ProvenanceFinding& a, const ProvenanceFinding& b) {
                          return std::tie(a.module_name, a.fn_id, a.json_path, a.alloc_kind) <
                                 std::tie(b.module_name, b.fn_id, b.json_path, b.alloc_kind);
                      });
        }

        // 1g. ModRefClusterer + optional max_modref_clusters coupling budget
        {
            insight::ModRefClusterer clusterer;
            const auto clusters = clusterer.cluster_classes(graph);
            outcome.summary.modref_cluster_count = clusters.size();
            if (opts.max_modref_clusters > 0 &&
                outcome.summary.modref_cluster_count > opts.max_modref_clusters) {
                outcome.ok = false;
                outcome.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DomainValidationFailed,
                    "CouplingBudgetExceeded",
                    "$",
                    "ModRef architectural coupling cluster count (" +
                        std::to_string(outcome.summary.modref_cluster_count) +
                        ") exceeds max_modref_clusters budget (" +
                        std::to_string(opts.max_modref_clusters) + ")",
                    "modref_cluster_count <= " + std::to_string(opts.max_modref_clusters),
                    std::to_string(outcome.summary.modref_cluster_count)));
            }
        }

        // Stage 2: Populate vc_non_aliased_locals & vc_ptr_disjoint_vars using CSAlias + SVFG
        for (size_t i = 0; i < n_fns; ++i) {
            const FnVarProfile& prof = fn_profiles[i];
            const std::string& fkey = ctx.fns[i].key;
            const auto vmap_it = fn_var_nodes.find(fkey);
            if (vmap_it == fn_var_nodes.end()) {
                continue;
            }
            const auto& vmap = vmap_it->second;

            if (!prof.call_mut_arg_vars.empty()) {
                std::vector<insight::NodeId> mut_arg_nids;
                for (const auto& mvar : prof.call_mut_arg_vars) {
                    if (const auto nit = vmap.find(mvar); nit != vmap.end()) {
                        mut_arg_nids.insert(
                            mut_arg_nids.end(), nit->second.begin(), nit->second.end());
                    }
                }
                if (!mut_arg_nids.empty()) {
                    auto& non_aliased = outcome.summary.vc_hints.vc_non_aliased_locals[fkey];
                    for (const auto& cand : prof.local_and_param_vars) {
                        if (prof.call_mut_arg_vars.contains(cand) ||
                            prof.raw_ptr_vars.contains(cand)) {
                            continue;
                        }
                        const auto cit = vmap.find(cand);
                        if (cit == vmap.end() || cit->second.empty()) {
                            continue;
                        }
                        bool disjoint = true;
                        for (insight::NodeId cand_nid : cit->second) {
                            for (insight::NodeId arg_nid : mut_arg_nids) {
                                if (cand_nid == arg_nid ||
                                    cs_alias_ptr->alias(cand_nid, arg_nid) !=
                                        insight::AliasResult::NoAlias ||
                                    svfg_ptr->can_flow_to(arg_nid, cand_nid)) {
                                    disjoint = false;
                                    break;
                                }
                            }
                            if (!disjoint) break;
                        }
                        if (disjoint) {
                            non_aliased.insert(cand);
                        }
                    }
                }
            }

            // Per-pointer CSAlias points-to + SVFG disjointness for address-taken variables:
            // For each tracked raw pointer `pvar` with a non-empty CSAlias points-to set,
            // prove which address-taken locals `avar` CANNOT be pointed to by `pvar`.
            if (!prof.tracked_raw_ptr_vars.empty() && !prof.addr_taken_vars.empty()) {
                auto& ptr_map = outcome.summary.vc_hints.vc_ptr_disjoint_vars[fkey];
                for (const auto& pvar : prof.tracked_raw_ptr_vars) {
                    const auto pit = vmap.find(pvar);
                    if (pit == vmap.end() || pit->second.empty()) continue;

                    std::unordered_set<insight::NodeId> pts_bases;
                    bool all_have_pts = true;
                    for (insight::NodeId pnid : pit->second) {
                        const auto pts = cs_alias_ptr->get_points_to_set(pnid);
                        if (pts.empty()) {
                            all_have_pts = false;
                            break;
                        }
                        for (const auto& loc : pts) {
                            pts_bases.insert(loc.base_object);
                        }
                    }
                    if (!all_have_pts || pts_bases.empty()) {
                        continue;
                    }

                    auto& disjoint_set = ptr_map[pvar];
                    for (const auto& avar : prof.addr_taken_vars) {
                        const auto ait = vmap.find(avar);
                        if (ait == vmap.end() || ait->second.empty()) continue;
                        bool disjoint = true;
                        for (insight::NodeId anid : ait->second) {
                            if (pts_bases.contains(anid)) {
                                disjoint = false;
                                break;
                            }
                            for (insight::NodeId pnid : pit->second) {
                                if (pnid == anid ||
                                    cs_alias_ptr->alias(pnid, anid) !=
                                        insight::AliasResult::NoAlias ||
                                    svfg_ptr->can_flow_to(pnid, anid)) {
                                    disjoint = false;
                                    break;
                                }
                            }
                            if (!disjoint) break;
                        }
                        if (disjoint) {
                            disjoint_set.insert(avar);
                        }
                    }
                }
            }
        }
    }

    // ========================================================================
    // Stage 3: Constant-Time & Secret Implicit-Flow CDG Gate
    // ========================================================================
    run_constant_time_stage(
        ctx, graph, cs_alias_ptr.get(), svfg_ptr.get(), fn_profiles, fn_var_nodes, opts,
        outcome.summary, outcome.diagnostics, outcome.ok);

    // ========================================================================
    // Build Unified Function Call Graph (used by Stages 4, 5, and 6)
    // ========================================================================
    std::vector<std::vector<size_t>> call_adj(n_fns);
    std::vector<std::unordered_set<size_t>> call_adj_set(n_fns);
    std::vector<uint32_t> direct_effects(n_fns, EffectBits::Pure);
    std::vector<uint32_t> fn_extern_effects(n_fns, EffectBits::Pure);

    for (size_t i = 0; i < n_fns; ++i) {
        const FnRecord& rec = ctx.fns[i];
        const FuncDecl& fn = *rec.fn;

        auto collect_expr_calls = [&](auto& self_e, const Expr& e, uint32_t d) -> void {
            if (d > kMaxWalkDepth) return;
            if (const auto* c = std::get_if<Expr::Call>(&e.node)) {
                const ResolvedCallee rc = ctx.resolve_callee(rec.mod_idx, c->callee_id);
                if (rc.kind == ResolvedCallee::Kind::LocalFn) {
                    if (call_adj_set[i].insert(rc.fn_rec_idx).second) {
                        call_adj[i].push_back(rc.fn_rec_idx);
                    }
                } else if (rc.kind == ResolvedCallee::Kind::Extern && rc.ext != nullptr) {
                    fn_extern_effects[i] |= rc.ext->effects;
                } else if (rc.kind == ResolvedCallee::Kind::Imported && rc.imp != nullptr) {
                    fn_extern_effects[i] |= rc.imp->effects;
                }
            }
            visit_expr_children(e, [&](const Expr& child) { self_e(self_e, child, d + 1); });
        };

        auto walk_body = [&](auto& self_s, const std::vector<Stmt>& stmts, uint32_t d) -> void {
            if (d > kMaxWalkDepth) return;
            for (const auto& s : stmts) {
                direct_effects[i] |= direct_stmt_own_effects(s);
                visit_stmt_exprs(s, [&](const Expr& e) { collect_expr_calls(collect_expr_calls, e, 0); });
                if (const auto* ifs = std::get_if<Stmt::If>(&s.node)) {
                    self_s(self_s, ifs->then_body, d + 1);
                    self_s(self_s, ifs->else_body, d + 1);
                } else if (const auto* ws = std::get_if<Stmt::While>(&s.node)) {
                    self_s(self_s, ws->body, d + 1);
                } else if (const auto* ms = std::get_if<Stmt::Match>(&s.node)) {
                    for (const auto& arm : ms->arms) self_s(self_s, arm.body, d + 1);
                } else if (const auto* wl = std::get_if<Stmt::WithLock>(&s.node)) {
                    self_s(self_s, wl->body, d + 1);
                } else if (const auto* wr = std::get_if<Stmt::WithReadLock>(&s.node)) {
                    self_s(self_s, wr->body, d + 1);
                } else if (const auto* ww = std::get_if<Stmt::WithWriteLock>(&s.node)) {
                    self_s(self_s, ww->body, d + 1);
                }
            }
        };

        walk_body(walk_body, fn.body, 0);
        // Include declared effects of the function itself (for stub helpers in transitive effect closure)
        direct_effects[i] |= fn_extern_effects[i] | fn.effects;
    }

    // ========================================================================
    // Stage 4: Mutual Recursion SCC Gate (Tarjan's SCC)
    // ========================================================================
    std::vector<int> tj_index(n_fns, -1);
    std::vector<int> tj_lowlink(n_fns, -1);
    std::vector<bool> tj_on_stack(n_fns, false);
    std::vector<size_t> tj_stack;
    std::vector<int> scc_of(n_fns, -1);
    std::vector<std::vector<size_t>> sccs;
    int tj_next = 0;

    auto strongconnect = [&](auto& self, size_t v) -> void {
        tj_index[v] = tj_next;
        tj_lowlink[v] = tj_next;
        ++tj_next;
        tj_stack.push_back(v);
        tj_on_stack[v] = true;

        for (size_t w : call_adj[v]) {
            if (tj_index[w] == -1) {
                self(self, w);
                tj_lowlink[v] = std::min(tj_lowlink[v], tj_lowlink[w]);
            } else if (tj_on_stack[w]) {
                tj_lowlink[v] = std::min(tj_lowlink[v], tj_index[w]);
            }
        }

        if (tj_lowlink[v] == tj_index[v]) {
            const int cid = static_cast<int>(sccs.size());
            std::vector<size_t> members;
            while (true) {
                const size_t w = tj_stack.back();
                tj_stack.pop_back();
                tj_on_stack[w] = false;
                scc_of[w] = cid;
                members.push_back(w);
                if (w == v) break;
            }
            std::sort(members.begin(), members.end());
            sccs.push_back(std::move(members));
        }
    };

    for (size_t i = 0; i < n_fns; ++i) {
        if (tj_index[i] == -1) {
            strongconnect(strongconnect, i);
        }
    }

    auto build_cycle_path = [&](const std::vector<size_t>& members, size_t start) -> std::string {
        const std::unordered_set<size_t> member_set(members.begin(), members.end());
        // BFS from start's neighbors in member_set back to start
        std::queue<size_t> q;
        std::unordered_map<size_t, size_t> prev;
        std::unordered_set<size_t> seen;
        for (size_t nxt : call_adj[start]) {
            if (member_set.contains(nxt) && seen.insert(nxt).second) {
                prev[nxt] = start;
                q.push(nxt);
            }
        }
        bool found = false;
        while (!q.empty()) {
            const size_t u = q.front();
            q.pop();
            if (u == start) {
                found = true;
                break;
            }
            for (size_t nxt : call_adj[u]) {
                if (member_set.contains(nxt) && seen.insert(nxt).second) {
                    prev[nxt] = u;
                    q.push(nxt);
                }
            }
        }
        if (!found) {
            std::string s;
            for (size_t k = 0; k < members.size(); ++k) {
                if (k > 0) s += " -> ";
                s += ctx.fns[members[k]].key;
            }
            s += " -> " + ctx.fns[members.front()].key;
            return s;
        }
        std::vector<size_t> chain = {start};
        size_t cur = prev[start];
        while (cur != start) {
            chain.push_back(cur);
            cur = prev[cur];
        }
        chain.push_back(start);
        std::reverse(chain.begin(), chain.end());
        std::string out;
        for (size_t k = 0; k < chain.size(); ++k) {
            if (k > 0) out += " -> ";
            out += ctx.fns[chain[k]].key;
        }
        return out;
    };

    for (const auto& members : sccs) {
        if (members.size() < 2) {
            continue;
        }
        ++outcome.summary.mutual_recursion_sccs;
        std::vector<size_t> missing_dec;
        for (size_t u : members) {
            if (!ctx.fns[u].fn->decreases_expr.has_value()) {
                missing_dec.push_back(u);
            }
        }
        if (!missing_dec.empty()) {
            const std::string cycle = build_cycle_path(members, missing_dec.front());
            if (opts.strict_mutual_recursion) {
                outcome.ok = false;
                for (size_t u : missing_dec) {
                    outcome.diagnostics.push_back(make_diag(
                        SynthStage::Validate,
                        ErrorCode::DomainValidationFailed,
                        "MutualRecursionNoTermination",
                        ctx.fns[u].json_path,
                        "Function '" + ctx.fns[u].fn->name +
                            "' participates in mutual recursion cycle (" + cycle +
                            ") without a 'decreases' termination measure",
                        "every function in mutual recursion SCC declares a decreasing 'decreases' expression",
                        cycle));
                }
            }
        } else {
            // All members declare decreases_expr -> feed peer map into TelosVcProver!
            // Store ONLY canonical ctx.fns[v].key (qualified in workspace mode, bare in module mode)
            // to prevent cross-module local fn:id collisions.
            for (size_t u : members) {
                auto& peer_map = outcome.summary.vc_hints.mutual_recursion_peers[ctx.fns[u].key];
                for (size_t v : members) {
                    peer_map[ctx.fns[v].key] = ctx.fns[v].fn;
                }
            }
        }
    }

    // ========================================================================
    // Transitive Effect Closure & Transitive Lock-Set Closure (Stages 5 & 6)
    // ========================================================================
    std::vector<uint32_t> transitive_effects = direct_effects;
    {
        bool changed = true;
        while (changed) {
            changed = false;
            for (size_t u = 0; u < n_fns; ++u) {
                for (size_t v : call_adj[u]) {
                    const uint32_t before = transitive_effects[u];
                    transitive_effects[u] |= transitive_effects[v];
                    if (transitive_effects[u] != before) {
                        changed = true;
                    }
                }
            }
        }
    }

    // Mode mask for acquired locks: bit 0 = read_only (RwLock read), bit 1 = exclusive (Mutex or RwLock write)
    constexpr uint8_t kLockModeRead = 1u;
    constexpr uint8_t kLockModeExclusive = 2u;

    std::vector<std::unordered_map<std::string, uint8_t>> transitive_global_locks(n_fns);
    // fn_idx -> param_idx -> field_suffix ("" or ".m" or ".a.m") -> mode mask
    std::vector<std::unordered_map<size_t, std::unordered_map<std::string, uint8_t>>>
        transitive_param_locks(n_fns);
    struct ParamForwardEdge {
        size_t callee_idx = 0;
        size_t callee_param = 0;
        size_t caller_param = 0;
        std::string arg_suffix;
    };
    std::vector<std::vector<ParamForwardEdge>> param_forward_edges(n_fns);

    for (size_t i = 0; i < n_fns; ++i) {
        const FnRecord& rec = ctx.fns[i];
        const FuncDecl& fn = *rec.fn;
        std::unordered_map<std::string, size_t> param_index_by_name;
        for (size_t p = 0; p < fn.params.size(); ++p) {
            param_index_by_name.emplace(fn.params[p].name, p);
        }

        auto split_root_suffix = [](const std::string& key) -> std::pair<std::string, std::string> {
            const size_t dot = key.find('.');
            if (dot == std::string::npos) {
                return {key, std::string{}};
            }
            return {key.substr(0, dot), key.substr(dot)};
        };

        auto collect_param_fwds_expr = [&](auto& self_e, const Expr& e, uint32_t d) -> void {
            if (d > kMaxWalkDepth) return;
            if (const auto* call = std::get_if<Expr::Call>(&e.node)) {
                const ResolvedCallee rc = ctx.resolve_callee(rec.mod_idx, call->callee_id);
                if (rc.kind == ResolvedCallee::Kind::LocalFn) {
                    for (size_t a = 0; a < call->args.size(); ++a) {
                        const std::string arg_raw = canonical_lock_target_key(call->args[a]);
                        if (arg_raw.empty()) continue;
                        const auto [root, suffix] = split_root_suffix(arg_raw);
                        if (const auto pit = param_index_by_name.find(root);
                            pit != param_index_by_name.end()) {
                            param_forward_edges[i].push_back(
                                ParamForwardEdge{rc.fn_rec_idx, a, pit->second, suffix});
                        }
                    }
                }
            }
            visit_expr_children(e, [&](const Expr& child) { self_e(self_e, child, d + 1); });
        };

        auto collect_locks = [&](auto& self_s, const std::vector<Stmt>& stmts, uint32_t d) -> void {
            if (d > kMaxWalkDepth) return;
            for (const auto& s : stmts) {
                visit_stmt_exprs(s, [&](const Expr& e) {
                    collect_param_fwds_expr(collect_param_fwds_expr, e, 0);
                });
                std::visit(
                    [&](const auto& node) {
                        using T = std::decay_t<decltype(node)>;
                        if constexpr (std::is_same_v<T, Stmt::WithLock> ||
                                      std::is_same_v<T, Stmt::WithReadLock> ||
                                      std::is_same_v<T, Stmt::WithWriteLock>) {
                            const uint8_t mode =
                                std::is_same_v<T, Stmt::WithReadLock> ? kLockModeRead
                                                                      : kLockModeExclusive;
                            const Expr& lexpr = [&]() -> const Expr& {
                                if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                                    return node.mutex_expr;
                                } else {
                                    return node.rwlock_expr;
                                }
                            }();
                            const std::string raw = canonical_lock_target_key(lexpr);
                            const std::string gkey = ctx.canonical_global_lock_key(rec.mod_idx, raw);
                            if (!gkey.empty()) {
                                transitive_global_locks[i][gkey] |= mode;
                            }
                            if (!raw.empty()) {
                                const auto [root, suffix] = split_root_suffix(raw);
                                if (const auto pit = param_index_by_name.find(root);
                                    pit != param_index_by_name.end()) {
                                    transitive_param_locks[i][pit->second][suffix] |= mode;
                                }
                            }
                            self_s(self_s, node.body, d + 1);
                        } else if constexpr (std::is_same_v<T, Stmt::If>) {
                            self_s(self_s, node.then_body, d + 1);
                            self_s(self_s, node.else_body, d + 1);
                        } else if constexpr (std::is_same_v<T, Stmt::While>) {
                            self_s(self_s, node.body, d + 1);
                        } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                            for (const auto& arm : node.arms) self_s(self_s, arm.body, d + 1);
                        }
                    },
                    s.node);
            }
        };
        collect_locks(collect_locks, fn.body, 0);
    }

    // Propagate global locks AND multi-hop parameter locks transitively across call graph
    {
        bool changed = true;
        for (size_t iter = 0; changed && iter < 32; ++iter) {
            changed = false;
            for (size_t u = 0; u < n_fns; ++u) {
                for (size_t v : call_adj[u]) {
                    for (const auto& [gkey, mode] : transitive_global_locks[v]) {
                        const uint8_t before = transitive_global_locks[u][gkey];
                        const uint8_t after = static_cast<uint8_t>(before | mode);
                        if (after != before) {
                            transitive_global_locks[u][gkey] = after;
                            changed = true;
                        }
                    }
                }
                for (const auto& fwd : param_forward_edges[u]) {
                    const auto cit = transitive_param_locks[fwd.callee_idx].find(fwd.callee_param);
                    if (cit == transitive_param_locks[fwd.callee_idx].end()) continue;
                    for (const auto& [csuf, mode] : cit->second) {
                        const std::string combined = fwd.arg_suffix + csuf;
                        if (combined.size() > 256) continue;
                        const uint8_t before =
                            transitive_param_locks[u][fwd.caller_param][combined];
                        const uint8_t after = static_cast<uint8_t>(before | mode);
                        if (after != before) {
                            transitive_param_locks[u][fwd.caller_param][combined] = after;
                            changed = true;
                        }
                    }
                }
            }
        }
    }

    // Helper: find shortest call chain from start_fn to an effect bit for clear diagnostics
    auto explain_effect_chain = [&](size_t start_fn, uint32_t eff_bit) -> std::string {
        std::queue<size_t> q;
        std::unordered_map<size_t, size_t> prev;
        std::unordered_set<size_t> seen = {start_fn};
        q.push(start_fn);
        size_t found_fn = start_fn;
        while (!q.empty()) {
            const size_t u = q.front();
            q.pop();
            if ((direct_effects[u] & eff_bit) != 0) {
                found_fn = u;
                break;
            }
            for (size_t v : call_adj[u]) {
                if (seen.insert(v).second) {
                    prev[v] = u;
                    q.push(v);
                }
            }
        }
        std::vector<size_t> chain;
        size_t cur = found_fn;
        chain.push_back(cur);
        while (cur != start_fn && prev.contains(cur)) {
            cur = prev[cur];
            chain.push_back(cur);
        }
        std::reverse(chain.begin(), chain.end());
        std::string s;
        for (size_t k = 0; k < chain.size(); ++k) {
            if (k > 0) s += " -> ";
            s += ctx.fns[chain[k]].key;
        }
        return s;
    };

    // ========================================================================
    // Stage 5: Lock-Hold Hazard Gate
    // ========================================================================
    struct HeldLock {
        std::string raw_key;
        std::string global_key;
        std::string root_var;
        uint8_t mode = kLockModeExclusive;
    };

    for (size_t i = 0; i < n_fns; ++i) {
        const FnRecord& rec = ctx.fns[i];
        const FuncDecl& fn = *rec.fn;
        std::vector<HeldLock> held;

        auto record_lock_hazard = [&](const std::string& spath,
                                      const std::string& kind,
                                      const std::string& detail,
                                      bool enforce) {
            ++outcome.summary.lock_hazards;
            outcome.summary.lock_hazard_findings.push_back(
                LockHazardInfo{rec.mod->module_name, fn.id, spath, kind, detail});
            if (enforce) {
                outcome.ok = false;
                outcome.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DomainValidationFailed,
                    "LockHoldHazard",
                    spath,
                    detail,
                    "no self-deadlock or prohibited side effect while holding lock",
                    kind));
            }
        };

        auto check_lock_expr = [&](auto& self_e, const Expr& e, const std::string& spath,
                                   uint32_t d) -> void {
            if (d > kMaxWalkDepth) return;
            if (!held.empty()) {
                std::visit(
                    [&](const auto& node) {
                        using T = std::decay_t<decltype(node)>;
                        if constexpr (std::is_same_v<T, Expr::Spawn> ||
                                      std::is_same_v<T, Expr::Join>) {
                            record_lock_hazard(
                                spath,
                                "thread",
                                "Thread operation ('" +
                                    std::string(std::is_same_v<T, Expr::Spawn> ? "spawn" : "join") +
                                    "') executed while holding lock '" + held.back().raw_key +
                                    "' in '" + fn.name + "'",
                                opts.strict_lock_blocking);
                        } else if constexpr (std::is_same_v<T, Expr::ClockMonotonicNs> ||
                                             std::is_same_v<T, Expr::ClockRealtimeNs> ||
                                             std::is_same_v<T, Expr::OsErrnoGet>) {
                            record_lock_hazard(
                                spath,
                                "io",
                                "I/O operation executed while holding lock '" +
                                    held.back().raw_key + "' in '" + fn.name + "'",
                                opts.strict_lock_blocking);
                        } else if constexpr (std::is_same_v<T, Expr::BoxNew> ||
                                             std::is_same_v<T, Expr::BufAlloc> ||
                                             std::is_same_v<T, Expr::ArenaCreate> ||
                                             std::is_same_v<T, Expr::ArenaAlloc> ||
                                             std::is_same_v<T, Expr::VecNew> ||
                                             std::is_same_v<T, Expr::VecPush> ||
                                             std::is_same_v<T, Expr::VecReserve> ||
                                             std::is_same_v<T, Expr::VecExtendSlice> ||
                                             std::is_same_v<T, Expr::ArcNew> ||
                                             std::is_same_v<T, Expr::ArcNewWithDrop> ||
                                             std::is_same_v<T, Expr::AlignedAllocBytes>) {
                            if (opts.strict_lock_alloc) {
                                record_lock_hazard(
                                    spath,
                                    "alloc",
                                    "Heap allocation executed while holding lock '" +
                                        held.back().raw_key + "' in '" + fn.name + "'",
                                    true);
                            }
                        } else if constexpr (std::is_same_v<T, Expr::Call>) {
                            const ResolvedCallee rc =
                                ctx.resolve_callee(rec.mod_idx, node.callee_id);
                            uint32_t callee_eff = EffectBits::Pure;
                            std::string callee_label = node.callee_id;
                            if (rc.kind == ResolvedCallee::Kind::LocalFn) {
                                callee_eff = transitive_effects[rc.fn_rec_idx];
                                callee_label = ctx.fns[rc.fn_rec_idx].key;

                                // Check transitive same-lock self-deadlock on global locks
                                const auto& callee_glocks =
                                    transitive_global_locks[rc.fn_rec_idx];
                                for (const auto& h : held) {
                                    if (!h.global_key.empty()) {
                                        if (const auto git = callee_glocks.find(h.global_key);
                                            git != callee_glocks.end()) {
                                            const bool conflict =
                                                ((h.mode & kLockModeExclusive) != 0) ||
                                                ((git->second & kLockModeExclusive) != 0);
                                            if (conflict) {
                                                record_lock_hazard(
                                                    spath,
                                                    "self_deadlock",
                                                    "Re-acquiring non-reentrant lock '" +
                                                        h.raw_key + "' transitively via call to '" +
                                                        callee_label + "' while already held in '" +
                                                        fn.name + "'",
                                                    opts.strict_lock_hazards);
                                            }
                                        }
                                    }
                                }
                                // Check transitive same-lock self-deadlock via passed lock parameter (multi-hop + .field)
                                const auto& callee_plocks = transitive_param_locks[rc.fn_rec_idx];
                                for (size_t a = 0; a < node.args.size(); ++a) {
                                    const auto pit = callee_plocks.find(a);
                                    if (pit == callee_plocks.end()) continue;
                                    const std::string arg_raw =
                                        canonical_lock_target_key(node.args[a]);
                                    if (arg_raw.empty()) continue;
                                    for (const auto& [csuf, pmode] : pit->second) {
                                        const std::string full_raw = arg_raw + csuf;
                                        const std::string full_gkey =
                                            ctx.canonical_global_lock_key(rec.mod_idx, full_raw);
                                        for (const auto& h : held) {
                                            const bool same =
                                                (h.raw_key == full_raw) ||
                                                (!full_gkey.empty() && h.global_key == full_gkey);
                                            if (same) {
                                                const bool conflict =
                                                    ((h.mode & kLockModeExclusive) != 0) ||
                                                    ((pmode & kLockModeExclusive) != 0);
                                                if (conflict) {
                                                    record_lock_hazard(
                                                        spath,
                                                        "self_deadlock",
                                                        "Re-acquiring non-reentrant lock '" +
                                                            h.raw_key + "' via callee '" +
                                                            callee_label + "' parameter " +
                                                            std::to_string(a) +
                                                            " while already held in '" + fn.name +
                                                            "'",
                                                        opts.strict_lock_hazards);
                                                }
                                            }
                                        }
                                    }
                                }
                            } else if (rc.kind == ResolvedCallee::Kind::Extern &&
                                       rc.ext != nullptr) {
                                callee_eff = rc.ext->effects;
                            } else if (rc.kind == ResolvedCallee::Kind::Imported &&
                                       rc.imp != nullptr) {
                                callee_eff = rc.imp->effects;
                            }

                            auto check_blocking_eff = [&](uint32_t bit, const char* kind_name) {
                                if ((callee_eff & bit) == 0) return;
                                const std::string chain =
                                    (rc.kind == ResolvedCallee::Kind::LocalFn)
                                        ? (rec.key + " -> " +
                                           explain_effect_chain(rc.fn_rec_idx, bit))
                                        : (rec.key + " -> " + callee_label);
                                record_lock_hazard(
                                    spath,
                                    kind_name,
                                    "Blocking/external effect '" + std::string(kind_name) +
                                        "' called while holding lock '" + held.back().raw_key +
                                        "' (call chain: " + chain + ")",
                                    opts.strict_lock_blocking);
                            };
                            check_blocking_eff(EffectBits::Io, "io");
                            check_blocking_eff(EffectBits::Ffi, "ffi");
                            check_blocking_eff(EffectBits::Thread, "thread");
                            if (opts.strict_lock_alloc && (callee_eff & EffectBits::Alloc) != 0) {
                                const std::string chain =
                                    (rc.kind == ResolvedCallee::Kind::LocalFn)
                                        ? (rec.key + " -> " +
                                           explain_effect_chain(rc.fn_rec_idx, EffectBits::Alloc))
                                        : (rec.key + " -> " + callee_label);
                                record_lock_hazard(
                                    spath,
                                    "alloc",
                                    "Allocation effect called while holding lock '" +
                                        held.back().raw_key + "' (call chain: " + chain + ")",
                                    true);
                            }
                        }
                    },
                    e.node);
            }
            visit_expr_children(e, [&](const Expr& child) { self_e(self_e, child, spath, d + 1); });
        };

        auto check_lock_stmts = [&](auto& self_s, const std::vector<Stmt>& stmts,
                                    const std::string& base_path, uint32_t d) -> void {
            if (d > kMaxWalkDepth) return;
            for (size_t si = 0; si < stmts.size(); ++si) {
                const std::string spath = base_path + "[" + std::to_string(si) + "]";
                visit_stmt_exprs(stmts[si],
                                 [&](const Expr& e) { check_lock_expr(check_lock_expr, e, spath, 0); });
                std::visit(
                    [&](const auto& node) {
                        using T = std::decay_t<decltype(node)>;
                        if constexpr (std::is_same_v<T, Stmt::WithLock> ||
                                      std::is_same_v<T, Stmt::WithReadLock> ||
                                      std::is_same_v<T, Stmt::WithWriteLock>) {
                            const uint8_t mode =
                                std::is_same_v<T, Stmt::WithReadLock> ? kLockModeRead
                                                                      : kLockModeExclusive;
                            const Expr& lexpr = [&]() -> const Expr& {
                                if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                                    return node.mutex_expr;
                                } else {
                                    return node.rwlock_expr;
                                }
                            }();
                            const std::string raw = canonical_lock_target_key(lexpr);
                            const std::string gkey = ctx.canonical_global_lock_key(rec.mod_idx, raw);
                            const std::string rvar = root_var_of_expr(lexpr);

                            // Check direct nested same-lock re-acquisition
                            if (!raw.empty() || !gkey.empty()) {
                                for (const auto& h : held) {
                                    const bool same =
                                        (!gkey.empty() && h.global_key == gkey) ||
                                        (!raw.empty() && h.raw_key == raw);
                                    const bool conflict =
                                        ((h.mode & kLockModeExclusive) != 0) ||
                                        ((mode & kLockModeExclusive) != 0);
                                    if (same && conflict) {
                                        record_lock_hazard(
                                            spath,
                                            "self_deadlock",
                                            "Re-acquiring non-reentrant lock '" + raw +
                                                "' while already held in '" + fn.name + "'",
                                            opts.strict_lock_hazards);
                                        break;
                                    }
                                }
                            }

                            held.push_back(HeldLock{raw, gkey, rvar, mode});
                            self_s(self_s, node.body, spath + ".body", d + 1);
                            held.pop_back();
                        } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                            if (!held.empty()) {
                                record_lock_hazard(
                                    spath,
                                    "io",
                                    "os_errno_set executed while holding lock '" +
                                        held.back().raw_key + "' in '" + fn.name + "'",
                                    opts.strict_lock_blocking);
                            }
                        } else if constexpr (std::is_same_v<T, Stmt::ThreadYield> ||
                                             std::is_same_v<T, Stmt::ThreadSleepNs>) {
                            if (!held.empty()) {
                                record_lock_hazard(
                                    spath,
                                    "thread",
                                    "Thread blocking/yield operation executed while holding lock '" +
                                        held.back().raw_key + "' in '" + fn.name + "'",
                                    opts.strict_lock_blocking);
                            }
                        } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                            if (!held.empty() && opts.strict_lock_alloc) {
                                record_lock_hazard(
                                    spath,
                                    "alloc",
                                    "Heap deallocation executed while holding lock '" +
                                        held.back().raw_key + "' in '" + fn.name + "'",
                                    true);
                            }
                        } else if constexpr (std::is_same_v<T, Stmt::If>) {
                            self_s(self_s, node.then_body, spath + ".then_body", d + 1);
                            self_s(self_s, node.else_body, spath + ".else_body", d + 1);
                        } else if constexpr (std::is_same_v<T, Stmt::While>) {
                            self_s(self_s, node.body, spath + ".body", d + 1);
                        } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                            for (size_t ai = 0; ai < node.arms.size(); ++ai) {
                                self_s(self_s, node.arms[ai].body,
                                       spath + ".arms[" + std::to_string(ai) + "].body", d + 1);
                            }
                        }
                    },
                    stmts[si].node);
            }
        };

        check_lock_stmts(check_lock_stmts, fn.body, rec.json_path + ".body", 0);
    }

    // ========================================================================
    // Stage 6: Static Stack-Depth & Hot-Loop Hazard Budgets
    // ========================================================================

    // 6a. Condensed SCC DAG longest call-chain depth
    {
        const size_t num_sccs = sccs.size();
        std::vector<std::vector<size_t>> dag_adj(num_sccs);
        std::vector<std::unordered_set<size_t>> dag_seen(num_sccs);
        for (size_t u = 0; u < n_fns; ++u) {
            const size_t cu = static_cast<size_t>(scc_of[u]);
            for (size_t v : call_adj[u]) {
                const size_t cv = static_cast<size_t>(scc_of[v]);
                if (cu != cv && dag_seen[cu].insert(cv).second) {
                    dag_adj[cu].push_back(cv);
                }
            }
        }
        std::vector<size_t> memo(num_sccs, 0);
        auto compute_depth = [&](auto& self, size_t c) -> size_t {
            if (memo[c] != 0) return memo[c];
            size_t child_max = 0;
            for (size_t nxt : dag_adj[c]) {
                child_max = std::max(child_max, self(self, nxt));
            }
            memo[c] = sccs[c].size() + child_max;
            return memo[c];
        };

        size_t max_depth = 0;
        size_t deepest_fn = 0;
        for (size_t c = 0; c < num_sccs; ++c) {
            const size_t d = compute_depth(compute_depth, c);
            if (d > max_depth) {
                max_depth = d;
                if (!sccs[c].empty()) {
                    deepest_fn = sccs[c].front();
                }
            }
        }
        outcome.summary.max_call_depth = max_depth;
        if (opts.max_stack_depth > 0 && max_depth > opts.max_stack_depth) {
            outcome.ok = false;
            const std::string jp = (deepest_fn < n_fns) ? ctx.fns[deepest_fn].json_path : "$";
            outcome.diagnostics.push_back(make_diag(
                SynthStage::Validate,
                ErrorCode::DomainValidationFailed,
                "StackDepthBudgetExceeded",
                jp,
                "Static call-chain depth (" + std::to_string(max_depth) +
                    ") exceeds configured max_stack_depth budget (" +
                    std::to_string(opts.max_stack_depth) + ")",
                "max_call_depth <= " + std::to_string(opts.max_stack_depth),
                std::to_string(max_depth)));
        }
    }

    // 6b. Hot-Loop Hazards (walk every Stmt::While body for Alloc/Io/Ffi/Lock/Thread)
    for (size_t i = 0; i < n_fns; ++i) {
        const FnRecord& rec = ctx.fns[i];
        const FuncDecl& fn = *rec.fn;

        auto analyze_loop_body = [&](const Stmt::While& w, const std::string& loop_path) {
            std::unordered_map<std::string, std::string> hazards;  // kind -> first detail

            auto note = [&](const std::string& kind, const std::string& detail) {
                hazards.try_emplace(kind, detail);
            };

            auto scan_expr = [&](auto& self_e, const Expr& e, uint32_t d) -> void {
                if (d > kMaxWalkDepth) return;
                const uint32_t de = direct_expr_effects(e, 0);
                if (de & EffectBits::Alloc) note("alloc", "allocation inside while loop");
                if (de & EffectBits::Io) note("io", "I/O operation inside while loop");
                if (de & EffectBits::Lock) note("lock", "synchronization/lock op inside while loop");
                if (de & EffectBits::Thread) note("thread", "thread op inside while loop");

                if (const auto* call = std::get_if<Expr::Call>(&e.node)) {
                    const ResolvedCallee rc = ctx.resolve_callee(rec.mod_idx, call->callee_id);
                    uint32_t ceff = EffectBits::Pure;
                    std::string cname = call->callee_id;
                    if (rc.kind == ResolvedCallee::Kind::LocalFn) {
                        ceff = transitive_effects[rc.fn_rec_idx];
                        cname = ctx.fns[rc.fn_rec_idx].key;
                    } else if (rc.kind == ResolvedCallee::Kind::Extern && rc.ext != nullptr) {
                        ceff = rc.ext->effects;
                    } else if (rc.kind == ResolvedCallee::Kind::Imported && rc.imp != nullptr) {
                        ceff = rc.imp->effects;
                    }
                    if (ceff & EffectBits::Alloc) note("alloc", "calls '" + cname + "' (alloc)");
                    if (ceff & EffectBits::Io) note("io", "calls '" + cname + "' (io)");
                    if (ceff & EffectBits::Ffi) note("ffi", "calls '" + cname + "' (ffi)");
                    if (ceff & EffectBits::Lock) note("lock", "calls '" + cname + "' (lock)");
                    if (ceff & EffectBits::Thread) note("thread", "calls '" + cname + "' (thread)");
                }
                visit_expr_children(e, [&](const Expr& child) { self_e(self_e, child, d + 1); });
            };

            auto scan_stmts = [&](auto& self_s, const std::vector<Stmt>& stmts, uint32_t d) -> void {
                if (d > kMaxWalkDepth) return;
                for (const auto& s : stmts) {
                    const uint32_t se = direct_stmt_own_effects(s);
                    if (se & EffectBits::Alloc) note("alloc", "allocation/free inside while loop");
                    if (se & EffectBits::Io) note("io", "I/O statement inside while loop");
                    if (se & EffectBits::Lock) note("lock", "lock/condvar statement inside while loop");
                    if (se & EffectBits::Thread) note("thread", "thread statement inside while loop");

                    visit_stmt_exprs(s, [&](const Expr& e) { scan_expr(scan_expr, e, 0); });
                    if (const auto* ifs = std::get_if<Stmt::If>(&s.node)) {
                        self_s(self_s, ifs->then_body, d + 1);
                        self_s(self_s, ifs->else_body, d + 1);
                    } else if (const auto* ws = std::get_if<Stmt::While>(&s.node)) {
                        self_s(self_s, ws->body, d + 1);
                    } else if (const auto* ms = std::get_if<Stmt::Match>(&s.node)) {
                        for (const auto& arm : ms->arms) self_s(self_s, arm.body, d + 1);
                    } else if (const auto* wl = std::get_if<Stmt::WithLock>(&s.node)) {
                        self_s(self_s, wl->body, d + 1);
                    } else if (const auto* wr = std::get_if<Stmt::WithReadLock>(&s.node)) {
                        self_s(self_s, wr->body, d + 1);
                    } else if (const auto* ww = std::get_if<Stmt::WithWriteLock>(&s.node)) {
                        self_s(self_s, ww->body, d + 1);
                    }
                }
            };

            scan_expr(scan_expr, w.cond, 0);
            scan_stmts(scan_stmts, w.body, 0);

            // Deterministic ordering of hazard kinds
            static constexpr const char* kOrder[] = {"alloc", "io", "ffi", "lock", "thread"};
            for (const char* kind : kOrder) {
                const auto hit = hazards.find(kind);
                if (hit == hazards.end()) continue;
                ++outcome.summary.hot_loop_hazards;
                outcome.summary.hot_loop_findings.push_back(
                    HotLoopHazardInfo{rec.mod->module_name, fn.id, loop_path, kind, hit->second});
                if (opts.strict_hot_loop_hazards) {
                    outcome.ok = false;
                    outcome.diagnostics.push_back(make_diag(
                        SynthStage::Validate,
                        ErrorCode::DomainValidationFailed,
                        "HotLoopHazard",
                        loop_path,
                        "Hot loop in '" + fn.name + "' performs '" + std::string(kind) +
                            "' hazard (" + hit->second + ")",
                        "loop body free of alloc/io/ffi/lock/thread hazards",
                        kind));
                }
            }
        };

        auto find_loops = [&](auto& self_s, const std::vector<Stmt>& stmts,
                              const std::string& base_path, uint32_t d) -> void {
            if (d > kMaxWalkDepth) return;
            for (size_t si = 0; si < stmts.size(); ++si) {
                const std::string spath = base_path + "[" + std::to_string(si) + "]";
                if (const auto* ws = std::get_if<Stmt::While>(&stmts[si].node)) {
                    analyze_loop_body(*ws, spath);
                    self_s(self_s, ws->body, spath + ".body", d + 1);
                } else if (const auto* ifs = std::get_if<Stmt::If>(&stmts[si].node)) {
                    self_s(self_s, ifs->then_body, spath + ".then_body", d + 1);
                    self_s(self_s, ifs->else_body, spath + ".else_body", d + 1);
                } else if (const auto* ms = std::get_if<Stmt::Match>(&stmts[si].node)) {
                    for (size_t ai = 0; ai < ms->arms.size(); ++ai) {
                        self_s(self_s, ms->arms[ai].body,
                               spath + ".arms[" + std::to_string(ai) + "].body", d + 1);
                    }
                } else if (const auto* wl = std::get_if<Stmt::WithLock>(&stmts[si].node)) {
                    self_s(self_s, wl->body, spath + ".body", d + 1);
                } else if (const auto* wr = std::get_if<Stmt::WithReadLock>(&stmts[si].node)) {
                    self_s(self_s, wr->body, spath + ".body", d + 1);
                } else if (const auto* ww = std::get_if<Stmt::WithWriteLock>(&stmts[si].node)) {
                    self_s(self_s, ww->body, spath + ".body", d + 1);
                }
            }
        };

        find_loops(find_loops, fn.body, rec.json_path + ".body", 0);
    }

    return outcome;
}

}  // namespace

GraphGateOutcome run_module_graph_gates(
    const TelosModule& mod,
    const ImportedSymbolTable* imports,
    insight::InsightGraph& graph,
    const std::unordered_map<insight::NodeId, std::string>& node_to_jp,
    const std::unordered_map<std::string, insight::NodeId>& fn_entry_nodes,
    const std::vector<BranchRecord>& branches,
    const GraphGateOptions& opts) {
    GateContext ctx;
    ctx.modules.push_back(&mod);
    if (imports != nullptr) {
        ctx.imports_by_mod.emplace(mod.module_name, imports);
    }
    ctx.qualify_keys = false;
    ctx.build_indices();

    std::vector<WorkspaceBranchRecord> ws_branches;
    ws_branches.reserve(branches.size());
    for (const auto& br : branches) {
        ws_branches.push_back(WorkspaceBranchRecord{mod.module_name, br});
    }

    return run_graph_gates_impl(ctx, graph, node_to_jp, fn_entry_nodes, ws_branches, opts);
}

GraphGateOutcome run_workspace_graph_gates(
    const std::vector<TelosModule>& ordered_modules,
    const std::unordered_map<std::string, ImportedSymbolTable>& import_tables,
    insight::InsightGraph& graph,
    const std::unordered_map<insight::NodeId, std::string>& node_to_jp,
    const std::unordered_map<std::string, insight::NodeId>& fn_entry_nodes,
    const std::vector<WorkspaceBranchRecord>& branches,
    const GraphGateOptions& opts) {
    GateContext ctx;
    ctx.modules.reserve(ordered_modules.size());
    for (const auto& m : ordered_modules) {
        ctx.modules.push_back(&m);
        if (const auto it = import_tables.find(m.module_name); it != import_tables.end()) {
            ctx.imports_by_mod.emplace(m.module_name, &it->second);
        }
    }
    ctx.qualify_keys = true;
    ctx.build_indices();

    return run_graph_gates_impl(ctx, graph, node_to_jp, fn_entry_nodes, branches, opts);
}

void materialize_insight_graph_edges(insight::InsightGraph& graph) {
    insight::ContextSensitiveAliasAnalysis cs_alias(graph);
    (void)cs_alias.materialize_edges(graph);
    insight::MemorySSA mem_ssa(graph, cs_alias);
    insight::SparseValueFlowGraph svfg(graph, cs_alias, mem_ssa);
    (void)svfg.materialize_vfg_edges(graph);
    insight::ControlDependenceAnalysis cdg(graph);
    (void)cdg.materialize_edges(graph);
}

}  // namespace telos
