#include "telos/module_index.hpp"

#include "telos/codec.hpp"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace telos {

namespace {

using dendron::ErrorCode;
using dendron::synth::RepairDiagnostic;
using dendron::synth::SynthStage;

constexpr bool is_ident_start(char c) noexcept {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
}

constexpr bool is_ident_continue(char c) noexcept {
    return is_ident_start(c) || (c >= '0' && c <= '9');
}

constexpr bool is_valid_identifier(std::string_view s) noexcept {
    if (s.empty() || !is_ident_start(s[0])) {
        return false;
    }
    for (size_t i = 1; i < s.size(); ++i) {
        if (!is_ident_continue(s[i])) {
            return false;
        }
    }
    return true;
}

std::string sanitize_module_for_symbol(std::string_view module_name) {
    std::string out;
    out.reserve(module_name.size());
    for (unsigned char c : module_name) {
        if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') ||
            (c >= '0' && c <= '9') || c == '_') {
            out.push_back(static_cast<char>(c));
        } else {
            char hex[8];
            std::snprintf(hex, sizeof(hex), "_x%02x_", static_cast<unsigned>(c));
            out.append(hex);
        }
    }
    return out;
}

RepairDiagnostic make_diag(ErrorCode err_code,
                           std::string code,
                           std::string path,
                           std::string message,
                           std::string expected = {},
                           std::string actual = {},
                           std::vector<std::string> candidates = {}) {
    RepairDiagnostic d;
    d.stage = SynthStage::Validate;
    d.error_code = err_code;
    d.code = std::move(code);
    d.json_path = std::move(path);
    d.message = std::move(message);
    d.expected = std::move(expected);
    d.actual = std::move(actual);
    d.candidates = std::move(candidates);
    return d;
}

void collect_type_aliases(const TelosType& t,
                          std::set<std::string>& aliases,
                          uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) {
        return;
    }
    if (t.kind == TypeKind::Struct || t.kind == TypeKind::Enum || t.kind == TypeKind::TypeApp) {
        if (const auto q = split_qualified_name(t.name); q.has_value()) {
            aliases.emplace(q->alias);
        }
    }
    if (t.elem) {
        collect_type_aliases(*t.elem, aliases, depth + 1);
    }
    if (t.err_type) {
        collect_type_aliases(*t.err_type, aliases, depth + 1);
    }
    for (const auto& ta : t.type_args) {
        collect_type_aliases(ta, aliases, depth + 1);
    }
    for (const auto& fp : t.fn_params) {
        collect_type_aliases(fp, aliases, depth + 1);
    }
}

void collect_expr_aliases(const Expr& expr,
                          std::set<std::string>& aliases,
                          uint32_t depth = 0) {
    if (depth > kMaxIrDepth) {
        return;
    }
    auto maybe_record = [&](std::string_view s) {
        if (const auto q = split_qualified_name(s); q.has_value()) {
            aliases.emplace(q->alias);
        }
    };
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Var>) {
                maybe_record(node.name);
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                maybe_record(node.callee_id);
                for (const auto& ta : node.type_args) {
                    collect_type_aliases(ta, aliases);
                }
                for (const auto& a : node.args) {
                    collect_expr_aliases(a, aliases, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                maybe_record(node.callee_id);
                for (const auto& a : node.args) {
                    collect_expr_aliases(a, aliases, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                maybe_record(node.type_name);
                for (const auto& ta : node.type_args) {
                    collect_type_aliases(ta, aliases);
                }
                for (const auto& fv : node.field_values) {
                    collect_expr_aliases(fv, aliases, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                maybe_record(node.enum_name);
                if (node.payload) {
                    collect_expr_aliases(*node.payload, aliases, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                 std::is_same_v<T, Expr::BorrowMut> ||
                                 std::is_same_v<T, Expr::BufAsSlice> ||
                                 std::is_same_v<T, Expr::BufAsMutSlice>) {
                maybe_record(node.var_name);
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (node.operand) collect_expr_aliases(*node.operand, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) collect_expr_aliases(*node.lhs, aliases, depth + 1);
                if (node.rhs) collect_expr_aliases(*node.rhs, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) collect_expr_aliases(*node.base, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                collect_type_aliases(node.ok_type, aliases);
                collect_type_aliases(node.err_type, aliases);
                if (node.value) collect_expr_aliases(*node.value, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) collect_expr_aliases(*node.slice, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) collect_expr_aliases(*node.slice, aliases, depth + 1);
                if (node.index) collect_expr_aliases(*node.index, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                if (node.slice) collect_expr_aliases(*node.slice, aliases, depth + 1);
                if (node.offset) collect_expr_aliases(*node.offset, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice) collect_expr_aliases(*node.slice, aliases, depth + 1);
                if (node.start) collect_expr_aliases(*node.start, aliases, depth + 1);
                if (node.len) collect_expr_aliases(*node.len, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                if (node.operand) collect_expr_aliases(*node.operand, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                collect_type_aliases(node.target_type, aliases);
                if (node.operand) collect_expr_aliases(*node.operand, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                collect_type_aliases(node.elem_type, aliases);
                if (node.value) collect_expr_aliases(*node.value, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                collect_type_aliases(node.elem_type, aliases);
                if (node.len) collect_expr_aliases(*node.len, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                collect_type_aliases(node.elem_type, aliases);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                if (node.cap) collect_expr_aliases(*node.cap, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                collect_type_aliases(node.elem_type, aliases);
                if (node.len) collect_expr_aliases(*node.len, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                 std::is_same_v<T, Expr::ArenaCap>) {
                if (node.arena) collect_expr_aliases(*node.arena, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) collect_expr_aliases(*node.buf, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                collect_type_aliases(node.elem_type, aliases);
                if (node.init) collect_expr_aliases(*node.init, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                if (node.target) collect_expr_aliases(*node.target, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                if (node.target) collect_expr_aliases(*node.target, aliases, depth + 1);
                if (node.delta) collect_expr_aliases(*node.delta, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                if (node.target) collect_expr_aliases(*node.target, aliases, depth + 1);
                if (node.expected) collect_expr_aliases(*node.expected, aliases, depth + 1);
                if (node.desired) collect_expr_aliases(*node.desired, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                maybe_record(node.callee_id);
            } else if constexpr (std::is_same_v<T, Expr::FnPtrNull>) {
                collect_type_aliases(node.fn_ptr_type, aliases);
            } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                if (node.operand) collect_expr_aliases(*node.operand, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                if (node.callee) collect_expr_aliases(*node.callee, aliases, depth + 1);
                for (const auto& a : node.args) collect_expr_aliases(a, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                if (node.condvar) collect_expr_aliases(*node.condvar, aliases, depth + 1);
                if (node.mutex) collect_expr_aliases(*node.mutex, aliases, depth + 1);
                if (node.timeout_ns) collect_expr_aliases(*node.timeout_ns, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                collect_type_aliases(node.elem_type, aliases);
                if (node.init) collect_expr_aliases(*node.init, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                collect_type_aliases(node.elem_type, aliases);
                if (node.value) collect_expr_aliases(*node.value, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcClone> ||
                                 std::is_same_v<T, Expr::ArcDeref> ||
                                 std::is_same_v<T, Expr::ArcStrongCount>) {
                if (node.arc) collect_expr_aliases(*node.arc, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                collect_type_aliases(node.elem_type, aliases);
            } else if constexpr (std::is_same_v<T, Expr::VecLen> || std::is_same_v<T, Expr::VecCap> ||
                                 std::is_same_v<T, Expr::VecPop> || std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice>) {
                if (node.vec) collect_expr_aliases(*node.vec, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                if (node.vec) collect_expr_aliases(*node.vec, aliases, depth + 1);
                if (node.value) collect_expr_aliases(*node.value, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecGet> || std::is_same_v<T, Expr::VecBorrow> ||
                                 std::is_same_v<T, Expr::VecBorrowMut> || std::is_same_v<T, Expr::VecRemove>) {
                if (node.vec) collect_expr_aliases(*node.vec, aliases, depth + 1);
                if (node.index) collect_expr_aliases(*node.index, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                collect_type_aliases(node.elem_type, aliases);
                if (node.value) collect_expr_aliases(*node.value, aliases, depth + 1);
                if (node.drop_fn) collect_expr_aliases(*node.drop_fn, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                if (node.arc) collect_expr_aliases(*node.arc, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> || std::is_same_v<T, Expr::ArcBorrowRaw> ||
                                 std::is_same_v<T, Expr::ArcCloneRaw>) {
                collect_type_aliases(node.elem_type, aliases);
                if (node.raw) collect_expr_aliases(*node.raw, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                if (node.target) collect_expr_aliases(*node.target, aliases, depth + 1);
                if (node.delta) collect_expr_aliases(*node.delta, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                if (node.target) collect_expr_aliases(*node.target, aliases, depth + 1);
                if (node.value) collect_expr_aliases(*node.value, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                if (node.operand) collect_expr_aliases(*node.operand, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> || std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                if (node.ptr) collect_expr_aliases(*node.ptr, aliases, depth + 1);
                if (node.len) collect_expr_aliases(*node.len, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                if (node.slice) collect_expr_aliases(*node.slice, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                if (node.align) collect_expr_aliases(*node.align, aliases, depth + 1);
                if (node.size) collect_expr_aliases(*node.size, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                if (node.operand) collect_expr_aliases(*node.operand, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp> || std::is_same_v<T, Expr::SliceEq>) {
                if (node.a) collect_expr_aliases(*node.a, aliases, depth + 1);
                if (node.b) collect_expr_aliases(*node.b, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                if (node.slice) collect_expr_aliases(*node.slice, aliases, depth + 1);
                if (node.needle) collect_expr_aliases(*node.needle, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                if (node.vec) collect_expr_aliases(*node.vec, aliases, depth + 1);
                if (node.additional) collect_expr_aliases(*node.additional, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                if (node.vec) collect_expr_aliases(*node.vec, aliases, depth + 1);
                if (node.src) collect_expr_aliases(*node.src, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe> || std::is_same_v<T, Expr::SliceLoadU16>) {
                if (node.slice) collect_expr_aliases(*node.slice, aliases, depth + 1);
                if (node.offset) collect_expr_aliases(*node.offset, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                if (node.ptr) collect_expr_aliases(*node.ptr, aliases, depth + 1);
                if (node.byte_offset) collect_expr_aliases(*node.byte_offset, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr> || std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                if (node.ptr) collect_expr_aliases(*node.ptr, aliases, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                collect_type_aliases(node.target_type, aliases);
            }
        },
        expr.node);
}

void collect_stmts_aliases(const std::vector<Stmt>& stmts,
                           std::set<std::string>& aliases,
                           uint32_t depth = 0) {
    if (depth > kMaxIrDepth) {
        return;
    }
    auto maybe_record = [&](std::string_view s) {
        if (const auto q = split_qualified_name(s); q.has_value()) {
            aliases.emplace(q->alias);
        }
    };
    for (const auto& s : stmts) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    collect_type_aliases(node.type, aliases);
                    if (node.init.has_value()) collect_expr_aliases(*node.init, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    maybe_record(node.name);
                    collect_expr_aliases(node.value, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    collect_expr_aliases(node.cond, aliases);
                    collect_stmts_aliases(node.then_body, aliases, depth + 1);
                    collect_stmts_aliases(node.else_body, aliases, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    collect_expr_aliases(node.cond, aliases);
                    for (const auto& inv : node.invariants) collect_expr_aliases(inv, aliases);
                    if (node.decreases.has_value()) collect_expr_aliases(*node.decreases, aliases);
                    collect_stmts_aliases(node.body, aliases, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value.has_value()) collect_expr_aliases(*node.value, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    collect_expr_aliases(node.expr, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    maybe_record(node.var_name);
                    collect_expr_aliases(node.value, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    collect_expr_aliases(node.scrutinee, aliases);
                    for (const auto& arm : node.arms) {
                        collect_stmts_aliases(arm.body, aliases, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    maybe_record(node.var_name);
                    collect_expr_aliases(node.index, aliases);
                    collect_expr_aliases(node.value, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    maybe_record(node.var_name);
                    collect_expr_aliases(node.offset, aliases);
                    collect_expr_aliases(node.value, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::ArenaReset>) {
                    maybe_record(node.var_name);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    collect_expr_aliases(node.dst, aliases);
                    collect_expr_aliases(node.dst_ofs, aliases);
                    collect_expr_aliases(node.src, aliases);
                    collect_expr_aliases(node.src_ofs, aliases);
                    collect_expr_aliases(node.len, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    collect_expr_aliases(node.target, aliases);
                    collect_expr_aliases(node.value, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    collect_expr_aliases(node.mutex_expr, aliases);
                    collect_stmts_aliases(node.body, aliases, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    collect_expr_aliases(node.condvar, aliases);
                    collect_expr_aliases(node.mutex, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                    collect_expr_aliases(node.condvar, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    collect_expr_aliases(node.rwlock_expr, aliases);
                    collect_stmts_aliases(node.body, aliases, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    collect_expr_aliases(node.vec, aliases);
                    collect_expr_aliases(node.index, aliases);
                    collect_expr_aliases(node.value, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    collect_expr_aliases(node.vec, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                    collect_expr_aliases(node.value, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    collect_expr_aliases(node.ptr, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    collect_expr_aliases(node.dst, aliases);
                    collect_expr_aliases(node.value, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    collect_expr_aliases(node.vec, aliases);
                    collect_expr_aliases(node.new_len, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe> || std::is_same_v<T, Stmt::SliceStoreU16>) {
                    maybe_record(node.var_name);
                    collect_expr_aliases(node.offset, aliases);
                    collect_expr_aliases(node.value, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    collect_expr_aliases(node.ns, aliases);
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                     std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    collect_expr_aliases(node.ptr, aliases);
                    collect_expr_aliases(node.value, aliases);
                }
            },
            s.node);
    }
}

std::unordered_map<std::string, std::string> build_import_alias_map(const TelosModule& mod) {
    std::unordered_map<std::string, std::string> out;
    out.reserve(mod.imports.size());
    for (const auto& imp : mod.imports) {
        out.emplace(std::string(imp.effective_alias()), imp.module_name);
    }
    return out;
}

// Iteratively resolve a TelosType in the namespace of `owner_mod` to canonical
// "defining_module::local_name" keys and pull all transitively referenced StructDecls
// and EnumDecls into `table.canonical_structs` / `table.canonical_enums`.
struct CanonicalClosureBuilder {
    struct PendingStruct {
        const TelosModule* mod = nullptr;
        const StructDecl* decl = nullptr;
    };
    struct PendingEnum {
        const TelosModule* mod = nullptr;
        const EnumDecl* decl = nullptr;
    };

    const std::unordered_map<std::string, const TelosModule*>& available_modules;
    ImportedSymbolTable& table;
    std::unordered_set<std::string> pulled_structs;
    std::unordered_set<std::string> pulled_enums;
    std::vector<PendingStruct> pending_structs;
    std::vector<PendingEnum> pending_enums;

    static std::optional<std::string_view> resolve_alias_module_name(
        const TelosModule& owner_mod,
        std::string_view alias) noexcept {
        for (const auto& imp : owner_mod.imports) {
            if (imp.effective_alias() == alias) {
                return std::string_view(imp.module_name);
            }
        }
        return std::nullopt;
    }

    static const StructDecl* find_local_struct(const TelosModule& m, std::string_view name) noexcept {
        for (const auto& s : m.structs) {
            if (s.name == name) return &s;
        }
        return nullptr;
    }

    static const EnumDecl* find_local_enum(const TelosModule& m, std::string_view name) noexcept {
        for (const auto& e : m.enums) {
            if (e.name == name) return &e;
        }
        return nullptr;
    }

    void enqueue_struct(const TelosModule& def_mod, const StructDecl& src) {
        const std::string key = def_mod.module_name + "::" + src.name;
        if (pulled_structs.insert(key).second) {
            pending_structs.push_back(PendingStruct{&def_mod, &src});
        }
    }

    void enqueue_enum(const TelosModule& def_mod, const EnumDecl& src) {
        const std::string key = def_mod.module_name + "::" + src.name;
        if (pulled_enums.insert(key).second) {
            pending_enums.push_back(PendingEnum{&def_mod, &src});
        }
    }

    TelosType canonicalize_type(const TelosType& t,
                                const TelosModule& owner_mod,
                                uint32_t type_depth = 0) {
        if (type_depth > kMaxTypeDepth) {
            return t;
        }
        TelosType out = t;
        if (out.kind == TypeKind::Struct) {
            if (const auto q = split_qualified_name(out.name); q.has_value()) {
                if (const auto target_mod_name = resolve_alias_module_name(owner_mod, q->alias);
                    target_mod_name.has_value()) {
                    const std::string target_name(*target_mod_name);
                    if (const auto it = available_modules.find(target_name);
                        it != available_modules.end() && it->second != nullptr) {
                        if (const StructDecl* sd = find_local_struct(*it->second, q->local);
                            sd != nullptr) {
                            enqueue_struct(*it->second, *sd);
                        }
                    }
                    // Unconditionally rewrite alias -> canonical target module name even if
                    // target_name is absent from available_modules (prevents alias confusion).
                    out.name = target_name + "::" + std::string(q->local);
                }
            } else if (!out.name.empty()) {
                const std::string key = owner_mod.module_name + "::" + out.name;
                if (const StructDecl* sd = find_local_struct(owner_mod, out.name); sd != nullptr) {
                    enqueue_struct(owner_mod, *sd);
                }
                out.name = key;
            }
        } else if (out.kind == TypeKind::Enum) {
            if (const auto q = split_qualified_name(out.name); q.has_value()) {
                if (const auto target_mod_name = resolve_alias_module_name(owner_mod, q->alias);
                    target_mod_name.has_value()) {
                    const std::string target_name(*target_mod_name);
                    if (const auto it = available_modules.find(target_name);
                        it != available_modules.end() && it->second != nullptr) {
                        if (const EnumDecl* ed = find_local_enum(*it->second, q->local);
                            ed != nullptr) {
                            enqueue_enum(*it->second, *ed);
                        }
                    }
                    out.name = target_name + "::" + std::string(q->local);
                }
            } else if (!out.name.empty()) {
                const std::string key = owner_mod.module_name + "::" + out.name;
                if (const EnumDecl* ed = find_local_enum(owner_mod, out.name); ed != nullptr) {
                    enqueue_enum(owner_mod, *ed);
                }
                out.name = key;
            }
        }
        if (out.elem) {
            out.elem = std::make_unique<TelosType>(
                canonicalize_type(*out.elem, owner_mod, type_depth + 1));
        }
        if (out.err_type) {
            out.err_type = std::make_unique<TelosType>(
                canonicalize_type(*out.err_type, owner_mod, type_depth + 1));
        }
        return out;
    }

    void drain() {
        while (!pending_structs.empty() || !pending_enums.empty()) {
            if (!pending_structs.empty()) {
                const PendingStruct item = pending_structs.back();
                pending_structs.pop_back();
                const std::string key = item.mod->module_name + "::" + item.decl->name;
                StructDecl canon = *item.decl;
                for (auto& f : canon.fields) {
                    f.type = canonicalize_type(f.type, *item.mod, 0);
                }
                table.canonical_structs.insert_or_assign(key, std::move(canon));
            } else {
                const PendingEnum item = pending_enums.back();
                pending_enums.pop_back();
                const std::string key = item.mod->module_name + "::" + item.decl->name;
                EnumDecl canon = *item.decl;
                for (auto& v : canon.variants) {
                    if (v.payload.has_value()) {
                        v.payload = canonicalize_type(*v.payload, *item.mod, 0);
                    }
                }
                table.canonical_enums.insert_or_assign(key, std::move(canon));
            }
        }
    }
};

void add_generic_struct_to_view(ImportedModuleView& view,
                                const TelosModule& target,
                                const StructDecl& src,
                                ImportedSymbolTable& table) {
    if (view.generic_struct_index_by_name.contains(src.name)) {
        return;
    }
    ImportedGenericStruct gs;
    gs.owner_module = target.module_name;
    gs.decl = src;
    gs.import_aliases = build_import_alias_map(target);
    const std::string canon_key = target.module_name + "::" + src.name;
    table.canonical_generic_structs.insert_or_assign(canon_key, gs);
    const size_t idx = view.generic_structs.size();
    view.generic_struct_index_by_name.emplace(src.name, idx);
    view.generic_structs.push_back(std::move(gs));
}

void add_generic_func_to_view(ImportedModuleView& view,
                              const TelosModule& target,
                              const FuncDecl& src,
                              ImportedSymbolTable& table) {
    if (view.generic_func_index_by_id.contains(src.id)) {
        return;
    }
    ImportedGenericFunc gf;
    gf.owner_module = target.module_name;
    gf.decl = src;
    gf.import_aliases = build_import_alias_map(target);
    const std::string canon_key = target.module_name + "::" + src.id;
    table.canonical_generic_funcs.insert_or_assign(canon_key, gf);
    const size_t idx = view.generic_funcs.size();
    view.generic_func_index_by_id.emplace(src.id, idx);
    if (!src.name.empty()) {
        view.generic_func_index_by_name.emplace(src.name, idx);
    }
    view.generic_funcs.push_back(std::move(gf));
}

void add_struct_to_view(ImportedModuleView& view,
                        const TelosModule& target,
                        const StructDecl& src,
                        CanonicalClosureBuilder& closure) {
    if (!src.type_params.empty()) {
        add_generic_struct_to_view(view, target, src, closure.table);
        return;
    }
    if (view.struct_index_by_name.contains(src.name)) {
        return;
    }
    closure.enqueue_struct(target, src);
    StructDecl copy = src;
    for (auto& f : copy.fields) {
        f.type = closure.canonicalize_type(f.type, target, 0);
    }
    const size_t idx = view.structs.size();
    view.struct_index_by_name.emplace(copy.name, idx);
    view.structs.push_back(std::move(copy));
}

void add_enum_to_view(ImportedModuleView& view,
                      const TelosModule& target,
                      const EnumDecl& src,
                      CanonicalClosureBuilder& closure) {
    if (view.enum_index_by_name.contains(src.name)) {
        return;
    }
    closure.enqueue_enum(target, src);
    EnumDecl copy = src;
    for (auto& v : copy.variants) {
        if (v.payload.has_value()) {
            v.payload = closure.canonicalize_type(*v.payload, target, 0);
        }
    }
    const size_t idx = view.enums.size();
    view.enum_index_by_name.emplace(copy.name, idx);
    view.enums.push_back(std::move(copy));
}

void add_global_to_view(ImportedModuleView& view,
                        const TelosModule& target,
                        const GlobalDecl& src,
                        CanonicalClosureBuilder& closure) {
    if (view.global_index_by_id.contains(src.id)) {
        return;
    }
    ImportedGlobalView gv;
    gv.id = src.id;
    gv.name = src.name;
    gv.owner_module = target.module_name;
    gv.type = closure.canonicalize_type(src.type, target, 0);
    gv.visibility = src.visibility;
    gv.linkage_name = mangle_module_global_name(target.module_name, src.name);
    const size_t idx = view.globals.size();
    view.global_index_by_id.emplace(gv.id, idx);
    if (!gv.name.empty()) {
        view.global_index_by_name.emplace(gv.name, idx);
    }
    view.globals.push_back(std::move(gv));
}

void add_func_to_view(ImportedModuleView& view,
                      const TelosModule& target,
                      const FuncDecl& src,
                      CanonicalClosureBuilder& closure) {
    if (!src.type_params.empty()) {
        add_generic_func_to_view(view, target, src, closure.table);
        return;
    }
    if (view.func_index_by_id.contains(src.id)) {
        return;
    }
    ImportedFuncView fv;
    fv.id = src.id;
    fv.name = src.name;
    fv.owner_module = target.module_name;
    fv.export_c = src.export_c;
    fv.constant_time = src.constant_time;
    fv.visibility = src.visibility;
    fv.params.reserve(src.params.size());
    for (const auto& p : src.params) {
        ParamDecl qp;
        qp.name = p.name;
        qp.type = closure.canonicalize_type(p.type, target, 0);
        qp.secret = p.secret;
        fv.params.push_back(std::move(qp));
    }
    fv.ret_type = closure.canonicalize_type(src.ret_type, target, 0);
    fv.effects = src.effects;
    fv.requires_exprs = src.requires_exprs;
    fv.ensures_exprs = src.ensures_exprs;
    fv.taint_role = src.taint_role;
    fv.typestate_op = src.typestate_op;
    fv.linkage_name = mangle_module_func_name(target.module_name, src.name, src.export_c);
    const size_t idx = view.functions.size();
    view.func_index_by_id.emplace(fv.id, idx);
    if (!fv.name.empty()) {
        view.func_index_by_name.emplace(fv.name, idx);
    }
    view.functions.push_back(std::move(fv));
}

}  // namespace

// ============================================================================
// ImportedModuleView & ImportedSymbolTable
// ============================================================================

const StructDecl* ImportedModuleView::find_struct(std::string_view name) const noexcept {
    const auto it = struct_index_by_name.find(std::string(name));
    if (it == struct_index_by_name.end() || it->second >= structs.size()) {
        return nullptr;
    }
    return &structs[it->second];
}

const EnumDecl* ImportedModuleView::find_enum(std::string_view name) const noexcept {
    const auto it = enum_index_by_name.find(std::string(name));
    if (it == enum_index_by_name.end() || it->second >= enums.size()) {
        return nullptr;
    }
    return &enums[it->second];
}

const ImportedGlobalView* ImportedModuleView::find_global(std::string_view name_or_id) const noexcept {
    const std::string key(name_or_id);
    if (const auto it = global_index_by_name.find(key);
        it != global_index_by_name.end() && it->second < globals.size()) {
        return &globals[it->second];
    }
    if (const auto it = global_index_by_id.find(key);
        it != global_index_by_id.end() && it->second < globals.size()) {
        return &globals[it->second];
    }
    return nullptr;
}

const ImportedFuncView* ImportedModuleView::find_func(std::string_view id_or_name) const noexcept {
    const std::string key(id_or_name);
    if (const auto it = func_index_by_id.find(key);
        it != func_index_by_id.end() && it->second < functions.size()) {
        return &functions[it->second];
    }
    if (const auto it = func_index_by_name.find(key);
        it != func_index_by_name.end() && it->second < functions.size()) {
        return &functions[it->second];
    }
    return nullptr;
}

const ImportedGenericStruct* ImportedModuleView::find_generic_struct(std::string_view name) const noexcept {
    const auto it = generic_struct_index_by_name.find(std::string(name));
    if (it == generic_struct_index_by_name.end() || it->second >= generic_structs.size()) {
        return nullptr;
    }
    return &generic_structs[it->second];
}

const ImportedGenericFunc* ImportedModuleView::find_generic_func(std::string_view id_or_name) const noexcept {
    const std::string key(id_or_name);
    if (const auto it = generic_func_index_by_id.find(key);
        it != generic_func_index_by_id.end() && it->second < generic_funcs.size()) {
        return &generic_funcs[it->second];
    }
    if (const auto it = generic_func_index_by_name.find(key);
        it != generic_func_index_by_name.end() && it->second < generic_funcs.size()) {
        return &generic_funcs[it->second];
    }
    return nullptr;
}

bool ImportedSymbolTable::has_alias(std::string_view alias) const noexcept {
    return modules_by_alias.contains(std::string(alias));
}

const ImportedModuleView* ImportedSymbolTable::find_module_by_alias(
    std::string_view alias) const noexcept {
    const auto it = modules_by_alias.find(std::string(alias));
    return (it == modules_by_alias.end()) ? nullptr : &it->second;
}

const StructDecl* ImportedSymbolTable::find_struct(std::string_view qualified_name) const noexcept {
    const auto q = split_qualified_name(qualified_name);
    if (!q.has_value()) {
        return nullptr;
    }
    const auto* view = find_module_by_alias(q->alias);
    return view != nullptr ? view->find_struct(q->local) : nullptr;
}

const EnumDecl* ImportedSymbolTable::find_enum(std::string_view qualified_name) const noexcept {
    const auto q = split_qualified_name(qualified_name);
    if (!q.has_value()) {
        return nullptr;
    }
    const auto* view = find_module_by_alias(q->alias);
    return view != nullptr ? view->find_enum(q->local) : nullptr;
}

const ImportedGlobalView* ImportedSymbolTable::find_global(
    std::string_view qualified_name) const noexcept {
    const auto q = split_qualified_name(qualified_name);
    if (!q.has_value()) {
        return nullptr;
    }
    const auto* view = find_module_by_alias(q->alias);
    return view != nullptr ? view->find_global(q->local) : nullptr;
}

const ImportedFuncView* ImportedSymbolTable::find_func(
    std::string_view qualified_name) const noexcept {
    const auto q = split_qualified_name(qualified_name);
    if (!q.has_value()) {
        return nullptr;
    }
    const auto* view = find_module_by_alias(q->alias);
    return view != nullptr ? view->find_func(q->local) : nullptr;
}

const ImportedGenericStruct* ImportedSymbolTable::find_generic_struct(
    std::string_view qualified_name) const noexcept {
    const auto q = split_qualified_name(qualified_name);
    if (!q.has_value()) {
        return nullptr;
    }
    const auto* view = find_module_by_alias(q->alias);
    return view != nullptr ? view->find_generic_struct(q->local) : nullptr;
}

const ImportedGenericFunc* ImportedSymbolTable::find_generic_func(
    std::string_view qualified_name) const noexcept {
    const auto q = split_qualified_name(qualified_name);
    if (!q.has_value()) {
        return nullptr;
    }
    const auto* view = find_module_by_alias(q->alias);
    return view != nullptr ? view->find_generic_func(q->local) : nullptr;
}

std::optional<TelosType> ImportedSymbolTable::resolve_qualified_type(
    std::string_view qualified_name) const {
    if (find_struct(qualified_name) != nullptr) {
        return TelosType::make_struct(std::string(qualified_name));
    }
    if (find_enum(qualified_name) != nullptr) {
        return TelosType::make_enum(std::string(qualified_name));
    }
    return std::nullopt;
}

std::optional<std::string> ImportedSymbolTable::resolve_canonical_type_key(
    std::string_view name,
    std::string_view current_mod_name) const {
    if (name.find("::") != std::string_view::npos) {
        const auto q = split_qualified_name(name);
        if (!q.has_value()) {
            return std::nullopt;
        }
        if (const auto* view = find_module_by_alias(q->alias); view != nullptr) {
            return view->module_name + "::" + std::string(q->local);
        }
        const std::string key(name);
        if (canonical_structs.contains(key) || canonical_enums.contains(key)) {
            return key;
        }
        return std::nullopt;
    }
    if (!current_mod_name.empty() && !name.empty()) {
        return std::string(current_mod_name) + "::" + std::string(name);
    }
    return std::nullopt;
}

const StructDecl* ImportedSymbolTable::resolve_canonical_struct(
    std::string_view name,
    std::string_view current_mod_name) const noexcept {
    try {
        if (const auto q = split_qualified_name(name); q.has_value()) {
            if (const auto* view = find_module_by_alias(q->alias); view != nullptr) {
                const std::string key = view->module_name + "::" + std::string(q->local);
                if (const auto it = canonical_structs.find(key); it != canonical_structs.end()) {
                    return &it->second;
                }
                return view->find_struct(q->local);
            }
            const std::string key(name);
            if (const auto it = canonical_structs.find(key); it != canonical_structs.end()) {
                return &it->second;
            }
            return nullptr;
        }
        if (!current_mod_name.empty() && !name.empty()) {
            const std::string key = std::string(current_mod_name) + "::" + std::string(name);
            if (const auto it = canonical_structs.find(key); it != canonical_structs.end()) {
                return &it->second;
            }
        }
    } catch (...) {
        return nullptr;
    }
    return nullptr;
}

const EnumDecl* ImportedSymbolTable::resolve_canonical_enum(
    std::string_view name,
    std::string_view current_mod_name) const noexcept {
    try {
        if (const auto q = split_qualified_name(name); q.has_value()) {
            if (const auto* view = find_module_by_alias(q->alias); view != nullptr) {
                const std::string key = view->module_name + "::" + std::string(q->local);
                if (const auto it = canonical_enums.find(key); it != canonical_enums.end()) {
                    return &it->second;
                }
                return view->find_enum(q->local);
            }
            const std::string key(name);
            if (const auto it = canonical_enums.find(key); it != canonical_enums.end()) {
                return &it->second;
            }
            return nullptr;
        }
        if (!current_mod_name.empty() && !name.empty()) {
            const std::string key = std::string(current_mod_name) + "::" + std::string(name);
            if (const auto it = canonical_enums.find(key); it != canonical_enums.end()) {
                return &it->second;
            }
        }
    } catch (...) {
        return nullptr;
    }
    return nullptr;
}

// ============================================================================
// Linkage Naming & Content-Addressed Hashing
// ============================================================================

std::string mangle_module_func_name(std::string_view module_name,
                                    std::string_view fn_name,
                                    bool export_c) {
    if (export_c) {
        return std::string(fn_name);
    }
    const std::string san = sanitize_module_for_symbol(module_name);
    std::string out = "__telos_m_";
    out.append(std::to_string(san.size()));
    out.push_back('_');
    out.append(san);
    out.push_back('_');
    out.append(fn_name);
    return out;
}

std::string mangle_module_global_name(std::string_view module_name,
                                      std::string_view global_name) {
    const std::string san = sanitize_module_for_symbol(module_name);
    std::string out = "__telos_g_";
    out.append(std::to_string(san.size()));
    out.push_back('_');
    out.append(san);
    out.push_back('_');
    out.append(global_name);
    return out;
}

std::string compute_module_sha256(const TelosModule& mod) {
    const auto encoded = encode_lite3(mod);
    if (encoded.ok) {
        return dendron::synth::sha256_hex(
            std::span<const uint8_t>(encoded.value.data(), encoded.value.size()));
    }
    const std::string fallback_json = encode_json(mod);
    return dendron::synth::sha256_hex(std::string_view(fallback_json));
}

std::string compute_interface_sha256(const TelosModule& mod) {
    TelosModule iface;
    iface.ir_version = 5;
    iface.module_name = mod.module_name;

    std::set<std::string> referenced_aliases;

    // Private GENERIC structs/functions are included as well: downstream modules specialize them
    // when reached from a public generic template, so edits MUST invalidate dependents.
    for (const auto& s : mod.structs) {
        if (s.visibility == Visibility::Public || !s.type_params.empty()) {
            for (const auto& f : s.fields) {
                collect_type_aliases(f.type, referenced_aliases);
            }
            for (const auto& inv : s.invariants) {
                collect_expr_aliases(inv, referenced_aliases);
            }
            iface.structs.push_back(s);
        }
    }
    std::sort(iface.structs.begin(), iface.structs.end(),
              [](const StructDecl& a, const StructDecl& b) { return a.name < b.name; });

    for (const auto& e : mod.enums) {
        if (e.visibility == Visibility::Public) {
            for (const auto& v : e.variants) {
                if (v.payload.has_value()) {
                    collect_type_aliases(*v.payload, referenced_aliases);
                }
            }
            iface.enums.push_back(e);
        }
    }
    std::sort(iface.enums.begin(), iface.enums.end(),
              [](const EnumDecl& a, const EnumDecl& b) { return a.name < b.name; });

    for (const auto& g : mod.globals) {
        if (g.visibility == Visibility::Public) {
            collect_type_aliases(g.type, referenced_aliases);
            GlobalDecl g_iface;
            g_iface.id = g.id;
            g_iface.name = g.name;
            g_iface.type = g.type;
            g_iface.init = Expr::make_i32(0);  // Exclude initializer body from interface hash
            g_iface.visibility = g.visibility;
            iface.globals.push_back(std::move(g_iface));
        }
    }
    std::sort(iface.globals.begin(), iface.globals.end(),
              [](const GlobalDecl& a, const GlobalDecl& b) { return a.id < b.id; });

    for (const auto& fn : mod.functions) {
        if (fn.visibility == Visibility::Public || !fn.type_params.empty()) {
            for (const auto& p : fn.params) {
                collect_type_aliases(p.type, referenced_aliases);
            }
            collect_type_aliases(fn.ret_type, referenced_aliases);
            for (const auto& req : fn.requires_exprs) {
                collect_expr_aliases(req, referenced_aliases);
            }
            for (const auto& ens : fn.ensures_exprs) {
                collect_expr_aliases(ens, referenced_aliases);
            }
            FuncDecl f_iface;
            f_iface.id = fn.id;
            f_iface.name = fn.name;
            f_iface.export_c = fn.export_c;
            f_iface.constant_time = fn.constant_time;
            f_iface.type_params = fn.type_params;
            f_iface.params = fn.params;
            f_iface.ret_type = fn.ret_type;
            f_iface.effects = fn.effects;
            f_iface.requires_exprs = fn.requires_exprs;
            f_iface.ensures_exprs = fn.ensures_exprs;
            f_iface.taint_role = fn.taint_role;
            f_iface.typestate_op = fn.typestate_op;
            f_iface.visibility = fn.visibility;
            f_iface.visibility_explicit = true;
            // Public (and private, reachable) generic functions are monomorphized by downstream modules, so their
            // template body MUST participate in the interface hash for cache invalidation!
            if (!fn.type_params.empty()) {
                f_iface.body = fn.body;
                collect_stmts_aliases(fn.body, referenced_aliases);
            }
            // Non-generic bodies and origin metadata remain excluded from interface hash.
            iface.functions.push_back(std::move(f_iface));
        }
    }
    std::sort(iface.functions.begin(), iface.functions.end(),
              [](const FuncDecl& a, const FuncDecl& b) { return a.id < b.id; });

    // Include alias -> target module bindings for aliases referenced in public types or contracts.
    for (const auto& imp : mod.imports) {
        const std::string eff_alias(imp.effective_alias());
        if (referenced_aliases.contains(eff_alias)) {
            iface.imports.push_back(ImportDecl{imp.module_name, eff_alias, {}});
        }
    }
    std::sort(iface.imports.begin(), iface.imports.end(),
              [](const ImportDecl& a, const ImportDecl& b) {
                  if (a.alias != b.alias) return a.alias < b.alias;
                  return a.module_name < b.module_name;
              });

    if (uses_v13_features(iface)) {
        iface.ir_version = 13;
    } else if (uses_v12_features(iface)) {
        iface.ir_version = 12;
    } else if (uses_v6_features(iface)) {
        iface.ir_version = 6;
    }
    return compute_module_sha256(iface);
}

// ============================================================================
// Topological Order & Cycle Detection (Iterative 3-Color DFS)
// ============================================================================

TopoSortResult resolve_topological_order(const std::vector<TelosModule>& modules) {
    TopoSortResult res;
    std::unordered_map<std::string, size_t> name_to_idx;
    std::vector<std::string> sorted_names;
    sorted_names.reserve(modules.size());

    for (size_t i = 0; i < modules.size(); ++i) {
        const std::string& mname = modules[i].module_name;
        const std::string mpath = "$.modules[" + std::to_string(i) + "]";
        if (mname.empty()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::MissingRequiredAttr,
                "EmptyModuleName",
                mpath + ".module_name",
                "Workspace module name must not be empty",
                "non-empty module name",
                ""));
            continue;
        }
        if (name_to_idx.contains(mname)) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::DuplicateDefinition,
                "DuplicateModuleName",
                mpath + ".module_name",
                "Duplicate module name '" + mname + "' in workspace",
                "unique module name",
                mname));
            continue;
        }
        name_to_idx.emplace(mname, i);
        sorted_names.push_back(mname);
    }

    std::sort(sorted_names.begin(), sorted_names.end());
    std::vector<std::string_view> module_vocab;
    module_vocab.reserve(sorted_names.size());
    for (const auto& n : sorted_names) {
        module_vocab.emplace_back(n);
    }

    // Build adjacency list: module -> unique sorted imported module names.
    std::unordered_map<std::string, std::vector<std::string>> deps_by_mod;
    for (const auto& mname : sorted_names) {
        const size_t idx = name_to_idx.at(mname);
        const TelosModule& mod = modules[idx];
        std::set<std::string> unique_deps;
        for (size_t j = 0; j < mod.imports.size(); ++j) {
            const std::string& dep = mod.imports[j].module_name;
            const std::string ipath =
                "$.modules[" + std::to_string(idx) + "].imports[" + std::to_string(j) + "].module_name";
            if (!name_to_idx.contains(dep)) {
                res.diagnostics.push_back(make_diag(
                    ErrorCode::UnknownOp,
                    "UnknownImportModule",
                    ipath,
                    "Module '" + mname + "' imports unknown module '" + dep + "'",
                    "declared workspace module",
                    dep,
                    dendron::synth::rank_candidates(dep, module_vocab, 5)));
                continue;
            }
            unique_deps.insert(dep);
        }
        deps_by_mod.emplace(mname, std::vector<std::string>(unique_deps.begin(), unique_deps.end()));
    }

    // Iterative 3-color DFS: 0 = unvisited, 1 = on-stack, 2 = done.
    std::unordered_map<std::string, uint8_t> color;
    std::unordered_set<std::string> reported_cycles;

    struct DfsFrame {
        std::string mod_name;
        size_t next_dep = 0;
    };

    for (const auto& root : sorted_names) {
        if (color[root] != 0) {
            continue;
        }
        std::vector<DfsFrame> stack;
        color[root] = 1;
        stack.push_back(DfsFrame{root, 0});

        while (!stack.empty()) {
            DfsFrame& frame = stack.back();
            const auto& deps = deps_by_mod.at(frame.mod_name);
            if (frame.next_dep >= deps.size()) {
                color[frame.mod_name] = 2;
                res.ordered_module_names.push_back(frame.mod_name);
                res.ordered_indices.push_back(name_to_idx.at(frame.mod_name));
                stack.pop_back();
                continue;
            }
            const std::string& dep = deps[frame.next_dep++];
            const uint8_t c = color[dep];
            if (c == 1) {
                // Reconstruct exact cycle path from first occurrence of `dep` on stack.
                std::string cycle_str;
                bool collecting = false;
                for (const auto& sf : stack) {
                    if (sf.mod_name == dep) {
                        collecting = true;
                    }
                    if (collecting) {
                        if (!cycle_str.empty()) {
                            cycle_str += " -> ";
                        }
                        cycle_str += sf.mod_name;
                    }
                }
                cycle_str += " -> " + dep;
                if (reported_cycles.insert(cycle_str).second) {
                    res.diagnostics.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "CircularModuleImport",
                        "$.modules",
                        "Circular module import detected: " + cycle_str,
                        "acyclic module import graph",
                        cycle_str));
                }
            } else if (c == 0) {
                color[dep] = 1;
                stack.push_back(DfsFrame{dep, 0});
            }
        }
    }

    res.ok = res.diagnostics.empty();
    if (!res.ok) {
        res.ordered_module_names.clear();
        res.ordered_indices.clear();
    }
    return res;
}

// ============================================================================
// Build ImportedSymbolTable
// ============================================================================

ImportBuildResult build_imported_symbol_table(
    const TelosModule& mod,
    const std::unordered_map<std::string, const TelosModule*>& available_modules,
    const std::unordered_map<std::string, const TelosModule*>* template_modules) {
    ImportBuildResult res;

    // Index ALL (public + private) generic templates and the full declaration set of every other
    // available (or template) module so bare / owner-qualified references inside imported generic
    // templates resolve strictly in their owner module's scope. Private templates are only reachable
    // from templates of the same owner module (never via modules_by_alias).
    const auto& tmpl_source = (template_modules != nullptr) ? *template_modules : available_modules;
    for (const auto& [_, mptr] : tmpl_source) {
        if (mptr == nullptr || mptr->module_name == mod.module_name) {
            continue;
        }
        const auto alias_map = build_import_alias_map(*mptr);
        ModuleDeclIndex decls;
        decls.module_name = mptr->module_name;
        decls.import_aliases = alias_map;
        for (const auto& s : mptr->structs) {
            if (!s.type_params.empty()) {
                res.table.canonical_generic_structs.insert_or_assign(
                    mptr->module_name + "::" + s.name,
                    ImportedGenericStruct{mptr->module_name, s, alias_map});
            } else {
                decls.structs.emplace(s.name, s.visibility);
            }
        }
        for (const auto& e : mptr->enums) {
            decls.enums.emplace(e.name, e.visibility);
        }
        for (const auto& g : mptr->globals) {
            decls.globals.emplace(g.id, g.visibility);
            if (!g.name.empty()) {
                decls.globals.emplace(g.name, g.visibility);
            }
        }
        for (const auto& ext : mptr->externs) {
            decls.externs.emplace(ext.id, Visibility::Private);
        }
        for (const auto& fn : mptr->functions) {
            if (!fn.type_params.empty()) {
                res.table.canonical_generic_funcs.insert_or_assign(
                    mptr->module_name + "::" + fn.id,
                    ImportedGenericFunc{mptr->module_name, fn, alias_map});
            } else {
                decls.funcs.emplace(fn.id, fn.visibility);
                if (!fn.name.empty()) {
                    decls.funcs.emplace(fn.name, fn.visibility);
                }
            }
        }
        res.table.module_decls.insert_or_assign(mptr->module_name, std::move(decls));
    }

    std::vector<std::string> avail_names;
    avail_names.reserve(available_modules.size());
    for (const auto& [name, ptr] : available_modules) {
        if (ptr != nullptr) {
            avail_names.push_back(name);
        }
    }
    std::sort(avail_names.begin(), avail_names.end());
    std::vector<std::string_view> avail_vocab;
    avail_vocab.reserve(avail_names.size());
    for (const auto& n : avail_names) {
        avail_vocab.emplace_back(n);
    }

    CanonicalClosureBuilder closure{available_modules, res.table, {}, {}, {}, {}};
    std::unordered_map<std::string, size_t> seen_aliases;

    for (size_t i = 0; i < mod.imports.size(); ++i) {
        const auto& imp = mod.imports[i];
        const std::string ipath = "$.imports[" + std::to_string(i) + "]";

        if (imp.module_name.empty()) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::MissingRequiredAttr,
                "UnknownImportModule",
                ipath + ".module_name",
                "Import module_name must not be empty",
                "declared workspace module",
                ""));
            continue;
        }
        if (imp.module_name == mod.module_name) {
            const std::string cyc = mod.module_name + " -> " + mod.module_name;
            res.diagnostics.push_back(make_diag(
                ErrorCode::DomainValidationFailed,
                "CircularModuleImport",
                ipath + ".module_name",
                "Module '" + mod.module_name + "' cannot import itself: " + cyc,
                "acyclic module import graph",
                cyc));
            continue;
        }

        const auto target_it = available_modules.find(imp.module_name);
        if (target_it == available_modules.end() || target_it->second == nullptr) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::UnknownOp,
                "UnknownImportModule",
                ipath + ".module_name",
                "Unknown imported module '" + imp.module_name + "'",
                "declared workspace module",
                imp.module_name,
                dendron::synth::rank_candidates(imp.module_name, avail_vocab, 5)));
            continue;
        }

        const std::string alias(imp.effective_alias());
        if (!is_valid_identifier(alias)) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::DomainValidationFailed,
                "InvalidIdentifier",
                ipath + (imp.alias.empty() ? ".module_name" : ".alias"),
                "Import alias '" + alias + "' is not a valid identifier",
                "[A-Za-z_][A-Za-z0-9_]*",
                alias));
            continue;
        }
        if (seen_aliases.contains(alias)) {
            res.diagnostics.push_back(make_diag(
                ErrorCode::DuplicateDefinition,
                "DuplicateImportAlias",
                ipath + ".alias",
                "Duplicate import alias '" + alias + "' (previously bound at $.imports[" +
                    std::to_string(seen_aliases.at(alias)) + "])",
                "unique import alias",
                alias));
            continue;
        }
        seen_aliases.emplace(alias, i);

        const TelosModule& target = *target_it->second;
        const TelosModule* tmpl_target = &target;
        if (template_modules != nullptr) {
            if (const auto tit = template_modules->find(imp.module_name);
                tit != template_modules->end() && tit->second != nullptr) {
                tmpl_target = tit->second;
            }
        }

        ImportedModuleView view;
        view.module_name = target.module_name;
        view.alias = alias;
        view.interface_sha256 = compute_interface_sha256(*tmpl_target);

        if (imp.symbols.empty()) {
            for (const auto& s : target.structs) {
                if (s.visibility == Visibility::Public) {
                    add_struct_to_view(view, target, s, closure);
                }
            }
            for (const auto& e : target.enums) {
                if (e.visibility == Visibility::Public) {
                    add_enum_to_view(view, target, e, closure);
                }
            }
            for (const auto& g : target.globals) {
                if (g.visibility == Visibility::Public) {
                    add_global_to_view(view, target, g, closure);
                }
            }
            for (const auto& fn : target.functions) {
                if (fn.visibility == Visibility::Public) {
                    add_func_to_view(view, target, fn, closure);
                }
            }
            if (tmpl_target != &target) {
                for (const auto& s : tmpl_target->structs) {
                    if (s.visibility == Visibility::Public && !s.type_params.empty()) {
                        add_generic_struct_to_view(view, *tmpl_target, s, res.table);
                    }
                }
                for (const auto& fn : tmpl_target->functions) {
                    if (fn.visibility == Visibility::Public && !fn.type_params.empty()) {
                        add_generic_func_to_view(view, *tmpl_target, fn, res.table);
                    }
                }
            }
        } else {
            std::vector<std::string> public_sym_names;
            for (const auto& s : target.structs) {
                if (s.visibility == Visibility::Public) {
                    public_sym_names.push_back("struct:" + s.name);
                }
            }
            if (tmpl_target != &target) {
                for (const auto& s : tmpl_target->structs) {
                    if (s.visibility == Visibility::Public && !s.type_params.empty()) {
                        public_sym_names.push_back("struct:" + s.name);
                    }
                }
            }
            for (const auto& e : target.enums) {
                if (e.visibility == Visibility::Public) {
                    public_sym_names.push_back("enum:" + e.name);
                }
            }
            for (const auto& g : target.globals) {
                if (g.visibility == Visibility::Public) {
                    public_sym_names.push_back(g.id);
                }
            }
            for (const auto& fn : target.functions) {
                if (fn.visibility == Visibility::Public) {
                    public_sym_names.push_back(fn.id);
                }
            }
            if (tmpl_target != &target) {
                for (const auto& fn : tmpl_target->functions) {
                    if (fn.visibility == Visibility::Public && !fn.type_params.empty()) {
                        public_sym_names.push_back(fn.id);
                    }
                }
            }
            std::sort(public_sym_names.begin(), public_sym_names.end());
            public_sym_names.erase(std::unique(public_sym_names.begin(), public_sym_names.end()),
                                   public_sym_names.end());
            std::vector<std::string_view> public_vocab;
            public_vocab.reserve(public_sym_names.size());
            for (const auto& n : public_sym_names) {
                public_vocab.emplace_back(n);
            }

            for (size_t j = 0; j < imp.symbols.size(); ++j) {
                const std::string& sym = imp.symbols[j];
                const std::string spath = ipath + ".symbols[" + std::to_string(j) + "]";

                const StructDecl* matched_struct = nullptr;
                const StructDecl* matched_gen_struct = nullptr;
                const EnumDecl* matched_enum = nullptr;
                const GlobalDecl* matched_global = nullptr;
                const FuncDecl* matched_func = nullptr;
                const FuncDecl* matched_gen_func = nullptr;
                int match_count = 0;

                if (sym.starts_with("struct:")) {
                    const std::string_view local = std::string_view(sym).substr(7);
                    for (const auto& s : target.structs) {
                        if (s.name == local) {
                            matched_struct = &s;
                            ++match_count;
                        }
                    }
                    if (tmpl_target != &target) {
                        for (const auto& s : tmpl_target->structs) {
                            if (!s.type_params.empty() && s.name == local) {
                                matched_gen_struct = &s;
                                ++match_count;
                            }
                        }
                    }
                } else if (sym.starts_with("enum:")) {
                    const std::string_view local = std::string_view(sym).substr(5);
                    for (const auto& e : target.enums) {
                        if (e.name == local) {
                            matched_enum = &e;
                            ++match_count;
                        }
                    }
                } else if (sym.starts_with("global:")) {
                    // Exact ID match first; fall back to name/local-id match only if no exact ID match.
                    for (const auto& g : target.globals) {
                        if (g.id == sym) {
                            matched_global = &g;
                            ++match_count;
                        }
                    }
                    if (match_count == 0) {
                        const std::string_view local = std::string_view(sym).substr(7);
                        for (const auto& g : target.globals) {
                            if (g.name == local || g.id == local) {
                                matched_global = &g;
                                ++match_count;
                            }
                        }
                    }
                } else if (sym.starts_with("fn:")) {
                    // Exact ID match first; fall back to name match only if no exact ID match.
                    for (const auto& fn : target.functions) {
                        if (fn.id == sym) {
                            matched_func = &fn;
                            ++match_count;
                        }
                    }
                    if (tmpl_target != &target) {
                        for (const auto& fn : tmpl_target->functions) {
                            if (!fn.type_params.empty() && fn.id == sym) {
                                matched_gen_func = &fn;
                                ++match_count;
                            }
                        }
                    }
                    if (match_count == 0) {
                        const std::string_view local = std::string_view(sym).substr(3);
                        for (const auto& fn : target.functions) {
                            if (fn.name == local) {
                                matched_func = &fn;
                                ++match_count;
                            }
                        }
                        if (tmpl_target != &target) {
                            for (const auto& fn : tmpl_target->functions) {
                                if (!fn.type_params.empty() && fn.name == local) {
                                    matched_gen_func = &fn;
                                    ++match_count;
                                }
                            }
                        }
                    }
                } else if (sym.starts_with("g:")) {
                    // Exact ID match first; fall back to name match only if no exact ID match.
                    for (const auto& g : target.globals) {
                        if (g.id == sym) {
                            matched_global = &g;
                            ++match_count;
                        }
                    }
                    if (match_count == 0) {
                        const std::string_view local = std::string_view(sym).substr(2);
                        for (const auto& g : target.globals) {
                            if (g.name == local) {
                                matched_global = &g;
                                ++match_count;
                            }
                        }
                    }
                } else {
                    // Plain name or custom ID: exact ID match first, then unambiguous name match.
                    for (const auto& fn : target.functions) {
                        if (fn.id == sym) {
                            matched_func = &fn;
                            ++match_count;
                        }
                    }
                    if (tmpl_target != &target) {
                        for (const auto& fn : tmpl_target->functions) {
                            if (!fn.type_params.empty() && fn.id == sym) {
                                matched_gen_func = &fn;
                                ++match_count;
                            }
                        }
                    }
                    for (const auto& g : target.globals) {
                        if (g.id == sym) {
                            matched_global = &g;
                            ++match_count;
                        }
                    }
                    if (match_count == 0) {
                        for (const auto& fn : target.functions) {
                            if (fn.name == sym) {
                                matched_func = &fn;
                                ++match_count;
                            }
                        }
                        if (tmpl_target != &target) {
                            for (const auto& fn : tmpl_target->functions) {
                                if (!fn.type_params.empty() && fn.name == sym) {
                                    matched_gen_func = &fn;
                                    ++match_count;
                                }
                            }
                        }
                        for (const auto& g : target.globals) {
                            if (g.name == sym) {
                                matched_global = &g;
                                ++match_count;
                            }
                        }
                        for (const auto& s : target.structs) {
                            if (s.name == sym) {
                                matched_struct = &s;
                                ++match_count;
                            }
                        }
                        if (tmpl_target != &target) {
                            for (const auto& s : tmpl_target->structs) {
                                if (!s.type_params.empty() && s.name == sym) {
                                    matched_gen_struct = &s;
                                    ++match_count;
                                }
                            }
                        }
                        for (const auto& e : target.enums) {
                            if (e.name == sym) {
                                matched_enum = &e;
                                ++match_count;
                            }
                        }
                    }
                }

                if (match_count == 0) {
                    res.diagnostics.push_back(make_diag(
                        ErrorCode::UnknownOp,
                        "UnknownImportedSymbol",
                        spath,
                        "Symbol '" + sym + "' not found in module '" + target.module_name + "'",
                        "public symbol in module '" + target.module_name + "'",
                        sym,
                        dendron::synth::rank_candidates(sym, public_vocab, 5)));
                    continue;
                }
                if (match_count > 1) {
                    res.diagnostics.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "UnknownImportedSymbol",
                        spath,
                        "Ambiguous imported symbol '" + sym + "' in module '" + target.module_name +
                            "'; specify exact symbol id or prefix with 'fn:', 'g:', 'struct:', or 'enum:'",
                        "unambiguous symbol id or prefixed name",
                        sym,
                        dendron::synth::rank_candidates(sym, public_vocab, 5)));
                    continue;
                }

                if (matched_gen_struct != nullptr) {
                    if (matched_gen_struct->visibility != Visibility::Public) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "VisibilityViolation",
                            spath,
                            "Cannot import private struct '" + matched_gen_struct->name +
                                "' from module '" + target.module_name + "'",
                            "public struct",
                            sym));
                    } else {
                        add_generic_struct_to_view(view, *tmpl_target, *matched_gen_struct, res.table);
                    }
                } else if (matched_gen_func != nullptr) {
                    if (matched_gen_func->visibility != Visibility::Public) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "VisibilityViolation",
                            spath,
                            "Cannot import private function '" + matched_gen_func->id +
                                "' from module '" + target.module_name + "'",
                            "public function",
                            sym));
                    } else {
                        add_generic_func_to_view(view, *tmpl_target, *matched_gen_func, res.table);
                    }
                } else if (matched_struct != nullptr) {
                    if (matched_struct->visibility != Visibility::Public) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "VisibilityViolation",
                            spath,
                            "Cannot import private struct '" + matched_struct->name +
                                "' from module '" + target.module_name + "'",
                            "public struct",
                            sym));
                    } else {
                        add_struct_to_view(view, target, *matched_struct, closure);
                    }
                } else if (matched_enum != nullptr) {
                    if (matched_enum->visibility != Visibility::Public) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "VisibilityViolation",
                            spath,
                            "Cannot import private enum '" + matched_enum->name +
                                "' from module '" + target.module_name + "'",
                            "public enum",
                            sym));
                    } else {
                        add_enum_to_view(view, target, *matched_enum, closure);
                    }
                } else if (matched_global != nullptr) {
                    if (matched_global->visibility != Visibility::Public) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "VisibilityViolation",
                            spath,
                            "Cannot import private global '" + matched_global->id +
                                "' from module '" + target.module_name + "'",
                            "public global",
                            sym));
                    } else {
                        add_global_to_view(view, target, *matched_global, closure);
                    }
                } else if (matched_func != nullptr) {
                    if (matched_func->visibility != Visibility::Public) {
                        res.diagnostics.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "VisibilityViolation",
                            spath,
                            "Cannot import private function '" + matched_func->id +
                                "' from module '" + target.module_name + "'",
                            "public function",
                            sym));
                    } else {
                        add_func_to_view(view, target, *matched_func, closure);
                    }
                }
            }
        }

        res.table.modules_by_alias.emplace(alias, std::move(view));
    }

    closure.drain();

    res.ok = res.diagnostics.empty();
    return res;
}

}  // namespace telos
