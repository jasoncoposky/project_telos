#pragma once

#include "telos/codec.hpp"
#include "telos/ir.hpp"
#include "telos/module_index.hpp"

#include "dendron/synth.hpp"

#include <nlohmann/json.hpp>
#include <z3++.h>

#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <limits>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace telos::detail {

constexpr bool is_signed_int(TypeKind k) noexcept {
    return k == TypeKind::I32 || k == TypeKind::I64;
}

constexpr bool is_unsigned_int(TypeKind k) noexcept {
    return k == TypeKind::U8 || k == TypeKind::U32 || k == TypeKind::U64;
}

constexpr bool is_float_kind(TypeKind k) noexcept {
    return k == TypeKind::F32 || k == TypeKind::F64;
}

constexpr unsigned int_bit_width(TypeKind k) noexcept {
    switch (k) {
        case TypeKind::U8:
            return 8u;
        case TypeKind::I32:
        case TypeKind::U32:
            return 32u;
        case TypeKind::I64:
        case TypeKind::U64:
            return 64u;
        default:
            return 0u;
    }
}

inline uint64_t elapsed_ms_since(std::chrono::steady_clock::time_point start) noexcept {
    const auto delta = std::chrono::steady_clock::now() - start;
    const auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(delta).count();
    return ms > 0 ? static_cast<uint64_t>(ms) : 0ULL;
}

inline std::string sanitize_ident(std::string_view s) {
    std::string out;
    out.reserve(s.size());
    for (char c : s) {
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
            (c >= '0' && c <= '9') || c == '_') {
            out.push_back(c);
        } else {
            out.push_back('_');
        }
    }
    return out;
}

inline dendron::synth::RepairDiagnostic make_formal_diag(std::string code,
                                                         std::string json_path,
                                                         std::string message,
                                                         std::string expected,
                                                         std::string actual,
                                                         std::string witness_json = {}) {
    dendron::synth::RepairDiagnostic d;
    d.stage = dendron::synth::SynthStage::FormalProof;
    d.error_code = dendron::ErrorCode::DomainValidationFailed;
    d.code = std::move(code);
    d.json_path = std::move(json_path);
    d.message = std::move(message);
    d.expected = std::move(expected);
    d.actual = std::move(actual);
    d.witness_json = std::move(witness_json);
    return d;
}

struct CalleeContract {
    std::string id;
    std::string name;
    const std::vector<ParamDecl>* params = nullptr;
    TelosType ret_type{};
    const std::vector<Expr>* requires_exprs = nullptr;
    const std::vector<Expr>* ensures_exprs = nullptr;
    const Expr* decreases_expr = nullptr;
    std::string owner_module;
    std::string import_alias;
    const ImportedModuleView* owner_view = nullptr;
};

inline std::unordered_map<std::string, CalleeContract> build_callee_table(
    const TelosModule& mod,
    const ImportedSymbolTable* imports = nullptr) {
    std::unordered_map<std::string, CalleeContract> callees;
    size_t extra_imported = 0;
    if (imports != nullptr) {
        for (const auto& [_, view] : imports->modules_by_alias) {
            extra_imported += view.functions.size();
        }
    }
    callees.reserve(mod.externs.size() + mod.functions.size() + extra_imported);
    for (const auto& ext : mod.externs) {
        callees.emplace(
            ext.id,
            CalleeContract{
                ext.id,
                ext.c_name,
                &ext.params,
                ext.ret_type,
                &ext.requires_exprs,
                &ext.ensures_exprs,
                nullptr,
                {},
                {},
                nullptr,
            });
    }
    for (const auto& fn : mod.functions) {
        callees.emplace(
            fn.id,
            CalleeContract{
                fn.id,
                fn.name,
                &fn.params,
                fn.ret_type,
                &fn.requires_exprs,
                &fn.ensures_exprs,
                fn.decreases_expr.has_value() ? &(*fn.decreases_expr) : nullptr,
                {},
                {},
                nullptr,
            });
    }
    if (imports != nullptr) {
        for (const auto& [alias, view] : imports->modules_by_alias) {
            for (const auto& ifn : view.functions) {
                const std::string qid = alias + "::" + ifn.id;
                callees.emplace(
                    qid,
                    CalleeContract{
                        qid,
                        ifn.name,
                        &ifn.params,
                        ifn.ret_type,
                        &ifn.requires_exprs,
                        &ifn.ensures_exprs,
                        nullptr,
                        ifn.owner_module,
                        alias,
                        &view,
                    });
            }
        }
    }
    return callees;
}

inline void collect_mut_borrowed_outer_vars_expr(
    const Expr& expr,
    const std::unordered_set<std::string>& outer_names,
    const std::vector<std::unordered_set<std::string>>& local_scopes,
    std::set<std::string>& modified) {
    auto is_shadowed = [&](const std::string& name) {
        for (const auto& sc : local_scopes) {
            if (sc.contains(name)) {
                return true;
            }
        }
        return false;
    };

    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::BorrowMut> ||
                          std::is_same_v<T, Expr::BufAsMutSlice> ||
                          std::is_same_v<T, Expr::VarAddrMut>) {
                if (!is_shadowed(node.var_name) && outer_names.contains(node.var_name)) {
                    modified.insert(node.var_name);
                }
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (node.operand) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.operand, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.lhs, outer_names, local_scopes, modified);
                }
                if (node.rhs) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.rhs, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                for (const auto& arg : node.args) {
                    collect_mut_borrowed_outer_vars_expr(arg, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) {
                    collect_mut_borrowed_outer_vars_expr(fv, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.base, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.payload) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.payload, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                if (node.value) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.value, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.slice, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.slice, outer_names, local_scopes, modified);
                }
                if (node.index) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.index, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                if (node.slice) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.slice, outer_names, local_scopes, modified);
                }
                if (node.offset) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.offset, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.slice, outer_names, local_scopes, modified);
                }
                if (node.start) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.start, outer_names, local_scopes, modified);
                }
                if (node.len) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.len, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                if (node.operand) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.operand, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                if (node.operand) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.operand, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                if (node.value) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.value, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                if (node.len) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.len, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.buf, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                if (node.init) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.init, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                if (node.target) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.target, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                if (node.target) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.target, outer_names, local_scopes, modified);
                }
                if (node.delta) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.delta, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                if (node.target) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.target, outer_names, local_scopes, modified);
                }
                if (node.expected) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.expected, outer_names, local_scopes, modified);
                }
                if (node.desired) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.desired, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                for (const auto& arg : node.args) {
                    collect_mut_borrowed_outer_vars_expr(arg, outer_names, local_scopes, modified);
                }
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                if (node.vec) {
                    if (const auto* vv = std::get_if<Expr::Var>(&node.vec->node)) {
                        if (!is_shadowed(vv->name) && outer_names.contains(vv->name)) modified.insert(vv->name);
                    }
                    collect_mut_borrowed_outer_vars_expr(*node.vec, outer_names, local_scopes, modified);
                }
                if (node.additional) collect_mut_borrowed_outer_vars_expr(*node.additional, outer_names, local_scopes, modified);
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                if (node.vec) {
                    if (const auto* vv = std::get_if<Expr::Var>(&node.vec->node)) {
                        if (!is_shadowed(vv->name) && outer_names.contains(vv->name)) modified.insert(vv->name);
                    }
                    collect_mut_borrowed_outer_vars_expr(*node.vec, outer_names, local_scopes, modified);
                }
                if (node.src) collect_mut_borrowed_outer_vars_expr(*node.src, outer_names, local_scopes, modified);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe> || std::is_same_v<T, Expr::SliceLoadU16>) {
                if (node.slice) collect_mut_borrowed_outer_vars_expr(*node.slice, outer_names, local_scopes, modified);
                if (node.offset) collect_mut_borrowed_outer_vars_expr(*node.offset, outer_names, local_scopes, modified);
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                if (node.operand) collect_mut_borrowed_outer_vars_expr(*node.operand, outer_names, local_scopes, modified);
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp> || std::is_same_v<T, Expr::SliceEq>) {
                if (node.a) collect_mut_borrowed_outer_vars_expr(*node.a, outer_names, local_scopes, modified);
                if (node.b) collect_mut_borrowed_outer_vars_expr(*node.b, outer_names, local_scopes, modified);
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                if (node.slice) collect_mut_borrowed_outer_vars_expr(*node.slice, outer_names, local_scopes, modified);
                if (node.needle) collect_mut_borrowed_outer_vars_expr(*node.needle, outer_names, local_scopes, modified);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                if (node.ptr) collect_mut_borrowed_outer_vars_expr(*node.ptr, outer_names, local_scopes, modified);
                if (node.byte_offset) collect_mut_borrowed_outer_vars_expr(*node.byte_offset, outer_names, local_scopes, modified);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr> || std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                if (node.ptr) collect_mut_borrowed_outer_vars_expr(*node.ptr, outer_names, local_scopes, modified);
            }
        },
        expr.node);
}

inline void collect_modified_outer_vars_block(
    const std::vector<Stmt>& stmts,
    const std::unordered_set<std::string>& outer_names,
    std::vector<std::unordered_set<std::string>>& local_scopes,
    std::set<std::string>& modified) {
    local_scopes.emplace_back();
    auto is_shadowed = [&](const std::string& name) {
        for (const auto& sc : local_scopes) {
            if (sc.contains(name)) {
                return true;
            }
        }
        return false;
    };

    for (const auto& s : stmts) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (node.init.has_value()) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.init, outer_names, local_scopes, modified);
                    }
                    local_scopes.back().insert(node.name);
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    collect_mut_borrowed_outer_vars_expr(
                        node.value, outer_names, local_scopes, modified);
                    if (!is_shadowed(node.name) && outer_names.contains(node.name)) {
                        modified.insert(node.name);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    collect_mut_borrowed_outer_vars_expr(
                        node.value, outer_names, local_scopes, modified);
                    if (!is_shadowed(node.var_name) && outer_names.contains(node.var_name)) {
                        modified.insert(node.var_name);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value.has_value()) {
                        collect_mut_borrowed_outer_vars_expr(
                            *node.value, outer_names, local_scopes, modified);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    collect_mut_borrowed_outer_vars_expr(
                        node.expr, outer_names, local_scopes, modified);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    collect_mut_borrowed_outer_vars_expr(
                        node.cond, outer_names, local_scopes, modified);
                    collect_modified_outer_vars_block(
                        node.then_body, outer_names, local_scopes, modified);
                    collect_modified_outer_vars_block(
                        node.else_body, outer_names, local_scopes, modified);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    collect_mut_borrowed_outer_vars_expr(
                        node.cond, outer_names, local_scopes, modified);
                    collect_modified_outer_vars_block(
                        node.body, outer_names, local_scopes, modified);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    collect_mut_borrowed_outer_vars_expr(
                        node.scrutinee, outer_names, local_scopes, modified);
                    for (const auto& arm : node.arms) {
                        local_scopes.emplace_back();
                        if (arm.bind_name.has_value()) {
                            local_scopes.back().insert(*arm.bind_name);
                        }
                        collect_modified_outer_vars_block(
                            arm.body, outer_names, local_scopes, modified);
                        local_scopes.pop_back();
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    collect_mut_borrowed_outer_vars_expr(
                        node.index, outer_names, local_scopes, modified);
                    collect_mut_borrowed_outer_vars_expr(
                        node.value, outer_names, local_scopes, modified);
                    if (!is_shadowed(node.var_name) && outer_names.contains(node.var_name)) {
                        modified.insert(node.var_name);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe> ||
                                     std::is_same_v<T, Stmt::SliceStoreBe> ||
                                     std::is_same_v<T, Stmt::SliceStoreU16>) {
                    collect_mut_borrowed_outer_vars_expr(
                        node.offset, outer_names, local_scopes, modified);
                    collect_mut_borrowed_outer_vars_expr(
                        node.value, outer_names, local_scopes, modified);
                    if (!is_shadowed(node.var_name) && outer_names.contains(node.var_name)) {
                        modified.insert(node.var_name);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    if (const auto* dv = std::get_if<Expr::Var>(&node.dst.node)) {
                        if (!is_shadowed(dv->name) && outer_names.contains(dv->name)) modified.insert(dv->name);
                    }
                    collect_mut_borrowed_outer_vars_expr(node.dst, outer_names, local_scopes, modified);
                    collect_mut_borrowed_outer_vars_expr(node.value, outer_names, local_scopes, modified);
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    if (const auto* vv = std::get_if<Expr::Var>(&node.vec.node)) {
                        if (!is_shadowed(vv->name) && outer_names.contains(vv->name)) modified.insert(vv->name);
                    }
                    collect_mut_borrowed_outer_vars_expr(node.vec, outer_names, local_scopes, modified);
                    collect_mut_borrowed_outer_vars_expr(node.new_len, outer_names, local_scopes, modified);
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    collect_mut_borrowed_outer_vars_expr(node.ns, outer_names, local_scopes, modified);
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                     std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    collect_mut_borrowed_outer_vars_expr(node.ptr, outer_names, local_scopes, modified);
                    collect_mut_borrowed_outer_vars_expr(node.value, outer_names, local_scopes, modified);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    collect_mut_borrowed_outer_vars_expr(
                        node.dst, outer_names, local_scopes, modified);
                    collect_mut_borrowed_outer_vars_expr(
                        node.dst_ofs, outer_names, local_scopes, modified);
                    collect_mut_borrowed_outer_vars_expr(
                        node.src, outer_names, local_scopes, modified);
                    collect_mut_borrowed_outer_vars_expr(
                        node.src_ofs, outer_names, local_scopes, modified);
                    collect_mut_borrowed_outer_vars_expr(
                        node.len, outer_names, local_scopes, modified);
                    // Unwrap nested SubSlice to find the underlying mutated outer variable
                    const Expr* cur = &node.dst;
                    uint32_t hops = 0;
                    while (cur != nullptr && hops < kMaxIrDepth) {
                        if (const auto* ss = std::get_if<Expr::SubSlice>(&cur->node)) {
                            cur = ss->slice.get();
                            ++hops;
                            continue;
                        }
                        if (const auto* v = std::get_if<Expr::Var>(&cur->node)) {
                            if (!is_shadowed(v->name) && outer_names.contains(v->name)) {
                                modified.insert(v->name);
                            }
                        } else if (const auto* bms = std::get_if<Expr::BufAsMutSlice>(&cur->node)) {
                            if (!is_shadowed(bms->var_name) && outer_names.contains(bms->var_name)) {
                                modified.insert(bms->var_name);
                            }
                        }
                        break;
                    }
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    collect_mut_borrowed_outer_vars_expr(
                        node.target, outer_names, local_scopes, modified);
                    collect_mut_borrowed_outer_vars_expr(
                        node.value, outer_names, local_scopes, modified);
                    if (const auto* v = std::get_if<Expr::Var>(&node.target.node)) {
                        if (!is_shadowed(v->name) && outer_names.contains(v->name)) {
                            modified.insert(v->name);
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    collect_mut_borrowed_outer_vars_expr(
                        node.mutex_expr, outer_names, local_scopes, modified);
                    if (const auto* v = std::get_if<Expr::Var>(&node.mutex_expr.node)) {
                        if (!is_shadowed(v->name) && outer_names.contains(v->name)) {
                            modified.insert(v->name);
                        }
                    } else if (const auto* b = std::get_if<Expr::Borrow>(&node.mutex_expr.node)) {
                        if (!is_shadowed(b->var_name) && outer_names.contains(b->var_name)) {
                            modified.insert(b->var_name);
                        }
                    }
                    local_scopes.emplace_back();
                    local_scopes.back().insert(node.guard_name);
                    collect_modified_outer_vars_block(
                        node.body, outer_names, local_scopes, modified);
                    local_scopes.pop_back();
                }
            },
            s.node);
    }
    local_scopes.pop_back();
}

inline std::optional<z3::expr> z3_scalar_const(z3::context& ctx,
                                               const std::string& name,
                                               TypeKind k) {
    switch (k) {
        case TypeKind::Bool:
            return ctx.bool_const(name.c_str());
        case TypeKind::I32:
        case TypeKind::U32:
            return ctx.bv_const(name.c_str(), 32);
        case TypeKind::I64:
        case TypeKind::U64:
        case TypeKind::StrZ:
            return ctx.bv_const(name.c_str(), 64);
        case TypeKind::U8:
            return ctx.bv_const(name.c_str(), 8);
        case TypeKind::F32:
            return ctx.fpa_const(name.c_str(), 8, 24);
        case TypeKind::F64:
            return ctx.fpa_const(name.c_str(), 11, 53);
        default:
            return std::nullopt;
    }
}

inline std::optional<float> z3_fpa_to_f32(const z3::expr& val) {
    Z3_context c = val.ctx();
    Z3_ast ast = val;
    if (Z3_fpa_is_numeral_nan(c, ast)) {
        return std::numeric_limits<float>::quiet_NaN();
    }
    if (Z3_fpa_is_numeral_inf(c, ast)) {
        return Z3_fpa_is_numeral_negative(c, ast) ? -std::numeric_limits<float>::infinity()
                                                  : std::numeric_limits<float>::infinity();
    }
    if (Z3_fpa_is_numeral_zero(c, ast)) {
        return Z3_fpa_is_numeral_negative(c, ast) ? -0.0f : 0.0f;
    }
    const z3::expr ieee = z3::expr(val.ctx(), Z3_mk_fpa_to_ieee_bv(c, ast)).simplify();
    uint64_t bits = 0;
    if (ieee.is_numeral_u64(bits)) {
        return std::bit_cast<float>(static_cast<uint32_t>(bits));
    }
    return std::nullopt;
}

inline std::optional<double> z3_fpa_to_f64(const z3::expr& val) {
    Z3_context c = val.ctx();
    Z3_ast ast = val;
    if (Z3_fpa_is_numeral_nan(c, ast)) {
        return std::numeric_limits<double>::quiet_NaN();
    }
    if (Z3_fpa_is_numeral_inf(c, ast)) {
        return Z3_fpa_is_numeral_negative(c, ast) ? -std::numeric_limits<double>::infinity()
                                                  : std::numeric_limits<double>::infinity();
    }
    if (Z3_fpa_is_numeral_zero(c, ast)) {
        return Z3_fpa_is_numeral_negative(c, ast) ? -0.0 : 0.0;
    }
    const z3::expr ieee = z3::expr(val.ctx(), Z3_mk_fpa_to_ieee_bv(c, ast)).simplify();
    uint64_t bits = 0;
    if (ieee.is_numeral_u64(bits)) {
        return std::bit_cast<double>(bits);
    }
    return std::nullopt;
}

// Safe concrete scalar literal conversion with zero C++ signed-overflow UB
// (supports INT32_MIN / INT64_MIN and negated literals).
inline std::optional<z3::expr> z3_scalar_literal(z3::context& ctx,
                                                 const Expr& expr,
                                                 TypeKind expected_kind) {
    if (const auto* b = std::get_if<Expr::LitBool>(&expr.node)) {
        if (expected_kind == TypeKind::Bool) {
            return ctx.bool_val(b->value);
        }
        return std::nullopt;
    }
    if (const auto* i32 = std::get_if<Expr::LitI32>(&expr.node)) {
        if (expected_kind == TypeKind::I32) {
            return ctx.bv_val(static_cast<uint32_t>(i32->value), 32);
        }
        if (expected_kind == TypeKind::U8 && i32->value >= 0 && i32->value <= 255) {
            return ctx.bv_val(static_cast<uint32_t>(i32->value), 8);
        }
        return std::nullopt;
    }
    if (const auto* i64 = std::get_if<Expr::LitI64>(&expr.node)) {
        if (expected_kind == TypeKind::I64) {
            return ctx.bv_val(static_cast<uint64_t>(i64->value), 64);
        }
        return std::nullopt;
    }
    if (const auto* u32 = std::get_if<Expr::LitU32>(&expr.node)) {
        if (expected_kind == TypeKind::U32) {
            return ctx.bv_val(u32->value, 32);
        }
        return std::nullopt;
    }
    if (const auto* u64 = std::get_if<Expr::LitU64>(&expr.node)) {
        if (expected_kind == TypeKind::U64) {
            return ctx.bv_val(u64->value, 64);
        }
        return std::nullopt;
    }
    if (const auto* f32 = std::get_if<Expr::LitF32>(&expr.node)) {
        if (expected_kind == TypeKind::F32) {
            return ctx.fpa_val(f32->value);
        }
        return std::nullopt;
    }
    if (const auto* f64 = std::get_if<Expr::LitF64>(&expr.node)) {
        if (expected_kind == TypeKind::F64) {
            return ctx.fpa_val(f64->value);
        }
        return std::nullopt;
    }
    if (const auto* unary = std::get_if<Expr::Unary>(&expr.node)) {
        if (unary->op == UnaryOp::Neg && unary->operand != nullptr) {
            if (const auto* inner_i32 = std::get_if<Expr::LitI32>(&unary->operand->node)) {
                if (expected_kind == TypeKind::I32) {
                    const uint32_t neg_bits = 0u - static_cast<uint32_t>(inner_i32->value);
                    return ctx.bv_val(neg_bits, 32);
                }
                return std::nullopt;
            }
            if (const auto* inner_i64 = std::get_if<Expr::LitI64>(&unary->operand->node)) {
                if (expected_kind == TypeKind::I64) {
                    const uint64_t neg_bits = 0ULL - static_cast<uint64_t>(inner_i64->value);
                    return ctx.bv_val(neg_bits, 64);
                }
                return std::nullopt;
            }
            if (const auto* inner_f32 = std::get_if<Expr::LitF32>(&unary->operand->node)) {
                if (expected_kind == TypeKind::F32) {
                    return ctx.fpa_val(-inner_f32->value);
                }
                return std::nullopt;
            }
            if (const auto* inner_f64 = std::get_if<Expr::LitF64>(&unary->operand->node)) {
                if (expected_kind == TypeKind::F64) {
                    return ctx.fpa_val(-inner_f64->value);
                }
                return std::nullopt;
            }
        }
    }
    return std::nullopt;
}

inline std::optional<Expr> z3_model_to_scalar_expr(const z3::model& m,
                                                   const z3::expr& sym,
                                                   TypeKind kind) {
    const z3::expr val = m.eval(sym, /*model_completion=*/true);
    if (kind == TypeKind::Bool) {
        if (val.is_true()) {
            return Expr::make_bool(true);
        }
        if (val.is_false()) {
            return Expr::make_bool(false);
        }
        return std::nullopt;
    }
    if (kind == TypeKind::I32) {
        uint64_t bits = 0;
        if (val.is_numeral_u64(bits)) {
            return Expr::make_i32(static_cast<int32_t>(static_cast<uint32_t>(bits)));
        }
        return std::nullopt;
    }
    if (kind == TypeKind::I64) {
        uint64_t bits = 0;
        if (val.is_numeral_u64(bits)) {
            return Expr::make_i64(static_cast<int64_t>(bits));
        }
        return std::nullopt;
    }
    if (kind == TypeKind::U8) {
        uint64_t bits = 0;
        if (val.is_numeral_u64(bits)) {
            return Expr::make_i32(static_cast<int32_t>(bits & 0xFFu));
        }
        return std::nullopt;
    }
    if (kind == TypeKind::U32) {
        uint64_t bits = 0;
        if (val.is_numeral_u64(bits)) {
            return Expr::make_u32(static_cast<uint32_t>(bits));
        }
        return std::nullopt;
    }
    if (kind == TypeKind::U64) {
        uint64_t bits = 0;
        if (val.is_numeral_u64(bits)) {
            return Expr::make_u64(bits);
        }
        return std::nullopt;
    }
    if (kind == TypeKind::F32) {
        if (auto f = z3_fpa_to_f32(val); f.has_value()) {
            return Expr::make_f32(*f);
        }
        return std::nullopt;
    }
    if (kind == TypeKind::F64) {
        if (auto d = z3_fpa_to_f64(val); d.has_value()) {
            return Expr::make_f64(*d);
        }
        return std::nullopt;
    }
    return std::nullopt;
}

inline nlohmann::ordered_json z3_val_to_witness_json(const z3::expr& val, TypeKind kind) {
    switch (kind) {
        case TypeKind::Bool:
            if (val.is_true()) {
                return true;
            }
            if (val.is_false()) {
                return false;
            }
            return val.to_string();
        case TypeKind::I32: {
            uint64_t u = 0;
            if (val.is_numeral_u64(u)) {
                return static_cast<int32_t>(static_cast<uint32_t>(u));
            }
            return val.to_string();
        }
        case TypeKind::I64: {
            uint64_t u = 0;
            if (val.is_numeral_u64(u)) {
                return static_cast<int64_t>(u);
            }
            return val.to_string();
        }
        case TypeKind::U8: {
            uint64_t u = 0;
            if (val.is_numeral_u64(u)) {
                return static_cast<uint8_t>(u & 0xFFu);
            }
            return val.to_string();
        }
        case TypeKind::U32: {
            uint64_t u = 0;
            if (val.is_numeral_u64(u)) {
                return static_cast<uint32_t>(u);
            }
            return val.to_string();
        }
        case TypeKind::U64:
        case TypeKind::StrZ: {
            uint64_t u = 0;
            if (val.is_numeral_u64(u)) {
                return u;
            }
            return val.to_string();
        }
        case TypeKind::F32: {
            if (auto f = z3_fpa_to_f32(val); f.has_value()) {
                if (std::isnan(*f)) {
                    return std::string("NaN");
                }
                if (std::isinf(*f)) {
                    return *f < 0.0f ? std::string("-Inf") : std::string("Inf");
                }
                return static_cast<double>(*f);
            }
            return val.to_string();
        }
        case TypeKind::F64: {
            if (auto d = z3_fpa_to_f64(val); d.has_value()) {
                if (std::isnan(*d)) {
                    return std::string("NaN");
                }
                if (std::isinf(*d)) {
                    return *d < 0.0 ? std::string("-Inf") : std::string("Inf");
                }
                return *d;
            }
            return val.to_string();
        }
        default:
            return nullptr;
    }
}

struct Z3ScalarEvalResult {
    TypeKind kind = TypeKind::Void;
    std::optional<z3::expr> expr;
};

inline Z3ScalarEvalResult z3_eval_unary_scalar(z3::context& ctx,
                                               UnaryOp op,
                                               TypeKind operand_kind,
                                               const z3::expr& operand,
                                               z3::expr& safe_out,
                                               bool check_signed_overflow,
                                               bool allow_float_neg) {
    switch (op) {
        case UnaryOp::Not:
            if (operand_kind != TypeKind::Bool) {
                return {};
            }
            return {TypeKind::Bool, !operand};
        case UnaryOp::Neg:
            if (allow_float_neg && is_float_kind(operand_kind)) {
                return {operand_kind, z3::expr(ctx, Z3_mk_fpa_neg(ctx, operand))};
            }
            if (int_bit_width(operand_kind) == 0u) {
                return {};
            }
            if (check_signed_overflow && is_signed_int(operand_kind)) {
                safe_out = safe_out && z3::bvneg_no_overflow(operand);
            }
            return {operand_kind, -operand};
        case UnaryOp::BitNot:
            if (int_bit_width(operand_kind) == 0u) {
                return {};
            }
            return {operand_kind, ~operand};
        case UnaryOp::BitCtz:
        case UnaryOp::BitClz:
        case UnaryOp::BitPopcnt:
        case UnaryOp::BitBswap:
            return {};
    }
    return {};
}

inline Z3ScalarEvalResult z3_eval_binary_scalar(z3::context& ctx,
                                                BinaryOp op,
                                                TypeKind lhs_kind,
                                                TypeKind rhs_kind,
                                                const z3::expr& a,
                                                const z3::expr& b,
                                                z3::expr& safe_out,
                                                bool check_signed_overflow) {
    if (lhs_kind != rhs_kind || is_float_kind(lhs_kind)) {
        return {};
    }
    if (!Z3_is_eq_sort(ctx, a.get_sort(), b.get_sort())) {
        return {};
    }
    const bool is_unsigned = is_unsigned_int(lhs_kind);
    const unsigned width = int_bit_width(lhs_kind);

    switch (op) {
        case BinaryOp::Add:
            if (width == 0u) {
                return {};
            }
            if (check_signed_overflow && is_signed_int(lhs_kind)) {
                safe_out = safe_out &&
                           z3::bvadd_no_overflow(a, b, /*is_signed=*/true) &&
                           z3::bvadd_no_underflow(a, b);
            }
            return {lhs_kind, a + b};
        case BinaryOp::Sub:
            if (width == 0u) {
                return {};
            }
            if (check_signed_overflow && is_signed_int(lhs_kind)) {
                safe_out = safe_out &&
                           z3::bvsub_no_overflow(a, b) &&
                           z3::bvsub_no_underflow(a, b, /*is_signed=*/true);
            }
            return {lhs_kind, a - b};
        case BinaryOp::Mul:
            if (width == 0u) {
                return {};
            }
            if (check_signed_overflow && is_signed_int(lhs_kind)) {
                safe_out = safe_out &&
                           z3::bvmul_no_overflow(a, b, /*is_signed=*/true) &&
                           z3::bvmul_no_underflow(a, b);
            }
            return {lhs_kind, a * b};
        case BinaryOp::Div: {
            if (width == 0u) {
                return {};
            }
            const z3::expr zero = ctx.bv_val(0, width);
            safe_out = safe_out && (b != zero);
            if (is_signed_int(lhs_kind)) {
                safe_out = safe_out && z3::bvsdiv_no_overflow(a, b);
            }
            return {lhs_kind,
                    is_unsigned ? z3::expr(ctx, Z3_mk_bvudiv(ctx, a, b))
                                : z3::expr(ctx, Z3_mk_bvsdiv(ctx, a, b))};
        }
        case BinaryOp::Rem: {
            if (width == 0u) {
                return {};
            }
            const z3::expr zero = ctx.bv_val(0, width);
            safe_out = safe_out && (b != zero);
            if (is_signed_int(lhs_kind)) {
                safe_out = safe_out && z3::bvsdiv_no_overflow(a, b);
            }
            return {lhs_kind,
                    is_unsigned ? z3::expr(ctx, Z3_mk_bvurem(ctx, a, b))
                                : z3::expr(ctx, Z3_mk_bvsrem(ctx, a, b))};
        }
        case BinaryOp::BitAnd:
            if (width == 0u) {
                return {};
            }
            return {lhs_kind, a & b};
        case BinaryOp::BitOr:
            if (width == 0u) {
                return {};
            }
            return {lhs_kind, a | b};
        case BinaryOp::BitXor:
            if (width == 0u) {
                return {};
            }
            return {lhs_kind, a ^ b};
        case BinaryOp::Shl:
        case BinaryOp::Shr: {
            if (width == 0u) {
                return {};
            }
            const z3::expr w_val = ctx.bv_val(width, width);
            const z3::expr in_range =
                is_unsigned
                    ? z3::ult(b, w_val)
                    : (z3::sge(b, ctx.bv_val(0, width)) && z3::slt(b, w_val));
            safe_out = safe_out && in_range;
            if (op == BinaryOp::Shl) {
                return {lhs_kind, z3::shl(a, b)};
            }
            return {lhs_kind, is_unsigned ? z3::lshr(a, b) : z3::ashr(a, b)};
        }
        case BinaryOp::Eq:
            return {TypeKind::Bool, a == b};
        case BinaryOp::Neq:
            return {TypeKind::Bool, a != b};
        case BinaryOp::Lt:
            if (width == 0u) {
                return {};
            }
            return {TypeKind::Bool, is_unsigned ? z3::ult(a, b) : z3::slt(a, b)};
        case BinaryOp::Lte:
            if (width == 0u) {
                return {};
            }
            return {TypeKind::Bool, is_unsigned ? z3::ule(a, b) : z3::sle(a, b)};
        case BinaryOp::Gt:
            if (width == 0u) {
                return {};
            }
            return {TypeKind::Bool, is_unsigned ? z3::ugt(a, b) : z3::sgt(a, b)};
        case BinaryOp::Gte:
            if (width == 0u) {
                return {};
            }
            return {TypeKind::Bool, is_unsigned ? z3::uge(a, b) : z3::sge(a, b)};
        case BinaryOp::And:
        case BinaryOp::Or:
            break;
    }
    return {};
}

// IEEE-754 bitcast in Z3 FP/BV theory.
// In SMT-LIB2 FP theory, all NaN bit patterns collapse into a single canonical NaN value,
// so raw Z3_mk_fpa_to_ieee_bv(NaN) would unsoundly equate distinct NaN payloads (and leave
// NaN bits unconstrained). For float->uint bitcasts, branch on Z3_mk_fpa_is_nan and return
// a fresh bitvector constrained to a valid IEEE-754 NaN bit pattern.
inline Z3ScalarEvalResult z3_eval_bitcast_scalar(z3::context& ctx,
                                                 TypeKind src_kind,
                                                 TypeKind dst_kind,
                                                 const z3::expr& op,
                                                 z3::expr& pc_out,
                                                 z3::expr* extra_pc_out,
                                                 uint64_t& fresh_counter) {
    if (src_kind == TypeKind::F64 && dst_kind == TypeKind::U64) {
        const std::string nan_name = "__bitcast_nan64_" + std::to_string(++fresh_counter);
        const z3::expr nan_bv = ctx.bv_const(nan_name.c_str(), 64);
        const z3::expr exp_mask = ctx.bv_val(uint64_t{0x7ff0000000000000ULL}, 64u);
        const z3::expr mant_mask = ctx.bv_val(uint64_t{0x000fffffffffffffULL}, 64u);
        const z3::expr zero64 = ctx.bv_val(uint64_t{0ULL}, 64u);
        const z3::expr is_valid_nan_bv =
            ((nan_bv & exp_mask) == exp_mask) && ((nan_bv & mant_mask) != zero64);
        pc_out = pc_out && is_valid_nan_bv;
        if (extra_pc_out != nullptr) {
            *extra_pc_out = (*extra_pc_out) && is_valid_nan_bv;
        }
        const z3::expr is_nan(ctx, Z3_mk_fpa_is_nan(ctx, op));
        const z3::expr ieee_bv(ctx, Z3_mk_fpa_to_ieee_bv(ctx, op));
        return {TypeKind::U64, z3::ite(is_nan, nan_bv, ieee_bv)};
    }
    if (src_kind == TypeKind::F32 && dst_kind == TypeKind::U32) {
        const std::string nan_name = "__bitcast_nan32_" + std::to_string(++fresh_counter);
        const z3::expr nan_bv = ctx.bv_const(nan_name.c_str(), 32);
        const z3::expr exp_mask = ctx.bv_val(0x7f800000u, 32);
        const z3::expr mant_mask = ctx.bv_val(0x007fffffu, 32);
        const z3::expr zero32 = ctx.bv_val(0u, 32);
        const z3::expr is_valid_nan_bv =
            ((nan_bv & exp_mask) == exp_mask) && ((nan_bv & mant_mask) != zero32);
        pc_out = pc_out && is_valid_nan_bv;
        if (extra_pc_out != nullptr) {
            *extra_pc_out = (*extra_pc_out) && is_valid_nan_bv;
        }
        const z3::expr is_nan(ctx, Z3_mk_fpa_is_nan(ctx, op));
        const z3::expr ieee_bv(ctx, Z3_mk_fpa_to_ieee_bv(ctx, op));
        return {TypeKind::U32, z3::ite(is_nan, nan_bv, ieee_bv)};
    }
    if (src_kind == TypeKind::U64 && dst_kind == TypeKind::F64) {
        const z3::sort fp64(ctx, Z3_mk_fpa_sort_64(ctx));
        return {TypeKind::F64, z3::expr(ctx, Z3_mk_fpa_to_fp_bv(ctx, op, fp64))};
    }
    if (src_kind == TypeKind::U32 && dst_kind == TypeKind::F32) {
        const z3::sort fp32(ctx, Z3_mk_fpa_sort_32(ctx));
        return {TypeKind::F32, z3::expr(ctx, Z3_mk_fpa_to_fp_bv(ctx, op, fp32))};
    }
    return {};
}

}  // namespace telos::detail
