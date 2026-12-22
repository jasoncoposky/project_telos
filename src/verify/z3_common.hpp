#pragma once

#include "telos/ir.hpp"

#include "dendron/synth.hpp"

#include <nlohmann/json.hpp>
#include <z3++.h>

#include <chrono>
#include <cstdint>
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
};

inline std::unordered_map<std::string, CalleeContract> build_callee_table(const TelosModule& mod) {
    std::unordered_map<std::string, CalleeContract> callees;
    callees.reserve(mod.externs.size() + mod.functions.size());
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
            });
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
            if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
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
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                if (node.operand) {
                    collect_mut_borrowed_outer_vars_expr(
                        *node.operand, outer_names, local_scopes, modified);
                }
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
            return ctx.bv_const(name.c_str(), 32);
        case TypeKind::I64:
            return ctx.bv_const(name.c_str(), 64);
        case TypeKind::U8:
            return ctx.bv_const(name.c_str(), 8);
        case TypeKind::StrZ:
            return ctx.bv_const(name.c_str(), 64);
        default:
            return std::nullopt;
    }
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
        case TypeKind::StrZ: {
            uint64_t u = 0;
            if (val.is_numeral_u64(u)) {
                return u;
            }
            return val.to_string();
        }
        default:
            return nullptr;
    }
}

}  // namespace telos::detail
