#include "telos/test_engine.hpp"

#include <nlohmann/json.hpp>
#include <z3++.h>

#include <algorithm>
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

namespace telos {

namespace {

using dendron::ErrorCode;
using dendron::synth::RepairDiagnostic;
using dendron::synth::SynthStage;

std::string sanitize_ident(std::string_view s) {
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

std::string sanitize_path_id(std::string_view s) {
    std::string out;
    out.reserve(s.size());
    for (char c : s) {
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
            (c >= '0' && c <= '9') || c == '_' || c == ':' || c == '-') {
            out.push_back(c);
        } else {
            out.push_back('_');
        }
    }
    return out;
}

RepairDiagnostic make_test_diag(std::string code,
                                std::string json_path,
                                std::string message,
                                std::string expected,
                                std::string actual,
                                std::string witness_json = {}) {
    RepairDiagnostic d;
    d.stage = SynthStage::FormalProof;
    d.error_code = ErrorCode::DomainValidationFailed;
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

std::unordered_map<std::string, CalleeContract> build_callee_table(const TelosModule& mod) {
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

void collect_modified_outer_vars_block(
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
                    local_scopes.back().insert(node.name);
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    if (!is_shadowed(node.name) && outer_names.contains(node.name)) {
                        modified.insert(node.name);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    collect_modified_outer_vars_block(
                        node.then_body, outer_names, local_scopes, modified);
                    collect_modified_outer_vars_block(
                        node.else_body, outer_names, local_scopes, modified);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    collect_modified_outer_vars_block(
                        node.body, outer_names, local_scopes, modified);
                }
            },
            s.node);
    }
    local_scopes.pop_back();
}

struct SymVal {
    TelosType type{TypeKind::Void};
    std::optional<z3::expr> expr;
};

struct SymEnv {
    std::vector<std::unordered_map<std::string, SymVal>> scopes;

    void push_scope() { scopes.emplace_back(); }
    void pop_scope() { scopes.pop_back(); }

    const SymVal* lookup(const std::string& name) const {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) {
                return &found->second;
            }
        }
        return nullptr;
    }

    bool assign(const std::string& name, SymVal val) {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) {
                found->second = std::move(val);
                return true;
            }
        }
        return false;
    }

    std::unordered_set<std::string> all_names() const {
        std::unordered_set<std::string> out;
        for (const auto& sc : scopes) {
            for (const auto& [k, _] : sc) {
                out.insert(k);
            }
        }
        return out;
    }
};

class Z3EvalContext {
public:
    Z3EvalContext(const std::unordered_map<std::string, CalleeContract>& callees,
                  unsigned timeout_ms)
        : callees_(callees), ctx_(), solver_(ctx_) {
        z3::params p(ctx_);
        p.set("timeout", timeout_ms);
        solver_.set(p);
    }

    z3::context& ctx() noexcept { return ctx_; }
    z3::solver& solver() noexcept { return solver_; }

    SymVal make_fresh_sym(const std::string& prefix, TelosType type) {
        const std::string sym_name = prefix + "_" + std::to_string(++fresh_counter_);
        switch (type.kind) {
            case TypeKind::Bool:
                return SymVal{type, ctx_.bool_const(sym_name.c_str())};
            case TypeKind::I32:
                return SymVal{type, ctx_.bv_const(sym_name.c_str(), 32)};
            case TypeKind::I64:
                return SymVal{type, ctx_.bv_const(sym_name.c_str(), 64)};
            case TypeKind::U8:
                return SymVal{type, ctx_.bv_const(sym_name.c_str(), 8)};
            case TypeKind::StrZ:
                return SymVal{type, ctx_.bv_const(sym_name.c_str(), 64)};
            default:
                return SymVal{TelosType{TypeKind::Void}, std::nullopt};
        }
    }

    z3::expr intern_str_lit(const std::string& s) {
        auto it = str_handles_.find(s);
        if (it != str_handles_.end()) {
            return ctx_.bv_val(it->second, 64);
        }
        const uint64_t handle = ++next_str_handle_;
        str_handles_.emplace(s, handle);
        handle_to_str_.emplace(handle, s);
        return ctx_.bv_val(handle, 64);
    }

    std::string resolve_str_handle(uint64_t handle) const {
        if (auto it = handle_to_str_.find(handle); it != handle_to_str_.end()) {
            return it->second;
        }
        return "telos_test";
    }

    // Safe concrete literal evaluation with zero C++ signed-overflow UB (handles INT32_MIN / INT64_MIN).
    std::optional<SymVal> eval_literal_to_z3(const Expr& expr, TelosType expected_type) {
        if (const auto* lit_b = std::get_if<Expr::LitBool>(&expr.node)) {
            if (expected_type.kind != TypeKind::Bool) {
                return std::nullopt;
            }
            return SymVal{expected_type, ctx_.bool_val(lit_b->value)};
        }
        if (const auto* lit_i32 = std::get_if<Expr::LitI32>(&expr.node)) {
            if (expected_type.kind == TypeKind::I32) {
                const uint32_t bits = static_cast<uint32_t>(lit_i32->value);
                return SymVal{expected_type, ctx_.bv_val(bits, 32)};
            }
            if (expected_type.kind == TypeKind::U8) {
                if (lit_i32->value < 0 || lit_i32->value > 255) {
                    return std::nullopt;
                }
                const uint32_t bits = static_cast<uint32_t>(lit_i32->value);
                return SymVal{expected_type, ctx_.bv_val(bits, 8)};
            }
            return std::nullopt;
        }
        if (const auto* lit_i64 = std::get_if<Expr::LitI64>(&expr.node)) {
            if (expected_type.kind != TypeKind::I64) {
                return std::nullopt;
            }
            const uint64_t bits = static_cast<uint64_t>(lit_i64->value);
            return SymVal{expected_type, ctx_.bv_val(bits, 64)};
        }
        if (const auto* lit_s = std::get_if<Expr::LitStrZ>(&expr.node)) {
            if (expected_type.kind != TypeKind::StrZ) {
                return std::nullopt;
            }
            return SymVal{expected_type, intern_str_lit(lit_s->value)};
        }
        if (const auto* unary = std::get_if<Expr::Unary>(&expr.node)) {
            if (unary->op == UnaryOp::Neg && unary->operand != nullptr) {
                if (const auto* inner_i32 = std::get_if<Expr::LitI32>(&unary->operand->node)) {
                    if (expected_type.kind != TypeKind::I32) {
                        return std::nullopt;
                    }
                    const uint32_t neg_bits = 0u - static_cast<uint32_t>(inner_i32->value);
                    return SymVal{expected_type, ctx_.bv_val(neg_bits, 32)};
                }
                if (const auto* inner_i64 = std::get_if<Expr::LitI64>(&unary->operand->node)) {
                    if (expected_type.kind != TypeKind::I64) {
                        return std::nullopt;
                    }
                    const uint64_t neg_bits = 0ULL - static_cast<uint64_t>(inner_i64->value);
                    return SymVal{expected_type, ctx_.bv_val(neg_bits, 64)};
                }
            }
        }
        return std::nullopt;
    }

    SymVal eval_expr(const Expr& expr, const SymEnv& env, z3::expr& extra_pc) {
        return std::visit(
            [&](const auto& node) -> SymVal {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool>) {
                    return SymVal{TelosType{TypeKind::Bool}, ctx_.bool_val(node.value)};
                } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                    return SymVal{TelosType{TypeKind::I32},
                                  ctx_.bv_val(static_cast<uint32_t>(node.value), 32)};
                } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                    return SymVal{TelosType{TypeKind::I64},
                                  ctx_.bv_val(static_cast<uint64_t>(node.value), 64)};
                } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                    return SymVal{TelosType{TypeKind::StrZ}, intern_str_lit(node.value)};
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    if (const SymVal* found = env.lookup(node.name)) {
                        return *found;
                    }
                    return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (node.operand == nullptr) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    const SymVal op = eval_expr(*node.operand, env, extra_pc);
                    if (!op.expr.has_value()) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    if (node.op == UnaryOp::Not) {
                        return SymVal{TelosType{TypeKind::Bool}, !(*op.expr)};
                    }
                    return SymVal{op.type, -(*op.expr)};
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (node.lhs == nullptr || node.rhs == nullptr) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    if (node.op == BinaryOp::And) {
                        const SymVal lhs = eval_expr(*node.lhs, env, extra_pc);
                        if (!lhs.expr.has_value()) {
                            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                        z3::expr rhs_extra = ctx_.bool_val(true);
                        const SymVal rhs = eval_expr(*node.rhs, env, rhs_extra);
                        if (!rhs.expr.has_value()) {
                            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                        if (!rhs_extra.is_true()) {
                            extra_pc = extra_pc && z3::implies(*lhs.expr, rhs_extra);
                        }
                        return SymVal{TelosType{TypeKind::Bool}, (*lhs.expr) && (*rhs.expr)};
                    }
                    if (node.op == BinaryOp::Or) {
                        const SymVal lhs = eval_expr(*node.lhs, env, extra_pc);
                        if (!lhs.expr.has_value()) {
                            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                        z3::expr rhs_extra = ctx_.bool_val(true);
                        const SymVal rhs = eval_expr(*node.rhs, env, rhs_extra);
                        if (!rhs.expr.has_value()) {
                            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                        if (!rhs_extra.is_true()) {
                            extra_pc = extra_pc && z3::implies(!(*lhs.expr), rhs_extra);
                        }
                        return SymVal{TelosType{TypeKind::Bool}, (*lhs.expr) || (*rhs.expr)};
                    }

                    const SymVal lhs = eval_expr(*node.lhs, env, extra_pc);
                    const SymVal rhs = eval_expr(*node.rhs, env, extra_pc);
                    if (!lhs.expr.has_value() || !rhs.expr.has_value()) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    const z3::expr& a = *lhs.expr;
                    const z3::expr& b = *rhs.expr;
                    const bool is_unsigned = (lhs.type.kind == TypeKind::U8);

                    switch (node.op) {
                        case BinaryOp::Add:
                            return SymVal{lhs.type, a + b};
                        case BinaryOp::Sub:
                            return SymVal{lhs.type, a - b};
                        case BinaryOp::Mul:
                            return SymVal{lhs.type, a * b};
                        case BinaryOp::Div: {
                            const unsigned width =
                                (lhs.type.kind == TypeKind::I64)
                                    ? 64u
                                    : ((lhs.type.kind == TypeKind::U8) ? 8u : 32u);
                            const z3::expr zero = ctx_.bv_val(0, width);
                            extra_pc = extra_pc && (b != zero);
                            if (!is_unsigned) {
                                extra_pc = extra_pc && z3::bvsdiv_no_overflow(a, b);
                            }
                            if (is_unsigned) {
                                return SymVal{lhs.type,
                                              z3::expr(ctx_, Z3_mk_bvudiv(ctx_, a, b))};
                            }
                            return SymVal{lhs.type, z3::expr(ctx_, Z3_mk_bvsdiv(ctx_, a, b))};
                        }
                        case BinaryOp::Eq:
                            return SymVal{TelosType{TypeKind::Bool}, a == b};
                        case BinaryOp::Neq:
                            return SymVal{TelosType{TypeKind::Bool}, a != b};
                        case BinaryOp::Lt:
                            return SymVal{TelosType{TypeKind::Bool},
                                          is_unsigned ? z3::ult(a, b) : z3::slt(a, b)};
                        case BinaryOp::Lte:
                            return SymVal{TelosType{TypeKind::Bool},
                                          is_unsigned ? z3::ule(a, b) : z3::sle(a, b)};
                        case BinaryOp::Gt:
                            return SymVal{TelosType{TypeKind::Bool},
                                          is_unsigned ? z3::ugt(a, b) : z3::sgt(a, b)};
                        case BinaryOp::Gte:
                            return SymVal{TelosType{TypeKind::Bool},
                                          is_unsigned ? z3::uge(a, b) : z3::sge(a, b)};
                        case BinaryOp::And:
                        case BinaryOp::Or:
                            break;
                    }
                    return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    std::vector<SymVal> arg_vals;
                    arg_vals.reserve(node.args.size());
                    for (const auto& arg : node.args) {
                        arg_vals.push_back(eval_expr(arg, env, extra_pc));
                    }

                    const auto it = callees_.find(node.callee_id);
                    if (it == callees_.end()) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    const CalleeContract& callee = it->second;
                    SymVal ret_sym =
                        make_fresh_sym("ret_" + sanitize_ident(callee.id), callee.ret_type);

                    if (active_callees_.contains(callee.id)) {
                        return ret_sym;
                    }

                    struct ActiveGuard {
                        std::unordered_set<std::string>& set;
                        std::string id;
                        ~ActiveGuard() { set.erase(id); }
                    };
                    active_callees_.insert(callee.id);
                    ActiveGuard guard{active_callees_, callee.id};

                    SymEnv callee_env;
                    callee_env.push_scope();
                    const size_t n_params = std::min(callee.params->size(), arg_vals.size());
                    for (size_t k = 0; k < n_params; ++k) {
                        callee_env.scopes.back().emplace((*callee.params)[k].name, arg_vals[k]);
                    }
                    if (callee.ret_type.kind != TypeKind::Void && ret_sym.expr.has_value()) {
                        callee_env.scopes.back().emplace("result", ret_sym);
                    }

                    for (const auto& ens_e : *callee.ensures_exprs) {
                        z3::expr nested_extra = ctx_.bool_val(true);
                        const SymVal ev = eval_expr(ens_e, callee_env, nested_extra);
                        if (!nested_extra.is_true()) {
                            extra_pc = extra_pc && nested_extra;
                        }
                        if (ev.expr.has_value()) {
                            extra_pc = extra_pc && *ev.expr;
                        }
                    }

                    return ret_sym;
                }
            },
            expr.node);
    }

    z3::check_result check_sat(const z3::expr& formula) {
        solver_.push();
        solver_.add(formula);
        const z3::check_result cr = solver_.check();
        solver_.pop();
        return cr;
    }

private:
    const std::unordered_map<std::string, CalleeContract>& callees_;
    z3::context ctx_;
    z3::solver solver_;
    std::unordered_set<std::string> active_callees_;
    uint64_t fresh_counter_ = 0;
    uint64_t next_str_handle_ = 0;
    std::unordered_map<std::string, uint64_t> str_handles_;
    std::unordered_map<uint64_t, std::string> handle_to_str_;
};

// ============================================================================
// T |= S Audit for all TestDecls
// ============================================================================

void audit_tests_against_contracts(
    const TelosModule& mod,
    const std::unordered_map<std::string, CalleeContract>& callees,
    unsigned timeout_ms,
    TestAuditResult& out) {
    std::unordered_map<std::string, const FuncDecl*> fn_by_id;
    fn_by_id.reserve(mod.functions.size());
    for (const auto& fn : mod.functions) {
        fn_by_id.emplace(fn.id, &fn);
    }

    for (size_t i = 0; i < mod.tests.size(); ++i) {
        const TestDecl& test = mod.tests[i];
        const std::string t_path = "$.tests[" + std::to_string(i) + "]";
        ++out.tests_audited;

        const auto fn_it = fn_by_id.find(test.target_fn_id);
        if (fn_it == fn_by_id.end()) {
            continue;
        }
        const FuncDecl& target_fn = *fn_it->second;
        if (test.args.size() != target_fn.params.size()) {
            continue;
        }

        Z3EvalContext z3ctx(callees, timeout_ms);
        SymEnv concrete_env;
        concrete_env.push_scope();

        bool all_args_ok = true;
        for (size_t k = 0; k < target_fn.params.size(); ++k) {
            auto arg_val = z3ctx.eval_literal_to_z3(test.args[k], target_fn.params[k].type);
            if (!arg_val.has_value()) {
                all_args_ok = false;
                break;
            }
            concrete_env.scopes.back().emplace(target_fn.params[k].name, std::move(*arg_val));
        }
        if (!all_args_ok) {
            continue;
        }

        // 1. Check test args satisfy requires_exprs
        bool requires_ok = true;
        if (!target_fn.requires_exprs.empty()) {
            z3::expr extra_pc = z3ctx.ctx().bool_val(true);
            z3::expr req_conj = z3ctx.ctx().bool_val(true);
            bool req_eval_ok = true;
            for (const auto& req_e : target_fn.requires_exprs) {
                const SymVal rv = z3ctx.eval_expr(req_e, concrete_env, extra_pc);
                if (!rv.expr.has_value()) {
                    req_eval_ok = false;
                    requires_ok = false;
                    out.diagnostics.push_back(make_test_diag(
                        "TestContractEvalError",
                        t_path,
                        "Failed to evaluate precondition expression while auditing test '" +
                            test.id + "' for function '" + target_fn.name + "'",
                        "evaluable boolean precondition expression",
                        test.id));
                    break;
                }
                req_conj = req_conj && *rv.expr;
            }

            if (req_eval_ok) {
                const z3::check_result cr = z3ctx.check_sat(extra_pc && req_conj);
                if (cr == z3::unsat) {
                    requires_ok = false;
                    out.diagnostics.push_back(make_test_diag(
                        "TestViolatesPrecondition",
                        t_path,
                        "Test '" + test.id + "' arguments violate precondition(s) of function '" +
                            target_fn.name + "' (" + target_fn.id + ")",
                        "arguments satisfy all requires preconditions",
                        test.id));
                } else if (cr == z3::unknown) {
                    requires_ok = false;
                    out.diagnostics.push_back(make_test_diag(
                        "ProofTimeout",
                        t_path,
                        "Z3 solver returned unknown while checking preconditions for test '" +
                            test.id + "'",
                        "decidable test precondition check",
                        "unknown"));
                }
            }
        }

        // 2. Check test expected_ret is consistent with ensures_exprs
        if (requires_ok && !target_fn.ensures_exprs.empty()) {
            SymEnv ens_env = concrete_env;
            bool ret_ok = true;
            if (target_fn.ret_type.kind != TypeKind::Void) {
                if (!test.expected_ret.has_value()) {
                    ret_ok = false;
                } else {
                    auto ret_val = z3ctx.eval_literal_to_z3(*test.expected_ret, target_fn.ret_type);
                    if (!ret_val.has_value()) {
                        ret_ok = false;
                    } else {
                        ens_env.scopes.back().emplace("result", std::move(*ret_val));
                    }
                }
            }
            if (ret_ok) {
                z3::expr extra_pc = z3ctx.ctx().bool_val(true);
                z3::expr ens_conj = z3ctx.ctx().bool_val(true);
                bool ens_eval_ok = true;
                for (const auto& ens_e : target_fn.ensures_exprs) {
                    const SymVal ev = z3ctx.eval_expr(ens_e, ens_env, extra_pc);
                    if (!ev.expr.has_value()) {
                        ens_eval_ok = false;
                        out.diagnostics.push_back(make_test_diag(
                            "TestContractEvalError",
                            t_path,
                            "Failed to evaluate postcondition expression while auditing test '" +
                                test.id + "' for function '" + target_fn.name + "'",
                            "evaluable boolean postcondition expression",
                            test.id));
                        break;
                    }
                    ens_conj = ens_conj && *ev.expr;
                }

                if (ens_eval_ok) {
                    const z3::check_result cr = z3ctx.check_sat(extra_pc && ens_conj);
                    if (cr == z3::unsat) {
                        out.diagnostics.push_back(make_test_diag(
                            "TestContradictsPostcondition",
                            t_path,
                            "Test '" + test.id +
                                "' expected return value contradicts postcondition(s) of function '" +
                                target_fn.name + "' (" + target_fn.id + ")",
                            "expected_ret satisfies all ensures postconditions",
                            test.id));
                    } else if (cr == z3::unknown) {
                        out.diagnostics.push_back(make_test_diag(
                            "ProofTimeout",
                            t_path,
                            "Z3 solver returned unknown while checking postconditions for test '" +
                                test.id + "'",
                            "decidable test postcondition check",
                            "unknown"));
                    }
                }
            }
        }
    }
}

// ============================================================================
// Per-Function Feasible CFG Path Enumeration & Coverage Analyzer
// ============================================================================

class FunctionPathAnalyzer {
public:
    FunctionPathAnalyzer(const FuncDecl& fn,
                         size_t fn_idx,
                         const std::vector<const TestDecl*>& fn_tests,
                         const std::unordered_map<std::string, CalleeContract>& callees,
                         bool require_path_complete,
                         unsigned timeout_ms,
                         PathCoverageReport& coverage,
                         std::vector<RepairDiagnostic>& diagnostics)
        : fn_(fn),
          fn_idx_(fn_idx),
          fn_path_("$.functions[" + std::to_string(fn_idx) + "]"),
          fn_tests_(fn_tests),
          require_path_complete_(require_path_complete),
          z3ctx_(callees, timeout_ms),
          coverage_(coverage),
          diagnostics_(diagnostics) {}

    void run() {
        SymEnv entry_env;
        entry_env.push_scope();
        entry_params_.reserve(fn_.params.size());
        for (const auto& param : fn_.params) {
            SymVal sv =
                z3ctx_.make_fresh_sym("p_" + sanitize_ident(param.name), param.type);
            entry_env.scopes.back().emplace(param.name, sv);
            entry_params_.push_back(std::move(sv));
        }

        // Conjunction of function preconditions
        z3::expr req_pc = z3ctx_.ctx().bool_val(true);
        z3::expr req_extra = z3ctx_.ctx().bool_val(true);
        for (const auto& req_e : fn_.requires_exprs) {
            const SymVal rv = z3ctx_.eval_expr(req_e, entry_env, req_extra);
            if (rv.expr.has_value()) {
                req_pc = req_pc && *rv.expr;
            }
        }
        req_pc = req_pc && req_extra;

        const z3::check_result req_cr = z3ctx_.check_sat(req_pc);
        if (req_cr == z3::unsat) {
            return;
        }
        if (req_cr == z3::unknown) {
            if (require_path_complete_) {
                diagnostics_.push_back(make_test_diag(
                    "ProofTimeout",
                    fn_path_,
                    "Z3 solver returned unknown while enumerating feasible paths for function '" +
                        fn_.name + "'",
                    "decidable path feasibility",
                    "unknown"));
            }
            return;
        }

        std::vector<BlockFrame> frames;
        frames.push_back(BlockFrame{&fn_.body, 0, false, nullptr});
        explore(std::move(frames), std::move(entry_env), req_pc, "");
    }

private:
    struct BlockFrame {
        const std::vector<Stmt>* stmts = nullptr;
        size_t next_idx = 0;
        bool pop_scope_on_exit = false;
        const Stmt::While* after_while_body = nullptr;
    };

    void record_feasible_path(const z3::expr& pc, const std::string& tag) {
        if (fn_paths_found_ >= kMaxSynthPathsPerFn) {
            return;
        }

        auto& solver = z3ctx_.solver();
        solver.push();
        solver.add(pc);
        const z3::check_result cr = solver.check();

        if (cr == z3::unknown) {
            solver.pop();
            if (require_path_complete_) {
                diagnostics_.push_back(make_test_diag(
                    "ProofTimeout",
                    fn_path_,
                    "Z3 solver returned unknown while solving witness for path '" + fn_.id + ":" +
                        (tag.empty() ? std::string("R") : tag) + "'",
                    "decidable path witness",
                    "unknown"));
            }
            return;
        }
        if (cr != z3::sat) {
            solver.pop();
            return;
        }

        const z3::model model = solver.get_model();
        solver.pop();

        // Build unique deterministic path_id
        const std::string base_tag = tag.empty() ? "R" : tag;
        std::string path_id = fn_.id + ":" + base_tag;
        if (!seen_path_ids_.insert(path_id).second) {
            size_t suffix = 2;
            while (!seen_path_ids_.insert(path_id + "_" + std::to_string(suffix)).second) {
                ++suffix;
            }
            path_id += "_" + std::to_string(suffix);
        }

        // Extract concrete witness_args & witness_json
        FeasiblePathRecord rec;
        rec.path_id = path_id;
        rec.function_id = fn_.id;
        rec.witness_args.reserve(fn_.params.size());

        nlohmann::ordered_json wj = nlohmann::ordered_json::object();
        bool witness_ok = true;
        for (size_t k = 0; k < fn_.params.size(); ++k) {
            const auto& param = fn_.params[k];
            const auto& sv = entry_params_[k];
            if (!sv.expr.has_value()) {
                witness_ok = false;
                break;
            }
            const z3::expr val = model.eval(*sv.expr, /*model_completion=*/true);
            switch (param.type.kind) {
                case TypeKind::Bool: {
                    if (!val.is_true() && !val.is_false()) {
                        witness_ok = false;
                        break;
                    }
                    const bool b = val.is_true();
                    rec.witness_args.push_back(Expr::make_bool(b));
                    wj[param.name] = b;
                    break;
                }
                case TypeKind::I32: {
                    uint64_t u = 0;
                    if (!val.is_numeral_u64(u)) {
                        witness_ok = false;
                        break;
                    }
                    const int32_t v = static_cast<int32_t>(static_cast<uint32_t>(u));
                    rec.witness_args.push_back(Expr::make_i32(v));
                    wj[param.name] = v;
                    break;
                }
                case TypeKind::I64: {
                    uint64_t u = 0;
                    if (!val.is_numeral_u64(u)) {
                        witness_ok = false;
                        break;
                    }
                    const int64_t v = static_cast<int64_t>(u);
                    rec.witness_args.push_back(Expr::make_i64(v));
                    wj[param.name] = v;
                    break;
                }
                case TypeKind::U8: {
                    uint64_t u = 0;
                    if (!val.is_numeral_u64(u)) {
                        witness_ok = false;
                        break;
                    }
                    const uint8_t v = static_cast<uint8_t>(u & 0xFFu);
                    rec.witness_args.push_back(Expr::make_i32(static_cast<int32_t>(v)));
                    wj[param.name] = v;
                    break;
                }
                case TypeKind::StrZ: {
                    uint64_t u = 0;
                    if (!val.is_numeral_u64(u)) {
                        witness_ok = false;
                        break;
                    }
                    const std::string s = z3ctx_.resolve_str_handle(u);
                    rec.witness_args.push_back(Expr::make_str_z(s));
                    wj[param.name] = s;
                    break;
                }
                default:
                    witness_ok = false;
                    break;
            }
            if (!witness_ok) {
                break;
            }
        }
        if (!witness_ok) {
            if (require_path_complete_) {
                diagnostics_.push_back(make_test_diag(
                    "ProofTimeout",
                    fn_path_,
                    "Z3 returned non-concrete witness while solving path '" + path_id + "'",
                    "concrete model value for every parameter",
                    path_id));
            }
            return;
        }
        rec.witness_json = wj.dump();

        // Check which existing tests cover this feasible path
        for (const TestDecl* test : fn_tests_) {
            if (test->args.size() != fn_.params.size()) {
                continue;
            }
            z3::expr binding = z3ctx_.ctx().bool_val(true);
            bool args_valid = true;
            for (size_t k = 0; k < fn_.params.size(); ++k) {
                auto arg_z3 = z3ctx_.eval_literal_to_z3(test->args[k], fn_.params[k].type);
                if (!arg_z3.has_value() || !arg_z3->expr.has_value() ||
                    !entry_params_[k].expr.has_value()) {
                    args_valid = false;
                    break;
                }
                binding = binding && (*entry_params_[k].expr == *arg_z3->expr);
            }
            if (!args_valid) {
                continue;
            }
            if (z3ctx_.check_sat(pc && binding) == z3::sat) {
                rec.covered_by_test_ids.push_back(test->id);
            }
        }

        ++fn_paths_found_;
        if (rec.covered_by_test_ids.empty()) {
            if (require_path_complete_) {
                diagnostics_.push_back(make_test_diag(
                    "UncoveredFeasiblePath",
                    fn_path_,
                    "Feasible path '" + rec.path_id + "' of function '" + fn_.name +
                        "' is not covered by any test",
                    "all feasible paths covered by at least one test",
                    rec.path_id,
                    rec.witness_json));
            }
            coverage_.uncovered_paths.push_back(rec);
        }
        coverage_.paths.push_back(std::move(rec));
    }

    bool is_sat_or_timeout(const z3::expr& formula, const std::string& label) {
        const z3::check_result cr = z3ctx_.check_sat(formula);
        if (cr == z3::sat) {
            return true;
        }
        if (cr == z3::unknown && require_path_complete_) {
            diagnostics_.push_back(make_test_diag(
                "ProofTimeout",
                fn_path_,
                "Z3 solver returned unknown while checking feasibility of path '" + fn_.id + ":" +
                    label + "'",
                "decidable path feasibility",
                "unknown"));
        }
        return false;
    }

    static bool stmt_has_branch_or_loop(const Stmt& stmt) noexcept {
        if (std::holds_alternative<Stmt::If>(stmt.node) ||
            std::holds_alternative<Stmt::While>(stmt.node)) {
            return true;
        }
        return false;
    }

    static bool frames_have_remaining_branch_or_loop(const std::vector<BlockFrame>& frames) noexcept {
        for (const auto& f : frames) {
            if (f.stmts == nullptr) {
                continue;
            }
            for (size_t idx = f.next_idx; idx < f.stmts->size(); ++idx) {
                if (stmt_has_branch_or_loop((*f.stmts)[idx])) {
                    return true;
                }
            }
        }
        return false;
    }

    void explore(std::vector<BlockFrame> frames,
                 SymEnv env,
                 z3::expr pc,
                 const std::string& tag) {
        if (fn_paths_found_ >= kMaxSynthPathsPerFn) {
            return;
        }

        while (!frames.empty()) {
            if (fn_paths_found_ >= kMaxSynthPathsPerFn) {
                return;
            }

            BlockFrame& top = frames.back();
            if (top.next_idx >= top.stmts->size()) {
                const bool pop_sc = top.pop_scope_on_exit;
                const Stmt::While* after_while = top.after_while_body;
                frames.pop_back();
                if (pop_sc) {
                    env.pop_scope();
                }
                if (after_while != nullptr && !after_while->invariants.empty() &&
                    frames_have_remaining_branch_or_loop(frames)) {
                    // Transition from 1-iteration body exit to post-loop summary using loop
                    // invariants && !cond if satisfiable (so downstream branches are accurately
                    // modeled while preserving any arbitrary >= 1 iteration test coverage).
                    SymEnv exit_env = env;
                    const std::unordered_set<std::string> outer_names = exit_env.all_names();
                    std::vector<std::unordered_set<std::string>> local_scopes;
                    std::set<std::string> modified;
                    collect_modified_outer_vars_block(
                        after_while->body, outer_names, local_scopes, modified);
                    for (const auto& name : modified) {
                        if (const SymVal* cur = exit_env.lookup(name)) {
                            exit_env.assign(
                                name,
                                z3ctx_.make_fresh_sym("lexit_" + sanitize_ident(name), cur->type));
                        }
                    }

                    z3::expr exit_pc = pc;
                    z3::expr exit_extra = z3ctx_.ctx().bool_val(true);
                    for (const auto& inv : after_while->invariants) {
                        const SymVal iv = z3ctx_.eval_expr(inv, exit_env, exit_extra);
                        if (iv.expr.has_value()) {
                            exit_pc = exit_pc && *iv.expr;
                        }
                    }
                    const SymVal cond_exit =
                        z3ctx_.eval_expr(after_while->cond, exit_env, exit_extra);
                    if (cond_exit.expr.has_value()) {
                        exit_pc = exit_pc && !(*cond_exit.expr);
                    }
                    exit_pc = exit_pc && exit_extra;

                    if (z3ctx_.check_sat(exit_pc) == z3::sat) {
                        env = std::move(exit_env);
                        pc = exit_pc;
                    }
                }
                continue;
            }

            const Stmt& stmt = (*top.stmts)[top.next_idx++];

            if (const auto* let_s = std::get_if<Stmt::Let>(&stmt.node)) {
                z3::expr extra = z3ctx_.ctx().bool_val(true);
                SymVal val = let_s->init.has_value()
                                 ? z3ctx_.eval_expr(*let_s->init, env, extra)
                                 : z3ctx_.make_fresh_sym(
                                       "uninit_" + sanitize_ident(let_s->name), let_s->type);
                pc = pc && extra;
                env.scopes.back().insert_or_assign(let_s->name, std::move(val));
            } else if (const auto* assign_s = std::get_if<Stmt::Assign>(&stmt.node)) {
                z3::expr extra = z3ctx_.ctx().bool_val(true);
                SymVal val = z3ctx_.eval_expr(assign_s->value, env, extra);
                pc = pc && extra;
                env.assign(assign_s->name, std::move(val));
            } else if (const auto* expr_s = std::get_if<Stmt::ExprStmt>(&stmt.node)) {
                z3::expr extra = z3ctx_.ctx().bool_val(true);
                (void)z3ctx_.eval_expr(expr_s->expr, env, extra);
                pc = pc && extra;
            } else if (std::holds_alternative<Stmt::Return>(stmt.node)) {
                const auto& ret_s = std::get<Stmt::Return>(stmt.node);
                if (ret_s.value.has_value()) {
                    z3::expr extra = z3ctx_.ctx().bool_val(true);
                    (void)z3ctx_.eval_expr(*ret_s.value, env, extra);
                    pc = pc && extra;
                }
                record_feasible_path(pc, tag);
                return;
            } else if (const auto* if_s = std::get_if<Stmt::If>(&stmt.node)) {
                z3::expr extra = z3ctx_.ctx().bool_val(true);
                const SymVal cond_v = z3ctx_.eval_expr(if_s->cond, env, extra);
                pc = pc && extra;
                if (!cond_v.expr.has_value()) {
                    continue;
                }
                const z3::expr c = *cond_v.expr;

                // Fork Then (T)
                const z3::expr then_pc = pc && c;
                if (fn_paths_found_ < kMaxSynthPathsPerFn &&
                    is_sat_or_timeout(then_pc, tag + "T")) {
                    auto then_frames = frames;
                    auto then_env = env;
                    then_env.push_scope();
                    then_frames.push_back(BlockFrame{&if_s->then_body, 0, true, nullptr});
                    explore(std::move(then_frames), std::move(then_env), then_pc, tag + "T");
                }

                // Fork Else (F)
                const z3::expr else_pc = pc && !c;
                if (fn_paths_found_ < kMaxSynthPathsPerFn &&
                    is_sat_or_timeout(else_pc, tag + "F")) {
                    auto else_frames = frames;
                    auto else_env = env;
                    else_env.push_scope();
                    else_frames.push_back(BlockFrame{&if_s->else_body, 0, true, nullptr});
                    explore(std::move(else_frames), std::move(else_env), else_pc, tag + "F");
                }
                return;
            } else if (const auto* while_s = std::get_if<Stmt::While>(&stmt.node)) {
                z3::expr extra = z3ctx_.ctx().bool_val(true);
                const SymVal cond_v = z3ctx_.eval_expr(while_s->cond, env, extra);
                pc = pc && extra;
                if (!cond_v.expr.has_value()) {
                    continue;
                }
                const z3::expr c = *cond_v.expr;

                // Fork L0 (0-iteration loop skip)
                const z3::expr l0_pc = pc && !c;
                if (fn_paths_found_ < kMaxSynthPathsPerFn &&
                    is_sat_or_timeout(l0_pc, tag + "L0")) {
                    auto l0_frames = frames;
                    auto l0_env = env;
                    explore(std::move(l0_frames), std::move(l0_env), l0_pc, tag + "L0");
                }

                // Fork L1 (>= 1-iteration loop entry, unrolling body once)
                const z3::expr l1_pc = pc && c;
                if (fn_paths_found_ < kMaxSynthPathsPerFn &&
                    is_sat_or_timeout(l1_pc, tag + "L1")) {
                    auto l1_frames = frames;
                    auto l1_env = env;
                    l1_env.push_scope();
                    l1_frames.push_back(BlockFrame{&while_s->body, 0, true, while_s});
                    explore(std::move(l1_frames), std::move(l1_env), l1_pc, tag + "L1");
                }
                return;
            }
        }

        // Reached implicit fallthrough at end of function (e.g., Void function without Return)
        record_feasible_path(pc, tag);
    }

    const FuncDecl& fn_;
    size_t fn_idx_;
    std::string fn_path_;
    const std::vector<const TestDecl*>& fn_tests_;
    bool require_path_complete_ = false;
    Z3EvalContext z3ctx_;
    PathCoverageReport& coverage_;
    std::vector<RepairDiagnostic>& diagnostics_;

    std::vector<SymVal> entry_params_;
    std::unordered_set<std::string> seen_path_ids_;
    size_t fn_paths_found_ = 0;
};

PathCoverageReport analyze_path_coverage(
    const TelosModule& mod,
    const std::unordered_map<std::string, CalleeContract>& callees,
    std::string_view fn_filter,
    bool require_path_complete,
    unsigned timeout_ms,
    std::vector<RepairDiagnostic>& diagnostics) {
    PathCoverageReport report;

    std::unordered_map<std::string, std::vector<const TestDecl*>> tests_by_fn;
    for (const auto& t : mod.tests) {
        tests_by_fn[t.target_fn_id].push_back(&t);
    }
    const std::vector<const TestDecl*> empty_tests;

    for (size_t i = 0; i < mod.functions.size(); ++i) {
        const FuncDecl& fn = mod.functions[i];
        if (!fn_filter.empty() && fn.id != fn_filter && fn.name != fn_filter) {
            continue;
        }
        const auto it = tests_by_fn.find(fn.id);
        const auto& fn_tests = (it != tests_by_fn.end()) ? it->second : empty_tests;

        FunctionPathAnalyzer analyzer(
            fn, i, fn_tests, callees, require_path_complete, timeout_ms, report, diagnostics);
        analyzer.run();
    }

    report.total_feasible_paths = report.paths.size();
    report.covered_paths = report.paths.size() - report.uncovered_paths.size();
    report.coverage_pct =
        (report.total_feasible_paths == 0)
            ? 100.0
            : (100.0 * static_cast<double>(report.covered_paths) /
               static_cast<double>(report.total_feasible_paths));
    return report;
}

}  // namespace

TestAuditResult TelosTestEngine::audit_and_measure_coverage(
    const TelosModule& mod,
    bool require_path_complete,
    unsigned timeout_ms) {
    TestAuditResult res;
    const auto callees = build_callee_table(mod);

    audit_tests_against_contracts(mod, callees, timeout_ms, res);
    res.coverage = analyze_path_coverage(
        mod, callees, /*fn_filter=*/{}, require_path_complete, timeout_ms, res.diagnostics);
    return res;
}

std::vector<CandidateTestInput> TelosTestEngine::synthesize_missing_inputs(
    const TelosModule& mod,
    std::string_view fn_filter,
    unsigned timeout_ms) {
    const auto callees = build_callee_table(mod);
    std::vector<RepairDiagnostic> unused_diags;
    const PathCoverageReport cov = analyze_path_coverage(
        mod, callees, fn_filter, /*require_path_complete=*/false, timeout_ms, unused_diags);

    std::unordered_set<std::string> used_ids;
    used_ids.reserve(mod.tests.size() + cov.uncovered_paths.size());
    for (const auto& t : mod.tests) {
        used_ids.insert(t.id);
    }

    std::vector<CandidateTestInput> candidates;
    candidates.reserve(cov.uncovered_paths.size());
    for (const auto& path : cov.uncovered_paths) {
        std::string base_id = "test:synth:" + sanitize_path_id(path.path_id);
        std::string unique_id = base_id;
        size_t suffix = 2;
        while (!used_ids.insert(unique_id).second) {
            unique_id = base_id + "_" + std::to_string(suffix++);
        }

        CandidateTestInput cand;
        cand.suggested_id = std::move(unique_id);
        cand.target_fn_id = path.function_id;
        cand.path_id = path.path_id;
        cand.args = path.witness_args;
        candidates.push_back(std::move(cand));
    }

    return candidates;
}

bool TelosTestEngine::check_ensures_for_concrete_io(
    const TelosModule& mod,
    std::string_view target_fn_id,
    const std::vector<Expr>& args,
    const std::optional<Expr>& ret_val,
    unsigned timeout_ms) {
    const FuncDecl* target_fn = nullptr;
    for (const auto& fn : mod.functions) {
        if (fn.id == target_fn_id) {
            target_fn = &fn;
            break;
        }
    }
    if (target_fn == nullptr || args.size() != target_fn->params.size()) {
        return false;
    }

    if (target_fn->ret_type.kind == TypeKind::Void) {
        if (ret_val.has_value()) {
            return false;
        }
    } else {
        if (!ret_val.has_value()) {
            return false;
        }
    }

    const auto callees = build_callee_table(mod);
    Z3EvalContext z3ctx(callees, timeout_ms);

    SymEnv env;
    env.push_scope();
    for (size_t k = 0; k < target_fn->params.size(); ++k) {
        auto arg_z3 = z3ctx.eval_literal_to_z3(args[k], target_fn->params[k].type);
        if (!arg_z3.has_value()) {
            return false;
        }
        env.scopes.back().emplace(target_fn->params[k].name, std::move(*arg_z3));
    }

    if (target_fn->ret_type.kind != TypeKind::Void) {
        auto ret_z3 = z3ctx.eval_literal_to_z3(*ret_val, target_fn->ret_type);
        if (!ret_z3.has_value()) {
            return false;
        }
        env.scopes.back().emplace("result", std::move(*ret_z3));
    }

    if (target_fn->ensures_exprs.empty()) {
        return true;
    }

    z3::expr extra_pc = z3ctx.ctx().bool_val(true);
    z3::expr ens_conj = z3ctx.ctx().bool_val(true);
    for (const auto& ens_e : target_fn->ensures_exprs) {
        const SymVal ev = z3ctx.eval_expr(ens_e, env, extra_pc);
        if (!ev.expr.has_value()) {
            return false;
        }
        ens_conj = ens_conj && *ev.expr;
    }

    return z3ctx.check_sat(extra_pc && ens_conj) == z3::sat;
}

}  // namespace telos
