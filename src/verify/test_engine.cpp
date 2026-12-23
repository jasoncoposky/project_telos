#include "telos/test_engine.hpp"

#include "z3_common.hpp"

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

using dendron::synth::RepairDiagnostic;
using detail::CalleeContract;
using detail::build_callee_table;
using detail::collect_modified_outer_vars_block;
using detail::make_formal_diag;
using detail::sanitize_ident;
using detail::z3_model_to_scalar_expr;
using detail::z3_scalar_const;
using detail::z3_scalar_literal;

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
                  unsigned timeout_ms,
                  std::string initial_import_alias = {})
        : callees_(callees),
          active_import_alias_(std::move(initial_import_alias)),
          ctx_(),
          solver_(ctx_) {
        z3::params p(ctx_);
        p.set("timeout", timeout_ms);
        solver_.set(p);
    }

    z3::context& ctx() noexcept { return ctx_; }
    z3::solver& solver() noexcept { return solver_; }

    const CalleeContract* lookup_callee(const std::string& callee_id) const {
        if (!active_import_alias_.empty()) {
            // Fail-closed imported contract scoping: never fall through to caller locals
            // or caller alias bindings.
            if (callee_id.find("::") != std::string::npos) {
                return nullptr;
            }
            if (auto it = callees_.find(active_import_alias_ + "::" + callee_id);
                it != callees_.end()) {
                return &it->second;
            }
            return nullptr;
        }
        if (auto it = callees_.find(callee_id); it != callees_.end()) {
            return &it->second;
        }
        return nullptr;
    }

    SymVal make_fresh_sym(const std::string& prefix, TelosType type) {
        const std::string sym_name = prefix + "_" + std::to_string(++fresh_counter_);
        auto sym = z3_scalar_const(ctx_, sym_name, type.kind);
        if (!sym.has_value()) {
            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
        }
        return SymVal{type, std::move(*sym)};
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
        if (const auto* lit_s = std::get_if<Expr::LitStrZ>(&expr.node)) {
            if (expected_type.kind != TypeKind::StrZ) {
                return std::nullopt;
            }
            return SymVal{expected_type, intern_str_lit(lit_s->value)};
        }
        auto scalar = z3_scalar_literal(ctx_, expr, expected_type.kind);
        if (!scalar.has_value()) {
            return std::nullopt;
        }
        return SymVal{expected_type, std::move(*scalar)};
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
                } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                    return SymVal{TelosType{TypeKind::U32}, ctx_.bv_val(node.value, 32)};
                } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                    return SymVal{TelosType{TypeKind::U64}, ctx_.bv_val(node.value, 64)};
                } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                    const uint32_t bits = std::bit_cast<uint32_t>(node.value);
                    const z3::sort fp32(ctx_, Z3_mk_fpa_sort_32(ctx_));
                    return SymVal{
                        TelosType{TypeKind::F32},
                        z3::expr(ctx_, Z3_mk_fpa_to_fp_bv(ctx_, ctx_.bv_val(bits, 32), fp32))};
                } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                    const uint64_t bits = std::bit_cast<uint64_t>(node.value);
                    const z3::sort fp64(ctx_, Z3_mk_fpa_sort_64(ctx_));
                    return SymVal{
                        TelosType{TypeKind::F64},
                        z3::expr(ctx_, Z3_mk_fpa_to_fp_bv(ctx_, ctx_.bv_val(bits, 64), fp64))};
                } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                    if (node.operand == nullptr) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    const SymVal op = eval_expr(*node.operand, env, extra_pc);
                    if (!op.expr.has_value()) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    const TypeKind src_k = op.type.kind;
                    const TypeKind dst_k = node.target_type.kind;
                    if ((src_k == TypeKind::F64 && dst_k == TypeKind::U64) ||
                        (src_k == TypeKind::F32 && dst_k == TypeKind::U32)) {
                        return SymVal{
                            node.target_type,
                            z3::expr(ctx_, Z3_mk_fpa_to_ieee_bv(ctx_, *op.expr))};
                    }
                    if (src_k == TypeKind::U64 && dst_k == TypeKind::F64) {
                        const z3::sort fp64(ctx_, Z3_mk_fpa_sort_64(ctx_));
                        return SymVal{
                            node.target_type,
                            z3::expr(ctx_, Z3_mk_fpa_to_fp_bv(ctx_, *op.expr, fp64))};
                    }
                    if (src_k == TypeKind::U32 && dst_k == TypeKind::F32) {
                        const z3::sort fp32(ctx_, Z3_mk_fpa_sort_32(ctx_));
                        return SymVal{
                            node.target_type,
                            z3::expr(ctx_, Z3_mk_fpa_to_fp_bv(ctx_, *op.expr, fp32))};
                    }
                    return SymVal{TelosType{TypeKind::Void}, std::nullopt};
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
                    const auto res = detail::z3_eval_unary_scalar(
                        ctx_,
                        node.op,
                        op.type.kind,
                        *op.expr,
                        extra_pc,
                        /*check_signed_overflow=*/false,
                        /*allow_float_neg=*/true);
                    return SymVal{TelosType{res.kind}, res.expr};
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
                    const auto res = detail::z3_eval_binary_scalar(
                        ctx_,
                        node.op,
                        lhs.type.kind,
                        rhs.type.kind,
                        *lhs.expr,
                        *rhs.expr,
                        extra_pc,
                        /*check_signed_overflow=*/false);
                    return SymVal{TelosType{res.kind}, res.expr};
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    std::vector<SymVal> arg_vals;
                    arg_vals.reserve(node.args.size());
                    for (const auto& arg : node.args) {
                        arg_vals.push_back(eval_expr(arg, env, extra_pc));
                    }

                    const CalleeContract* callee_ptr = lookup_callee(node.callee_id);
                    if (callee_ptr == nullptr) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    const CalleeContract& callee = *callee_ptr;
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

                    struct AliasGuard {
                        std::string& alias_ref;
                        std::string saved;
                        AliasGuard(std::string& ref, std::string next)
                            : alias_ref(ref), saved(std::move(ref)) {
                            alias_ref = std::move(next);
                        }
                        ~AliasGuard() { alias_ref = std::move(saved); }
                    };
                    AliasGuard alias_guard(active_import_alias_, callee.import_alias);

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
                } else {
                    (void)node;
                    return SymVal{TelosType{TypeKind::Void}, std::nullopt};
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
    std::string active_import_alias_;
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
    for (size_t i = 0; i < mod.tests.size(); ++i) {
        const TestDecl& test = mod.tests[i];
        const std::string t_path = "$.tests[" + std::to_string(i) + "]";
        ++out.tests_audited;

        const auto fn_it = callees.find(test.target_fn_id);
        if (fn_it == callees.end() || fn_it->second.params == nullptr ||
            fn_it->second.requires_exprs == nullptr || fn_it->second.ensures_exprs == nullptr) {
            continue;
        }
        const CalleeContract& target_fn = fn_it->second;
        if (test.args.size() != target_fn.params->size()) {
            continue;
        }

        Z3EvalContext z3ctx(callees, timeout_ms, target_fn.import_alias);
        SymEnv concrete_env;
        concrete_env.push_scope();

        bool all_args_ok = true;
        for (size_t k = 0; k < target_fn.params->size(); ++k) {
            auto arg_val = z3ctx.eval_literal_to_z3(test.args[k], (*target_fn.params)[k].type);
            if (!arg_val.has_value()) {
                all_args_ok = false;
                break;
            }
            concrete_env.scopes.back().emplace((*target_fn.params)[k].name, std::move(*arg_val));
        }
        if (!all_args_ok) {
            continue;
        }

        // 1. Check test args satisfy requires_exprs
        bool requires_ok = true;
        if (!target_fn.requires_exprs->empty()) {
            z3::expr extra_pc = z3ctx.ctx().bool_val(true);
            z3::expr req_conj = z3ctx.ctx().bool_val(true);
            bool req_eval_ok = true;
            for (const auto& req_e : *target_fn.requires_exprs) {
                const SymVal rv = z3ctx.eval_expr(req_e, concrete_env, extra_pc);
                if (!rv.expr.has_value()) {
                    req_eval_ok = false;
                    requires_ok = false;
                    out.diagnostics.push_back(make_formal_diag(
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
                    out.diagnostics.push_back(make_formal_diag(
                        "TestViolatesPrecondition",
                        t_path,
                        "Test '" + test.id + "' arguments violate precondition(s) of function '" +
                            target_fn.name + "' (" + target_fn.id + ")",
                        "arguments satisfy all requires preconditions",
                        test.id));
                } else if (cr == z3::unknown) {
                    requires_ok = false;
                    out.diagnostics.push_back(make_formal_diag(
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
        if (requires_ok && !target_fn.ensures_exprs->empty()) {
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
                for (const auto& ens_e : *target_fn.ensures_exprs) {
                    const SymVal ev = z3ctx.eval_expr(ens_e, ens_env, extra_pc);
                    if (!ev.expr.has_value()) {
                        ens_eval_ok = false;
                        out.diagnostics.push_back(make_formal_diag(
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
                        out.diagnostics.push_back(make_formal_diag(
                            "TestContradictsPostcondition",
                            t_path,
                            "Test '" + test.id +
                                "' expected return value contradicts postcondition(s) of function '" +
                                target_fn.name + "' (" + target_fn.id + ")",
                            "expected_ret satisfies all ensures postconditions",
                            test.id));
                    } else if (cr == z3::unknown) {
                        out.diagnostics.push_back(make_formal_diag(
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
                diagnostics_.push_back(make_formal_diag(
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

    void note_possible_truncation(const z3::expr& pc) {
        if (fn_truncated_) {
            return;
        }
        if (z3ctx_.check_sat(pc) != z3::unsat) {
            fn_truncated_ = true;
            coverage_.truncated = true;
        }
    }

    void record_feasible_path(const z3::expr& pc, const std::string& tag) {
        if (fn_paths_found_ >= kMaxSynthPathsPerFn) {
            note_possible_truncation(pc);
            return;
        }

        auto& solver = z3ctx_.solver();
        solver.push();
        solver.add(pc);
        const z3::check_result cr = solver.check();

        if (cr == z3::unknown) {
            solver.pop();
            if (require_path_complete_) {
                diagnostics_.push_back(make_formal_diag(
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
            if (param.type.kind == TypeKind::StrZ) {
                const z3::expr val = model.eval(*sv.expr, /*model_completion=*/true);
                uint64_t u = 0;
                if (!val.is_numeral_u64(u)) {
                    witness_ok = false;
                    break;
                }
                const std::string s = z3ctx_.resolve_str_handle(u);
                rec.witness_args.push_back(Expr::make_str_z(s));
                wj[param.name] = s;
                continue;
            }
            auto scalar_expr = z3_model_to_scalar_expr(model, *sv.expr, param.type.kind);
            if (!scalar_expr.has_value()) {
                witness_ok = false;
                break;
            }
            if (param.type.kind == TypeKind::Bool) {
                wj[param.name] = std::get<Expr::LitBool>(scalar_expr->node).value;
            } else if (param.type.kind == TypeKind::I32) {
                wj[param.name] = std::get<Expr::LitI32>(scalar_expr->node).value;
            } else if (param.type.kind == TypeKind::I64) {
                wj[param.name] = std::get<Expr::LitI64>(scalar_expr->node).value;
            } else if (param.type.kind == TypeKind::U8) {
                wj[param.name] =
                    static_cast<uint8_t>(std::get<Expr::LitI32>(scalar_expr->node).value);
            } else if (param.type.kind == TypeKind::U32) {
                wj[param.name] = std::get<Expr::LitU32>(scalar_expr->node).value;
            } else if (param.type.kind == TypeKind::U64) {
                wj[param.name] = std::get<Expr::LitU64>(scalar_expr->node).value;
            } else if (param.type.kind == TypeKind::F32) {
                const float v = std::get<Expr::LitF32>(scalar_expr->node).value;
                if (std::isfinite(v)) {
                    wj[param.name] = v;
                } else {
                    wj[param.name] = std::isnan(v) ? "NaN" : (v < 0.0f ? "-Inf" : "Inf");
                }
            } else if (param.type.kind == TypeKind::F64) {
                const double v = std::get<Expr::LitF64>(scalar_expr->node).value;
                if (std::isfinite(v)) {
                    wj[param.name] = v;
                } else {
                    wj[param.name] = std::isnan(v) ? "NaN" : (v < 0.0 ? "-Inf" : "Inf");
                }
            }
            rec.witness_args.push_back(std::move(*scalar_expr));
        }
        if (!witness_ok) {
            if (require_path_complete_) {
                diagnostics_.push_back(make_formal_diag(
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
                diagnostics_.push_back(make_formal_diag(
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
            diagnostics_.push_back(make_formal_diag(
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
            note_possible_truncation(pc);
            return;
        }

        while (!frames.empty()) {
            if (fn_paths_found_ >= kMaxSynthPathsPerFn) {
                note_possible_truncation(pc);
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
                if (fn_paths_found_ >= kMaxSynthPathsPerFn) {
                    note_possible_truncation(then_pc);
                } else if (is_sat_or_timeout(then_pc, tag + "T")) {
                    auto then_frames = frames;
                    auto then_env = env;
                    then_env.push_scope();
                    then_frames.push_back(BlockFrame{&if_s->then_body, 0, true, nullptr});
                    explore(std::move(then_frames), std::move(then_env), then_pc, tag + "T");
                }

                // Fork Else (F)
                const z3::expr else_pc = pc && !c;
                if (fn_paths_found_ >= kMaxSynthPathsPerFn) {
                    note_possible_truncation(else_pc);
                } else if (is_sat_or_timeout(else_pc, tag + "F")) {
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
                if (fn_paths_found_ >= kMaxSynthPathsPerFn) {
                    note_possible_truncation(l0_pc);
                } else if (is_sat_or_timeout(l0_pc, tag + "L0")) {
                    auto l0_frames = frames;
                    auto l0_env = env;
                    explore(std::move(l0_frames), std::move(l0_env), l0_pc, tag + "L0");
                }

                // Fork L1 (>= 1-iteration loop entry, unrolling body once)
                const z3::expr l1_pc = pc && c;
                if (fn_paths_found_ >= kMaxSynthPathsPerFn) {
                    note_possible_truncation(l1_pc);
                } else if (is_sat_or_timeout(l1_pc, tag + "L1")) {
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
    bool fn_truncated_ = false;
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

    auto is_scalar_path_testable_type = [](TypeKind k) noexcept {
        switch (k) {
            case TypeKind::Bool:
            case TypeKind::I32:
            case TypeKind::I64:
            case TypeKind::U8:
            case TypeKind::U32:
            case TypeKind::U64:
            case TypeKind::F32:
            case TypeKind::F64:
            case TypeKind::StrZ:
                return true;
            default:
                return false;
        }
    };

    for (size_t i = 0; i < mod.functions.size(); ++i) {
        const FuncDecl& fn = mod.functions[i];
        if (!fn_filter.empty() && fn.id != fn_filter && fn.name != fn_filter) {
            continue;
        }
        // TestDecl only accepts scalar/StrZ literal arguments and Void/scalar/StrZ
        // expected returns; skip functions with non-scalar parameters or returns
        // (e.g., slice<u8>, mut_slice<u8>, result<T, E>, structs, handles) so
        // --require-path-complete and synth-tests do not emit unfixable errors.
        bool signature_scalar_testable =
            (fn.ret_type.kind == TypeKind::Void || is_scalar_path_testable_type(fn.ret_type.kind));
        if (signature_scalar_testable) {
            for (const auto& p : fn.params) {
                if (!is_scalar_path_testable_type(p.type.kind)) {
                    signature_scalar_testable = false;
                    break;
                }
            }
        }
        if (!signature_scalar_testable) {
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
    unsigned timeout_ms,
    const ImportedSymbolTable* imports) {
    TestAuditResult res;
    const auto callees = build_callee_table(mod, imports);

    audit_tests_against_contracts(mod, callees, timeout_ms, res);
    res.coverage = analyze_path_coverage(
        mod, callees, /*fn_filter=*/{}, require_path_complete, timeout_ms, res.diagnostics);
    return res;
}

std::vector<CandidateTestInput> TelosTestEngine::synthesize_missing_inputs(
    const TelosModule& mod,
    std::string_view fn_filter,
    unsigned timeout_ms,
    const ImportedSymbolTable* imports) {
    const auto callees = build_callee_table(mod, imports);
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
    unsigned timeout_ms,
    const ImportedSymbolTable* imports) {
    const auto callees = build_callee_table(mod, imports);
    const auto it = callees.find(std::string(target_fn_id));
    if (it == callees.end() || it->second.params == nullptr ||
        it->second.ensures_exprs == nullptr || args.size() != it->second.params->size()) {
        return false;
    }
    const CalleeContract& target_fn = it->second;

    if (target_fn.ret_type.kind == TypeKind::Void) {
        if (ret_val.has_value()) {
            return false;
        }
    } else {
        if (!ret_val.has_value()) {
            return false;
        }
    }

    Z3EvalContext z3ctx(callees, timeout_ms, target_fn.import_alias);

    SymEnv env;
    env.push_scope();
    for (size_t k = 0; k < target_fn.params->size(); ++k) {
        auto arg_z3 = z3ctx.eval_literal_to_z3(args[k], (*target_fn.params)[k].type);
        if (!arg_z3.has_value()) {
            return false;
        }
        env.scopes.back().emplace((*target_fn.params)[k].name, std::move(*arg_z3));
    }

    if (target_fn.ret_type.kind != TypeKind::Void) {
        auto ret_z3 = z3ctx.eval_literal_to_z3(*ret_val, target_fn.ret_type);
        if (!ret_z3.has_value()) {
            return false;
        }
        env.scopes.back().emplace("result", std::move(*ret_z3));
    }

    if (target_fn.ensures_exprs->empty()) {
        return true;
    }

    z3::expr extra_pc = z3ctx.ctx().bool_val(true);
    z3::expr ens_conj = z3ctx.ctx().bool_val(true);
    for (const auto& ens_e : *target_fn.ensures_exprs) {
        const SymVal ev = z3ctx.eval_expr(ens_e, env, extra_pc);
        if (!ev.expr.has_value()) {
            return false;
        }
        ens_conj = ens_conj && *ev.expr;
    }

    return z3ctx.check_sat(extra_pc && ens_conj) == z3::sat;
}

}  // namespace telos
