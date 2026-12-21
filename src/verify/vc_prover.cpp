#include "telos/vc_prover.hpp"

#include <nlohmann/json.hpp>
#include <z3++.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <map>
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
using dendron::synth::ProofCheckResult;
using dendron::synth::ProofCheckStatus;
using dendron::synth::RepairDiagnostic;
using dendron::synth::SynthStage;

constexpr bool is_signed_int(TypeKind k) noexcept {
    return k == TypeKind::I32 || k == TypeKind::I64;
}

uint64_t elapsed_ms_since(std::chrono::steady_clock::time_point start) noexcept {
    const auto delta = std::chrono::steady_clock::now() - start;
    const auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(delta).count();
    return ms > 0 ? static_cast<uint64_t>(ms) : 0ULL;
}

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

RepairDiagnostic make_vc_diag(std::string code,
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

// ============================================================================
// AST Inspection Helpers
// ============================================================================

bool block_contains_while(const std::vector<Stmt>& stmts);

bool stmt_contains_while(const Stmt& stmt) {
    if (std::holds_alternative<Stmt::While>(stmt.node)) {
        return true;
    }
    if (const auto* if_s = std::get_if<Stmt::If>(&stmt.node)) {
        return block_contains_while(if_s->then_body) || block_contains_while(if_s->else_body);
    }
    return false;
}

bool block_contains_while(const std::vector<Stmt>& stmts) {
    for (const auto& s : stmts) {
        if (stmt_contains_while(s)) {
            return true;
        }
    }
    return false;
}

bool fn_contains_while(const FuncDecl& fn) {
    return block_contains_while(fn.body);
}

struct CallEdge {
    size_t callee_idx = 0;
    std::string call_path;
};

void collect_calls_in_expr(const Expr& expr,
                           const std::string& path,
                           const std::unordered_map<std::string, size_t>& fn_id_to_idx,
                           std::vector<CallEdge>& out) {
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (node.operand != nullptr) {
                    collect_calls_in_expr(*node.operand, path + ".operand", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs != nullptr) {
                    collect_calls_in_expr(*node.lhs, path + ".lhs", fn_id_to_idx, out);
                }
                if (node.rhs != nullptr) {
                    collect_calls_in_expr(*node.rhs, path + ".rhs", fn_id_to_idx, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                auto it = fn_id_to_idx.find(node.callee_id);
                if (it != fn_id_to_idx.end()) {
                    out.push_back(CallEdge{it->second, path});
                }
                for (size_t i = 0; i < node.args.size(); ++i) {
                    collect_calls_in_expr(
                        node.args[i], path + ".args[" + std::to_string(i) + "]", fn_id_to_idx, out);
                }
            }
        },
        expr.node);
}

void collect_calls_in_block(const std::vector<Stmt>& stmts,
                            const std::string& base_path,
                            const std::unordered_map<std::string, size_t>& fn_id_to_idx,
                            std::vector<CallEdge>& out) {
    for (size_t i = 0; i < stmts.size(); ++i) {
        const std::string p = base_path + "[" + std::to_string(i) + "]";
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (node.init.has_value()) {
                        collect_calls_in_expr(*node.init, p + ".init", fn_id_to_idx, out);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    collect_calls_in_expr(node.value, p + ".value", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    collect_calls_in_expr(node.cond, p + ".cond", fn_id_to_idx, out);
                    collect_calls_in_block(node.then_body, p + ".then_body", fn_id_to_idx, out);
                    collect_calls_in_block(node.else_body, p + ".else_body", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    collect_calls_in_expr(node.cond, p + ".cond", fn_id_to_idx, out);
                    for (size_t k = 0; k < node.invariants.size(); ++k) {
                        collect_calls_in_expr(
                            node.invariants[k],
                            p + ".invariants[" + std::to_string(k) + "]",
                            fn_id_to_idx,
                            out);
                    }
                    if (node.decreases.has_value()) {
                        collect_calls_in_expr(*node.decreases, p + ".decreases", fn_id_to_idx, out);
                    }
                    collect_calls_in_block(node.body, p + ".body", fn_id_to_idx, out);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value.has_value()) {
                        collect_calls_in_expr(*node.value, p + ".value", fn_id_to_idx, out);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    collect_calls_in_expr(node.expr, p + ".expr", fn_id_to_idx, out);
                }
            },
            stmts[i].node);
    }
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

// ============================================================================
// Tarjan SCC Recursion Detection
// ============================================================================

struct CyclicSite {
    std::string symbol_id;
    std::string symbol_name;
    std::string call_path;
};

struct RecursionCheckResult {
    std::unordered_set<size_t> cyclic_fn_indices;
    std::unordered_set<std::string> cyclic_symbol_ids;
    std::vector<CyclicSite> cyclic_sites;
};

RecursionCheckResult detect_recursion(const TelosModule& mod) {
    const size_t fn_count = mod.functions.size();
    const size_t ext_count = mod.externs.size();
    const size_t total = fn_count + ext_count;

    std::unordered_map<std::string, size_t> sym_id_to_idx;
    sym_id_to_idx.reserve(total);
    for (size_t i = 0; i < fn_count; ++i) {
        sym_id_to_idx.emplace(mod.functions[i].id, i);
    }
    for (size_t j = 0; j < ext_count; ++j) {
        sym_id_to_idx.emplace(mod.externs[j].id, fn_count + j);
    }

    std::vector<std::vector<CallEdge>> adj(total);
    for (size_t i = 0; i < fn_count; ++i) {
        const auto& fn = mod.functions[i];
        const std::string fn_path = "$.functions[" + std::to_string(i) + "]";
        for (size_t k = 0; k < fn.requires_exprs.size(); ++k) {
            collect_calls_in_expr(
                fn.requires_exprs[k],
                fn_path + ".requires[" + std::to_string(k) + "]",
                sym_id_to_idx,
                adj[i]);
        }
        for (size_t k = 0; k < fn.ensures_exprs.size(); ++k) {
            collect_calls_in_expr(
                fn.ensures_exprs[k],
                fn_path + ".ensures[" + std::to_string(k) + "]",
                sym_id_to_idx,
                adj[i]);
        }
        collect_calls_in_block(fn.body, fn_path + ".body", sym_id_to_idx, adj[i]);
    }
    for (size_t j = 0; j < ext_count; ++j) {
        const auto& ext = mod.externs[j];
        const size_t node_idx = fn_count + j;
        const std::string ext_path = "$.externs[" + std::to_string(j) + "]";
        for (size_t k = 0; k < ext.requires_exprs.size(); ++k) {
            collect_calls_in_expr(
                ext.requires_exprs[k],
                ext_path + ".requires[" + std::to_string(k) + "]",
                sym_id_to_idx,
                adj[node_idx]);
        }
        for (size_t k = 0; k < ext.ensures_exprs.size(); ++k) {
            collect_calls_in_expr(
                ext.ensures_exprs[k],
                ext_path + ".ensures[" + std::to_string(k) + "]",
                sym_id_to_idx,
                adj[node_idx]);
        }
    }

    std::vector<int> index(total, -1);
    std::vector<int> lowlink(total, -1);
    std::vector<bool> on_stack(total, false);
    std::vector<size_t> st;
    std::vector<int> scc_id(total, -1);
    std::vector<size_t> scc_size;
    int next_index = 0;

    auto strongconnect = [&](auto& self, size_t v) -> void {
        index[v] = next_index;
        lowlink[v] = next_index;
        ++next_index;
        st.push_back(v);
        on_stack[v] = true;

        for (const auto& edge : adj[v]) {
            const size_t w = edge.callee_idx;
            if (index[w] == -1) {
                self(self, w);
                lowlink[v] = std::min(lowlink[v], lowlink[w]);
            } else if (on_stack[w]) {
                lowlink[v] = std::min(lowlink[v], index[w]);
            }
        }

        if (lowlink[v] == index[v]) {
            const int cid = static_cast<int>(scc_size.size());
            size_t count = 0;
            while (true) {
                const size_t w = st.back();
                st.pop_back();
                on_stack[w] = false;
                scc_id[w] = cid;
                ++count;
                if (w == v) {
                    break;
                }
            }
            scc_size.push_back(count);
        }
    };

    for (size_t i = 0; i < total; ++i) {
        if (index[i] == -1) {
            strongconnect(strongconnect, i);
        }
    }

    RecursionCheckResult res;
    for (size_t u = 0; u < total; ++u) {
        bool in_cycle = scc_size[static_cast<size_t>(scc_id[u])] > 1;
        std::string rec_path;
        for (const auto& edge : adj[u]) {
            if (edge.callee_idx == u) {
                in_cycle = true;
                if (rec_path.empty()) {
                    rec_path = edge.call_path;
                }
            } else if (scc_id[edge.callee_idx] == scc_id[u]) {
                if (rec_path.empty()) {
                    rec_path = edge.call_path;
                }
            }
        }
        if (in_cycle) {
            if (u < fn_count) {
                const auto& fn = mod.functions[u];
                res.cyclic_fn_indices.insert(u);
                res.cyclic_symbol_ids.insert(fn.id);
                if (rec_path.empty()) {
                    rec_path = "$.functions[" + std::to_string(u) + "]";
                }
                res.cyclic_sites.push_back(CyclicSite{fn.id, fn.name, std::move(rec_path)});
            } else {
                const size_t ext_idx = u - fn_count;
                const auto& ext = mod.externs[ext_idx];
                res.cyclic_symbol_ids.insert(ext.id);
                if (rec_path.empty()) {
                    rec_path = "$.externs[" + std::to_string(ext_idx) + "]";
                }
                res.cyclic_sites.push_back(CyclicSite{ext.id, ext.c_name, std::move(rec_path)});
            }
        }
    }

    return res;
}

// ============================================================================
// Per-Function Symbolic VC Prover
// ============================================================================

struct CalleeContract {
    std::string id;
    std::string name;
    const std::vector<ParamDecl>* params = nullptr;
    TelosType ret_type{};
    const std::vector<Expr>* requires_exprs = nullptr;
    const std::vector<Expr>* ensures_exprs = nullptr;
};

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

    std::map<std::string, SymVal> snapshot_visible() const {
        std::map<std::string, SymVal> out;
        for (const auto& sc : scopes) {
            for (const auto& [k, v] : sc) {
                out[k] = v;
            }
        }
        return out;
    }
};

class FunctionVcProver {
public:
    FunctionVcProver(const FuncDecl& fn,
                     size_t fn_idx,
                     const std::unordered_map<std::string, CalleeContract>& callees,
                     const std::unordered_set<std::string>& cyclic_symbol_ids,
                     const VcProofOptions& opts,
                     VcProofSummary& summary)
        : fn_(fn),
          fn_idx_(fn_idx),
          fn_path_("$.functions[" + std::to_string(fn_idx) + "]"),
          callees_(callees),
          cyclic_symbol_ids_(cyclic_symbol_ids),
          opts_(opts),
          summary_(summary),
          ctx_(),
          solver_(ctx_),
          check_fn_overflow_(opts.check_overflow &&
                             (opts.check_all_functions_overflow ||
                              !fn.requires_exprs.empty() ||
                              !fn.ensures_exprs.empty() ||
                              fn_contains_while(fn))) {
        z3::params p(ctx_);
        p.set("timeout", opts_.timeout_ms);
        solver_.set(p);
    }

    void verify() {
        const size_t failed_before = summary_.checks_failed;

        // 1. Initialize symbolic entry parameter environment
        entry_env_.push_scope();
        for (const auto& param : fn_.params) {
            entry_env_.scopes.back().emplace(
                param.name, make_fresh_sym("param_" + sanitize_ident(param.name), param.type));
        }

        // 2. Evaluate & verify requires preconditions sequentially
        z3::expr req_pc = ctx_.bool_val(true);
        z3::expr req_extra = ctx_.bool_val(true);
        for (size_t k = 0; k < fn_.requires_exprs.size(); ++k) {
            const std::string r_path = fn_path_ + ".requires[" + std::to_string(k) + "]";
            const SymVal rv = eval_expr(
                fn_.requires_exprs[k], entry_env_, req_pc, req_extra, r_path, /*check_safety=*/true);
            if (rv.expr.has_value()) {
                req_pc = req_pc && *rv.expr;
            }
        }

        // 3. Check requires non-vacuity: SAT(conj(requires))
        if (!fn_.requires_exprs.empty()) {
            const auto t0 = std::chrono::steady_clock::now();
            solver_.push();
            solver_.add(req_pc);
            const z3::check_result cr = solver_.check();
            solver_.pop();
            const uint64_t elapsed = elapsed_ms_since(t0);

            if (cr == z3::unsat) {
                ++summary_.checks_failed;
                const std::string msg =
                    "Precondition(s) of function '" + fn_.name + "' are unsatisfiable (vacuous)";
                summary_.proof_checks.push_back(ProofCheckResult{
                    fn_path_ + ".requires:VacuousPrecondition",
                    ProofCheckStatus::Counterexample,
                    elapsed,
                    msg,
                    "",
                });
                summary_.diagnostics.push_back(make_vc_diag(
                    "VacuousPrecondition",
                    fn_path_ + ".requires",
                    msg,
                    "satisfiable precondition conjunction",
                    "unsatisfiable requires"));
                return;
            }
            if (cr == z3::unknown) {
                ++summary_.checks_failed;
                const std::string msg =
                    "Z3 solver returned unknown while checking precondition satisfiability of '" +
                    fn_.name + "'";
                summary_.proof_checks.push_back(ProofCheckResult{
                    fn_path_ + ".requires:ProofTimeout",
                    ProofCheckStatus::Unknown,
                    elapsed,
                    msg,
                    "",
                });
                summary_.diagnostics.push_back(make_vc_diag(
                    "ProofTimeout",
                    fn_path_ + ".requires",
                    msg,
                    "decidable precondition satisfiability",
                    "unknown"));
                return;
            }
            ++summary_.checks_passed;
            summary_.proof_checks.push_back(ProofCheckResult{
                fn_path_ + ".requires:NonVacuous",
                ProofCheckStatus::Proven,
                elapsed,
                "Preconditions of '" + fn_.name + "' are satisfiable",
                "",
            });
        }

        // 4. Check ensures non-tautology: SAT(conj(requires) && !conj(ensures))
        //    Note: Do NOT run overflow safety checks here against an unconstrained `result`;
        //    overflow safety of `ensures` is checked at each Return site against the actual result!
        if (!fn_.ensures_exprs.empty() && opts_.strict_tautological_ensures) {
            SymEnv taut_env = entry_env_;
            if (fn_.ret_type.kind != TypeKind::Void) {
                taut_env.scopes.back().emplace(
                    "result", make_fresh_sym("taut_result", fn_.ret_type));
            }
            z3::expr taut_pc = req_pc;
            z3::expr taut_extra = ctx_.bool_val(true);
            z3::expr ens_conj = ctx_.bool_val(true);
            for (size_t k = 0; k < fn_.ensures_exprs.size(); ++k) {
                const std::string e_path = fn_path_ + ".ensures[" + std::to_string(k) + "]";
                const SymVal ev = eval_expr(
                    fn_.ensures_exprs[k], taut_env, taut_pc, taut_extra, e_path, /*check_safety=*/false);
                if (ev.expr.has_value()) {
                    ens_conj = ens_conj && *ev.expr;
                }
            }

            const auto t0 = std::chrono::steady_clock::now();
            solver_.push();
            solver_.add(taut_pc);
            solver_.add(!ens_conj);
            const z3::check_result cr = solver_.check();
            solver_.pop();
            const uint64_t elapsed = elapsed_ms_since(t0);

            if (cr == z3::unsat) {
                ++summary_.checks_failed;
                const std::string msg =
                    "Postcondition(s) of function '" + fn_.name +
                    "' are tautologically true for every possible return value";
                summary_.proof_checks.push_back(ProofCheckResult{
                    fn_path_ + ".ensures:TautologicalPostcondition",
                    ProofCheckStatus::Counterexample,
                    elapsed,
                    msg,
                    "",
                });
                summary_.diagnostics.push_back(make_vc_diag(
                    "TautologicalPostcondition",
                    fn_path_ + ".ensures",
                    msg,
                    "non-tautological postcondition constraining result",
                    "tautological ensures"));
            } else if (cr == z3::unknown) {
                ++summary_.checks_failed;
                const std::string msg =
                    "Z3 solver returned unknown while checking ensures non-tautology of '" +
                    fn_.name + "'";
                summary_.proof_checks.push_back(ProofCheckResult{
                    fn_path_ + ".ensures:ProofTimeout",
                    ProofCheckStatus::Unknown,
                    elapsed,
                    msg,
                    "",
                });
                summary_.diagnostics.push_back(make_vc_diag(
                    "ProofTimeout",
                    fn_path_ + ".ensures",
                    msg,
                    "decidable ensures non-tautology check",
                    "unknown"));
            } else {
                ++summary_.checks_passed;
                summary_.proof_checks.push_back(ProofCheckResult{
                    fn_path_ + ".ensures:NonTautological",
                    ProofCheckStatus::Proven,
                    elapsed,
                    "Postconditions of '" + fn_.name + "' are non-tautological",
                    "",
                });
            }
        }

        // 5. Symbolically execute function body
        SymEnv body_env = entry_env_;
        z3::expr pc = req_pc;
        z3::expr extra_pc = ctx_.bool_val(true);
        const bool terminated = exec_block(fn_.body, fn_path_ + ".body", body_env, pc, extra_pc);

        // Implicit fallthrough check for Void functions with ensures
        if (!terminated && fn_.ret_type.kind == TypeKind::Void && !fn_.ensures_exprs.empty()) {
            verify_postconditions(std::nullopt, pc, fn_path_ + ".body");
        }

        if (summary_.checks_failed == failed_before) {
            ++summary_.functions_proved;
        }
    }

private:
    SymVal make_fresh_sym(const std::string& prefix, TelosType type) {
        const std::string sym_name =
            prefix + "_f" + std::to_string(fn_idx_) + "_" + std::to_string(++fresh_counter_);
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
        return ctx_.bv_val(handle, 64);
    }

    std::string extract_witness_json(const z3::model& m,
                                     const std::map<std::string, SymVal>& tracked) const {
        nlohmann::ordered_json j = nlohmann::ordered_json::object();
        for (const auto& [name, sv] : tracked) {
            if (!sv.expr.has_value()) {
                continue;
            }
            z3::expr val = m.eval(*sv.expr, /*model_completion=*/true);
            switch (sv.type.kind) {
                case TypeKind::Bool:
                    if (val.is_true()) {
                        j[name] = true;
                    } else if (val.is_false()) {
                        j[name] = false;
                    } else {
                        j[name] = val.to_string();
                    }
                    break;
                case TypeKind::I32: {
                    uint64_t u = 0;
                    if (val.is_numeral_u64(u)) {
                        j[name] = static_cast<int32_t>(static_cast<uint32_t>(u));
                    } else {
                        j[name] = val.to_string();
                    }
                    break;
                }
                case TypeKind::I64: {
                    uint64_t u = 0;
                    if (val.is_numeral_u64(u)) {
                        j[name] = static_cast<int64_t>(u);
                    } else {
                        j[name] = val.to_string();
                    }
                    break;
                }
                case TypeKind::U8: {
                    uint64_t u = 0;
                    if (val.is_numeral_u64(u)) {
                        j[name] = static_cast<uint8_t>(u & 0xFFu);
                    } else {
                        j[name] = val.to_string();
                    }
                    break;
                }
                case TypeKind::StrZ: {
                    uint64_t u = 0;
                    if (val.is_numeral_u64(u)) {
                        j[name] = u;
                    } else {
                        j[name] = val.to_string();
                    }
                    break;
                }
                default:
                    break;
            }
        }
        return j.dump();
    }

    bool prove_obligation(const z3::expr& pc,
                          const z3::expr& obligation,
                          const std::map<std::string, SymVal>& tracked,
                          const std::string& diag_code,
                          const std::string& json_path,
                          const std::string& message,
                          const std::string& expected,
                          const std::string& actual) {
        const auto t0 = std::chrono::steady_clock::now();
        solver_.push();
        solver_.add(pc);
        solver_.add(!obligation);
        const z3::check_result cr = solver_.check();
        const uint64_t elapsed = elapsed_ms_since(t0);

        if (cr == z3::unsat) {
            solver_.pop();
            ++summary_.checks_passed;
            summary_.proof_checks.push_back(ProofCheckResult{
                json_path + ":" + diag_code,
                ProofCheckStatus::Proven,
                elapsed,
                "Proved " + diag_code + " at " + json_path,
                "",
            });
            return true;
        }

        if (cr == z3::sat) {
            const std::string witness = extract_witness_json(solver_.get_model(), tracked);
            solver_.pop();
            ++summary_.checks_failed;
            summary_.proof_checks.push_back(ProofCheckResult{
                json_path + ":" + diag_code,
                ProofCheckStatus::Counterexample,
                elapsed,
                message,
                witness,
            });
            summary_.diagnostics.push_back(
                make_vc_diag(diag_code, json_path, message, expected, actual, witness));
            return false;
        }

        // Fail closed on z3::unknown
        solver_.pop();
        ++summary_.checks_failed;
        const std::string timeout_msg =
            "Z3 solver returned unknown (timeout or incomplete) while verifying " + diag_code +
            " at " + json_path;
        summary_.proof_checks.push_back(ProofCheckResult{
            json_path + ":" + diag_code,
            ProofCheckStatus::Unknown,
            elapsed,
            timeout_msg,
            "",
        });
        summary_.diagnostics.push_back(
            make_vc_diag("ProofTimeout", json_path, timeout_msg, expected, "unknown"));
        return false;
    }

    SymVal eval_expr(const Expr& expr,
                     const SymEnv& env,
                     z3::expr& pc,
                     z3::expr& extra_pc,
                     const std::string& path,
                     bool check_safety) {
        return std::visit(
            [&](const auto& node) -> SymVal {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool>) {
                    return SymVal{TelosType{TypeKind::Bool}, ctx_.bool_val(node.value)};
                } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                    return SymVal{TelosType{TypeKind::I32},
                                  ctx_.bv_val(static_cast<int>(node.value), 32)};
                } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                    return SymVal{TelosType{TypeKind::I64},
                                  ctx_.bv_val(static_cast<int64_t>(node.value), 64)};
                } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                    return SymVal{TelosType{TypeKind::StrZ}, intern_str_lit(node.value)};
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    const SymVal* found = env.lookup(node.name);
                    if (found != nullptr) {
                        return *found;
                    }
                    return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (node.operand == nullptr) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    const SymVal op =
                        eval_expr(*node.operand, env, pc, extra_pc, path + ".operand", check_safety);
                    if (!op.expr.has_value()) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    if (node.op == UnaryOp::Not) {
                        return SymVal{TelosType{TypeKind::Bool}, !(*op.expr)};
                    }
                    // UnaryOp::Neg
                    if (check_safety && check_fn_overflow_ && is_signed_int(op.type.kind)) {
                        prove_obligation(
                            pc,
                            z3::bvneg_no_overflow(*op.expr),
                            env.snapshot_visible(),
                            "SignedOverflow",
                            path,
                            "Signed negation may overflow (operand can equal INT_MIN)",
                            "operand > INT_MIN",
                            "neg");
                    }
                    return SymVal{op.type, -(*op.expr)};
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (node.lhs == nullptr || node.rhs == nullptr) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }

                    // Short-circuit boolean operators
                    if (node.op == BinaryOp::And) {
                        const SymVal lhs =
                            eval_expr(*node.lhs, env, pc, extra_pc, path + ".lhs", check_safety);
                        if (!lhs.expr.has_value()) {
                            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                        z3::expr rhs_pc = pc && *lhs.expr;
                        z3::expr rhs_extra = ctx_.bool_val(true);
                        const SymVal rhs = eval_expr(
                            *node.rhs, env, rhs_pc, rhs_extra, path + ".rhs", check_safety);
                        if (!rhs.expr.has_value()) {
                            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                        if (!rhs_extra.is_true()) {
                            z3::expr guarded = z3::implies(*lhs.expr, rhs_extra);
                            pc = pc && guarded;
                            extra_pc = extra_pc && guarded;
                        }
                        return SymVal{TelosType{TypeKind::Bool}, (*lhs.expr) && (*rhs.expr)};
                    }

                    if (node.op == BinaryOp::Or) {
                        const SymVal lhs =
                            eval_expr(*node.lhs, env, pc, extra_pc, path + ".lhs", check_safety);
                        if (!lhs.expr.has_value()) {
                            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                        z3::expr rhs_pc = pc && !(*lhs.expr);
                        z3::expr rhs_extra = ctx_.bool_val(true);
                        const SymVal rhs = eval_expr(
                            *node.rhs, env, rhs_pc, rhs_extra, path + ".rhs", check_safety);
                        if (!rhs.expr.has_value()) {
                            return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                        }
                        if (!rhs_extra.is_true()) {
                            z3::expr guarded = z3::implies(!(*lhs.expr), rhs_extra);
                            pc = pc && guarded;
                            extra_pc = extra_pc && guarded;
                        }
                        return SymVal{TelosType{TypeKind::Bool}, (*lhs.expr) || (*rhs.expr)};
                    }

                    const SymVal lhs =
                        eval_expr(*node.lhs, env, pc, extra_pc, path + ".lhs", check_safety);
                    const SymVal rhs =
                        eval_expr(*node.rhs, env, pc, extra_pc, path + ".rhs", check_safety);
                    if (!lhs.expr.has_value() || !rhs.expr.has_value()) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }

                    const z3::expr& a = *lhs.expr;
                    const z3::expr& b = *rhs.expr;
                    const bool is_unsigned = (lhs.type.kind == TypeKind::U8);

                    switch (node.op) {
                        case BinaryOp::Add:
                            if (check_safety && check_fn_overflow_ && is_signed_int(lhs.type.kind)) {
                                prove_obligation(
                                    pc,
                                    z3::bvadd_no_overflow(a, b, /*is_signed=*/true) &&
                                        z3::bvadd_no_underflow(a, b),
                                    env.snapshot_visible(),
                                    "SignedOverflow",
                                    path,
                                    "Signed addition may overflow or underflow",
                                    "no signed overflow/underflow",
                                    "add");
                            }
                            return SymVal{lhs.type, a + b};

                        case BinaryOp::Sub:
                            if (check_safety && check_fn_overflow_ && is_signed_int(lhs.type.kind)) {
                                prove_obligation(
                                    pc,
                                    z3::bvsub_no_overflow(a, b) &&
                                        z3::bvsub_no_underflow(a, b, /*is_signed=*/true),
                                    env.snapshot_visible(),
                                    "SignedOverflow",
                                    path,
                                    "Signed subtraction may overflow or underflow",
                                    "no signed overflow/underflow",
                                    "sub");
                            }
                            return SymVal{lhs.type, a - b};

                        case BinaryOp::Mul:
                            if (check_safety && check_fn_overflow_ && is_signed_int(lhs.type.kind)) {
                                prove_obligation(
                                    pc,
                                    z3::bvmul_no_overflow(a, b, /*is_signed=*/true) &&
                                        z3::bvmul_no_underflow(a, b),
                                    env.snapshot_visible(),
                                    "SignedOverflow",
                                    path,
                                    "Signed multiplication may overflow or underflow",
                                    "no signed overflow/underflow",
                                    "mul");
                            }
                            return SymVal{lhs.type, a * b};

                        case BinaryOp::Div: {
                            const unsigned width =
                                (lhs.type.kind == TypeKind::I64)
                                    ? 64u
                                    : ((lhs.type.kind == TypeKind::U8) ? 8u : 32u);
                            const z3::expr zero = ctx_.bv_val(0, width);
                            if (check_safety) {
                                // DivByZero is ALWAYS checked on ALL functions!
                                prove_obligation(
                                    pc,
                                    b != zero,
                                    env.snapshot_visible(),
                                    "DivByZero",
                                    path,
                                    "Division by zero is possible",
                                    "divisor != 0",
                                    "div");
                                if (check_fn_overflow_ && is_signed_int(lhs.type.kind)) {
                                    prove_obligation(
                                        pc && (b != zero),
                                        z3::bvsdiv_no_overflow(a, b),
                                        env.snapshot_visible(),
                                        "SignedOverflow",
                                        path,
                                        "Signed division may overflow (INT_MIN / -1)",
                                        "!(dividend == INT_MIN && divisor == -1)",
                                        "div");
                                }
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
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        arg_vals.push_back(eval_expr(
                            node.args[i],
                            env,
                            pc,
                            extra_pc,
                            path + ".args[" + std::to_string(i) + "]",
                            check_safety));
                    }

                    const auto it = callees_.find(node.callee_id);
                    if (it == callees_.end()) {
                        return SymVal{TelosType{TypeKind::Void}, std::nullopt};
                    }
                    const CalleeContract& callee = it->second;

                    // Guard against infinite recursion when expanding callee contracts
                    const bool is_known_cyclic = cyclic_symbol_ids_.contains(callee.id);
                    const bool is_active = active_contract_callees_.contains(callee.id);
                    if (is_known_cyclic || is_active) {
                        if (!is_known_cyclic) {
                            ++summary_.checks_failed;
                            const std::string msg =
                                "Cyclic contract expansion detected for callee '" + callee.name +
                                "' (" + callee.id + ")";
                            summary_.proof_checks.push_back(ProofCheckResult{
                                path + ":RecursionUnsupported",
                                ProofCheckStatus::Counterexample,
                                0,
                                msg,
                                "",
                            });
                            summary_.diagnostics.push_back(make_vc_diag(
                                "RecursionUnsupported",
                                path,
                                msg,
                                "acyclic contract call graph",
                                callee.id));
                        }
                        return make_fresh_sym("ret_" + sanitize_ident(callee.id), callee.ret_type);
                    }

                    struct ActiveContractGuard {
                        std::unordered_set<std::string>& set;
                        std::string id;
                        ~ActiveContractGuard() { set.erase(id); }
                    };
                    active_contract_callees_.insert(callee.id);
                    ActiveContractGuard guard{active_contract_callees_, callee.id};

                    SymEnv callee_env;
                    callee_env.push_scope();
                    const size_t n_params = std::min(callee.params->size(), arg_vals.size());
                    for (size_t k = 0; k < n_params; ++k) {
                        callee_env.scopes.back().emplace((*callee.params)[k].name, arg_vals[k]);
                    }

                    if (check_safety) {
                        for (size_t k = 0; k < callee.requires_exprs->size(); ++k) {
                            z3::expr req_eval_pc = pc;
                            z3::expr req_eval_extra = ctx_.bool_val(true);
                            const SymVal req_v = eval_expr(
                                (*callee.requires_exprs)[k],
                                callee_env,
                                req_eval_pc,
                                req_eval_extra,
                                path + ".callee_requires[" + std::to_string(k) + "]",
                                /*check_safety=*/false);
                            if (req_v.expr.has_value()) {
                                prove_obligation(
                                    req_eval_pc,
                                    *req_v.expr,
                                    env.snapshot_visible(),
                                    "PreconditionNotMet",
                                    path,
                                    "Precondition[" + std::to_string(k) + "] of callee '" +
                                        callee.name + "' (" + callee.id + ") is not guaranteed at call site",
                                    "callee precondition[" + std::to_string(k) + "] holds",
                                    callee.id);
                            }
                        }
                    }

                    SymVal ret_sym =
                        make_fresh_sym("ret_" + sanitize_ident(callee.id), callee.ret_type);
                    if (callee.ret_type.kind != TypeKind::Void && ret_sym.expr.has_value()) {
                        callee_env.scopes.back().emplace("result", ret_sym);
                    }

                    for (size_t k = 0; k < callee.ensures_exprs->size(); ++k) {
                        z3::expr ens_eval_pc = pc;
                        z3::expr ens_eval_extra = ctx_.bool_val(true);
                        const SymVal ens_v = eval_expr(
                            (*callee.ensures_exprs)[k],
                            callee_env,
                            ens_eval_pc,
                            ens_eval_extra,
                            path + ".callee_ensures[" + std::to_string(k) + "]",
                            /*check_safety=*/false);
                        if (!ens_eval_extra.is_true()) {
                            pc = pc && ens_eval_extra;
                            extra_pc = extra_pc && ens_eval_extra;
                        }
                        if (ens_v.expr.has_value()) {
                            pc = pc && *ens_v.expr;
                            extra_pc = extra_pc && *ens_v.expr;
                        }
                    }

                    return ret_sym;
                }
            },
            expr.node);
    }

    void verify_postconditions(const std::optional<SymVal>& ret_val,
                               const z3::expr& pc,
                               const std::string& return_path) {
        if (fn_.ensures_exprs.empty()) {
            return;
        }

        SymEnv ens_env = entry_env_;
        std::map<std::string, SymVal> tracked = entry_env_.snapshot_visible();
        if (fn_.ret_type.kind != TypeKind::Void && ret_val.has_value() && ret_val->expr.has_value()) {
            if (ens_env.scopes.back().emplace("result", *ret_val).second) {
                tracked["result"] = *ret_val;
            }
        }

        for (size_t k = 0; k < fn_.ensures_exprs.size(); ++k) {
            z3::expr ens_pc = pc;
            z3::expr ens_extra = ctx_.bool_val(true);
            const std::string e_path = fn_path_ + ".ensures[" + std::to_string(k) + "]";
            const SymVal ev = eval_expr(
                fn_.ensures_exprs[k], ens_env, ens_pc, ens_extra, e_path, /*check_safety=*/true);
            if (ev.expr.has_value()) {
                prove_obligation(
                    ens_pc,
                    *ev.expr,
                    tracked,
                    "PostconditionNotMet",
                    return_path,
                    "Postcondition[" + std::to_string(k) + "] of function '" + fn_.name +
                        "' is not satisfied at return statement",
                    "ensures[" + std::to_string(k) + "] holds",
                    return_path);
            }
        }
    }

    bool exec_block(const std::vector<Stmt>& stmts,
                    const std::string& base_path,
                    SymEnv& env,
                    z3::expr& pc,
                    z3::expr& extra_pc) {
        for (size_t i = 0; i < stmts.size(); ++i) {
            const std::string sp = base_path + "[" + std::to_string(i) + "]";
            if (exec_stmt(stmts[i], sp, env, pc, extra_pc)) {
                return true;
            }
        }
        return false;
    }

    bool exec_stmt(const Stmt& stmt,
                   const std::string& stmt_path,
                   SymEnv& env,
                   z3::expr& pc,
                   z3::expr& extra_pc) {
        return std::visit(
            [&](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    SymVal val =
                        node.init.has_value()
                            ? eval_expr(*node.init, env, pc, extra_pc, stmt_path + ".init", /*check_safety=*/true)
                            : make_fresh_sym("uninit_" + sanitize_ident(node.name), node.type);
                    env.scopes.back().insert_or_assign(node.name, std::move(val));
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    SymVal val =
                        eval_expr(node.value, env, pc, extra_pc, stmt_path + ".value", /*check_safety=*/true);
                    env.assign(node.name, std::move(val));
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    (void)eval_expr(
                        node.expr, env, pc, extra_pc, stmt_path + ".expr", /*check_safety=*/true);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    std::optional<SymVal> ret_val;
                    if (node.value.has_value()) {
                        ret_val = eval_expr(
                            *node.value, env, pc, extra_pc, stmt_path + ".value", /*check_safety=*/true);
                    }
                    verify_postconditions(ret_val, pc, stmt_path);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    const SymVal cond_v =
                        eval_expr(node.cond, env, pc, extra_pc, stmt_path + ".cond", /*check_safety=*/true);
                    if (!cond_v.expr.has_value()) {
                        return false;
                    }
                    const z3::expr c = *cond_v.expr;
                    const size_t base_scopes = env.scopes.size();

                    SymEnv then_env = env;
                    then_env.push_scope();
                    z3::expr then_pc = pc && c;
                    z3::expr then_extra = ctx_.bool_val(true);
                    const bool then_term = exec_block(
                        node.then_body, stmt_path + ".then_body", then_env, then_pc, then_extra);
                    then_env.pop_scope();

                    SymEnv else_env = env;
                    else_env.push_scope();
                    z3::expr else_pc = pc && !c;
                    z3::expr else_extra = ctx_.bool_val(true);
                    const bool else_term = exec_block(
                        node.else_body, stmt_path + ".else_body", else_env, else_pc, else_extra);
                    else_env.pop_scope();

                    if (then_term && else_term) {
                        return true;
                    }
                    if (!then_term && else_term) {
                        env = std::move(then_env);
                        pc = then_pc;
                        extra_pc = extra_pc && c;
                        if (!then_extra.is_true()) {
                            extra_pc = extra_pc && then_extra;
                        }
                        return false;
                    }
                    if (then_term && !else_term) {
                        env = std::move(else_env);
                        pc = else_pc;
                        extra_pc = extra_pc && !c;
                        if (!else_extra.is_true()) {
                            extra_pc = extra_pc && else_extra;
                        }
                        return false;
                    }

                    // Both arms fall through: merge modified outer variables via z3::ite
                    for (size_t s = 0; s < base_scopes; ++s) {
                        for (auto& [name, val] : env.scopes[s]) {
                            const auto& tv = then_env.scopes[s].at(name);
                            const auto& ev = else_env.scopes[s].at(name);
                            if (tv.expr.has_value() && ev.expr.has_value()) {
                                if (static_cast<Z3_ast>(*tv.expr) != static_cast<Z3_ast>(*ev.expr)) {
                                    val.expr = z3::ite(c, *tv.expr, *ev.expr);
                                } else {
                                    val.expr = tv.expr;
                                }
                            }
                        }
                    }
                    if (!then_extra.is_true() || !else_extra.is_true()) {
                        z3::expr merged_extra = z3::ite(c, then_extra, else_extra);
                        pc = pc && merged_extra;
                        extra_pc = extra_pc && merged_extra;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    return exec_while(node, stmt_path, env, pc, extra_pc);
                }
            },
            stmt.node);
    }

    bool exec_while(const Stmt::While& w,
                    const std::string& stmt_path,
                    SymEnv& env,
                    z3::expr& pc,
                    z3::expr& extra_pc) {
        // Require both loop invariants and a decreases termination measure
        bool missing_spec = false;
        if (w.invariants.empty()) {
            missing_spec = true;
            ++summary_.checks_failed;
            const std::string msg =
                "While loop requires at least one loop invariant for inductive verification";
            summary_.proof_checks.push_back(ProofCheckResult{
                stmt_path + ":MissingLoopInvariant",
                ProofCheckStatus::Counterexample,
                0,
                msg,
                "",
            });
            summary_.diagnostics.push_back(make_vc_diag(
                "MissingLoopInvariant",
                stmt_path,
                msg,
                "at least one invariant expression",
                "empty invariants"));
        }
        if (!w.decreases.has_value()) {
            missing_spec = true;
            ++summary_.checks_failed;
            const std::string msg =
                "While loop requires a 'decreases' termination variant expression";
            summary_.proof_checks.push_back(ProofCheckResult{
                stmt_path + ":MissingLoopDecreases",
                ProofCheckStatus::Counterexample,
                0,
                msg,
                "",
            });
            summary_.diagnostics.push_back(make_vc_diag(
                "MissingLoopDecreases",
                stmt_path,
                msg,
                "integer decreases expression",
                "missing decreases"));
        }

        const std::unordered_set<std::string> outer_names = env.all_names();
        std::vector<std::unordered_set<std::string>> local_scopes;
        std::set<std::string> modified_vars;
        collect_modified_outer_vars_block(w.body, outer_names, local_scopes, modified_vars);

        if (missing_spec) {
            // Havoc modified outer vars so subsequent statements stay well-typed
            for (const auto& name : modified_vars) {
                if (const SymVal* cur = env.lookup(name)) {
                    env.assign(name, make_fresh_sym("v_exit_" + sanitize_ident(name), cur->type));
                }
            }
            return false;
        }

        const size_t loop_failed_before = summary_.checks_failed;

        // 1. Base Case: prove invariants hold upon loop entry (with safety VCs checked!)
        {
            z3::expr base_pc = pc;
            z3::expr base_extra = ctx_.bool_val(true);
            const std::map<std::string, SymVal> base_tracked = env.snapshot_visible();
            for (size_t k = 0; k < w.invariants.size(); ++k) {
                const std::string inv_path = stmt_path + ".invariants[" + std::to_string(k) + "]";
                const SymVal iv = eval_expr(
                    w.invariants[k], env, base_pc, base_extra, inv_path, /*check_safety=*/true);
                if (iv.expr.has_value()) {
                    if (prove_obligation(
                            base_pc,
                            *iv.expr,
                            base_tracked,
                            "LoopInvariantInit",
                            inv_path,
                            "Loop invariant[" + std::to_string(k) + "] does not hold on loop entry",
                            "invariant[" + std::to_string(k) + "] holds initially",
                            inv_path)) {
                        base_pc = base_pc && *iv.expr;
                    }
                }
            }
        }

        // 2. Inductive Step & Termination
        {
            SymEnv loop_env = env;
            for (const auto& name : modified_vars) {
                if (const SymVal* cur = loop_env.lookup(name)) {
                    loop_env.assign(
                        name, make_fresh_sym("v_loop_" + sanitize_ident(name), cur->type));
                }
            }

            // Assume invariants at arbitrary iteration header (safety of invariants is proved
            // inductively by Base Case + Inductive Preservation below!)
            z3::expr loop_pc = pc;
            z3::expr loop_extra = ctx_.bool_val(true);
            for (size_t k = 0; k < w.invariants.size(); ++k) {
                const std::string inv_path = stmt_path + ".invariants[" + std::to_string(k) + "]";
                const SymVal iv = eval_expr(
                    w.invariants[k], loop_env, loop_pc, loop_extra, inv_path, /*check_safety=*/false);
                if (iv.expr.has_value()) {
                    loop_pc = loop_pc && *iv.expr;
                }
            }

            // Evaluate loop condition under invariant assumptions (checking safety VCs!)
            const SymVal cond_loop = eval_expr(
                w.cond, loop_env, loop_pc, loop_extra, stmt_path + ".cond", /*check_safety=*/true);

            z3::expr loop_body_pc =
                cond_loop.expr.has_value() ? (loop_pc && *cond_loop.expr) : loop_pc;
            z3::expr loop_body_extra = ctx_.bool_val(true);
            const std::map<std::string, SymVal> loop_head_tracked = loop_env.snapshot_visible();

            // Evaluate decreases variant before body & prove d_before >= 0
            const std::string dec_path = stmt_path + ".decreases";
            const SymVal d_before = eval_expr(
                *w.decreases, loop_env, loop_body_pc, loop_body_extra, dec_path, /*check_safety=*/true);
            if (d_before.expr.has_value()) {
                const unsigned width = (d_before.type.kind == TypeKind::I64) ? 64u : 32u;
                const z3::expr zero = ctx_.bv_val(0, width);
                prove_obligation(
                    loop_body_pc,
                    z3::sge(*d_before.expr, zero),
                    loop_head_tracked,
                    "LoopTermination",
                    dec_path,
                    "Loop decreases expression may be negative when entering loop body",
                    "decreases >= 0",
                    dec_path);
            }

            // Execute loop body in a fresh inner lexical scope
            loop_env.push_scope();
            const bool body_terminated = exec_block(
                w.body, stmt_path + ".body", loop_env, loop_body_pc, loop_body_extra);
            loop_env.pop_scope();

            // If body can fall through to the back-edge, prove invariant preservation & strict decrease
            if (!body_terminated) {
                z3::expr after_pc = loop_body_pc;
                z3::expr after_extra = ctx_.bool_val(true);
                // Show loop-head values in witness so user sees which iteration state failed!
                for (size_t k = 0; k < w.invariants.size(); ++k) {
                    const std::string inv_path =
                        stmt_path + ".invariants[" + std::to_string(k) + "]";
                    const SymVal iv_after = eval_expr(
                        w.invariants[k],
                        loop_env,
                        after_pc,
                        after_extra,
                        inv_path,
                        /*check_safety=*/true);
                    if (iv_after.expr.has_value()) {
                        if (prove_obligation(
                                after_pc,
                                *iv_after.expr,
                                loop_head_tracked,
                                "LoopInvariantPreserved",
                                inv_path,
                                "Loop invariant[" + std::to_string(k) +
                                    "] is not preserved by the loop body",
                                "invariant[" + std::to_string(k) + "] holds after iteration",
                                inv_path)) {
                            after_pc = after_pc && *iv_after.expr;
                        }
                    }
                }

                const SymVal d_after = eval_expr(
                    *w.decreases, loop_env, after_pc, after_extra, dec_path, /*check_safety=*/true);
                if (d_before.expr.has_value() && d_after.expr.has_value()) {
                    prove_obligation(
                        after_pc,
                        z3::slt(*d_after.expr, *d_before.expr),
                        loop_head_tracked,
                        "LoopTermination",
                        dec_path,
                        "Loop decreases expression does not strictly decrease across iteration",
                        "decreases' < decreases",
                        dec_path);
                }
            }
        }

        if (summary_.checks_failed == loop_failed_before) {
            ++summary_.loops_proved;
        }

        // 3. Post-Loop Continuation: havoc modified outer vars, assume invariants && !cond
        for (const auto& name : modified_vars) {
            if (const SymVal* cur = env.lookup(name)) {
                env.assign(name, make_fresh_sym("v_exit_" + sanitize_ident(name), cur->type));
            }
        }
        for (size_t k = 0; k < w.invariants.size(); ++k) {
            const std::string inv_path = stmt_path + ".invariants[" + std::to_string(k) + "]";
            const SymVal iv =
                eval_expr(w.invariants[k], env, pc, extra_pc, inv_path, /*check_safety=*/false);
            if (iv.expr.has_value()) {
                pc = pc && *iv.expr;
                extra_pc = extra_pc && *iv.expr;
            }
        }
        const SymVal cond_exit =
            eval_expr(w.cond, env, pc, extra_pc, stmt_path + ".cond", /*check_safety=*/false);
        if (cond_exit.expr.has_value()) {
            pc = pc && !(*cond_exit.expr);
            extra_pc = extra_pc && !(*cond_exit.expr);
        }

        return false;
    }

    const FuncDecl& fn_;
    size_t fn_idx_;
    std::string fn_path_;
    const std::unordered_map<std::string, CalleeContract>& callees_;
    const std::unordered_set<std::string>& cyclic_symbol_ids_;
    const VcProofOptions& opts_;
    VcProofSummary& summary_;

    z3::context ctx_;
    z3::solver solver_;
    bool check_fn_overflow_ = false;
    SymEnv entry_env_;
    std::unordered_set<std::string> active_contract_callees_;
    uint64_t fresh_counter_ = 0;
    uint64_t next_str_handle_ = 0;
    std::unordered_map<std::string, uint64_t> str_handles_;
};

}  // namespace

VcProofSummary TelosVcProver::verify_module(const TelosModule& mod, const VcProofOptions& opts) {
    VcProofSummary summary;

    // 1. Build callee contract lookup table (functions + externs)
    std::unordered_map<std::string, CalleeContract> callees;
    callees.reserve(mod.functions.size() + mod.externs.size());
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

    // 2. Recursion guard via unified call-graph SCC analysis (functions + extern contracts)
    const RecursionCheckResult rec = detect_recursion(mod);
    for (const auto& site : rec.cyclic_sites) {
        ++summary.checks_failed;
        const std::string msg =
            "Recursive call cycle detected involving symbol '" + site.symbol_name +
            "' (" + site.symbol_id + "); recursion is unsupported in Telos v0.2 VC verification";
        summary.proof_checks.push_back(ProofCheckResult{
            site.call_path + ":RecursionUnsupported",
            ProofCheckStatus::Counterexample,
            0,
            msg,
            "",
        });
        summary.diagnostics.push_back(make_vc_diag(
            "RecursionUnsupported",
            site.call_path,
            msg,
            "acyclic call graph",
            site.symbol_id));
    }

    // 3. Verify each non-cyclic function modularly
    for (size_t i = 0; i < mod.functions.size(); ++i) {
        if (rec.cyclic_fn_indices.contains(i)) {
            continue;
        }
        FunctionVcProver prover(
            mod.functions[i], i, callees, rec.cyclic_symbol_ids, opts, summary);
        prover.verify();
    }

    return summary;
}

}  // namespace telos
