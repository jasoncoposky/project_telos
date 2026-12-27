#include "telos/verifier.hpp"

#include "telos/borrow_check.hpp"
#include "telos/graph_gates.hpp"
#include "telos/graph_lower.hpp"
#include "telos/monomorphize.hpp"
#include "telos/test_engine.hpp"
#include "telos/typecheck.hpp"
#include "telos/vc_prover.hpp"

#include "insight/analysis/concurrency_analyzer.hpp"
#include "insight/analysis/graph_stats.hpp"
#include "insight/analysis/icfg.hpp"
#include "insight/analysis/ide_solver.hpp"
#include "insight/analysis/ifds_solver.hpp"
#include "insight/analysis/sdg_slicer.hpp"
#include "insight/analysis/smt_path_verifier.hpp"
#include "insight/analysis/taint_analysis.hpp"
#include "insight/analysis/typestate_analysis.hpp"
#include "insight/analysis/uninit_analysis.hpp"

#include <algorithm>
#include <cctype>
#include <charconv>
#include <chrono>
#include <functional>
#include <limits>
#include <queue>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace telos {

namespace {

using dendron::ErrorCode;
using dendron::synth::ProofCheckResult;
using dendron::synth::ProofCheckStatus;
using dendron::synth::RepairDiagnostic;
using dendron::synth::SynthStage;
using dendron::synth::VerificationCertificate;

inline bool is_cfg_edge(insight::EdgeKind kind) noexcept {
    return kind == insight::EdgeKind::FLOWS_TO ||
           kind == insight::EdgeKind::CFG ||
           kind == insight::EdgeKind::BRANCH_TRUE ||
           kind == insight::EdgeKind::BRANCH_FALSE;
}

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

std::vector<insight::NodeId> find_shortest_cfg_path(const insight::InsightGraph& graph,
                                                    insight::NodeId start,
                                                    insight::NodeId target) {
    if (start == target) {
        return {start};
    }
    std::queue<insight::NodeId> q;
    std::unordered_map<insight::NodeId, insight::NodeId> prev;
    std::unordered_set<insight::NodeId> visited;

    q.push(start);
    visited.insert(start);

    bool found = false;
    while (!q.empty()) {
        const insight::NodeId curr = q.front();
        q.pop();
        if (curr == target) {
            found = true;
            break;
        }
        for (const auto& edge : graph.get_outgoing_edges(curr)) {
            if (is_cfg_edge(edge.kind) && visited.insert(edge.target).second) {
                prev[edge.target] = curr;
                q.push(edge.target);
            }
        }
    }

    if (!found) {
        return {};
    }

    std::vector<insight::NodeId> path;
    insight::NodeId curr = target;
    while (curr != start) {
        path.push_back(curr);
        curr = prev.at(curr);
    }
    path.push_back(start);
    std::reverse(path.begin(), path.end());
    return path;
}

struct PrefixPathSearchResult {
    std::vector<std::vector<insight::NodeId>> paths;
    bool truncated = false;
};

bool can_reach_avoiding(const insight::InsightGraph& graph,
                        insight::NodeId start,
                        insight::NodeId target,
                        const std::unordered_set<insight::NodeId>& blocked) {
    if (start == target) {
        return true;
    }
    std::queue<insight::NodeId> q;
    std::unordered_set<insight::NodeId> visited = blocked;
    if (!visited.insert(start).second) {
        return false;
    }
    q.push(start);
    while (!q.empty()) {
        const insight::NodeId curr = q.front();
        q.pop();
        for (const auto& edge : graph.get_outgoing_edges(curr)) {
            if (!is_cfg_edge(edge.kind)) {
                continue;
            }
            if (edge.target == target) {
                return true;
            }
            if (visited.insert(edge.target).second) {
                q.push(edge.target);
            }
        }
    }
    return false;
}

PrefixPathSearchResult find_cfg_prefix_paths(const insight::InsightGraph& graph,
                                             insight::NodeId start,
                                             insight::NodeId target,
                                             size_t max_paths = 16,
                                             size_t max_depth = 512,
                                             size_t max_steps = 8192) {
    PrefixPathSearchResult result;
    if (start == target) {
        result.paths.push_back({start});
        return result;
    }

    std::vector<insight::NodeId> current = {start};
    std::unordered_set<insight::NodeId> on_path = {start};
    size_t steps = 0;

    std::function<void(insight::NodeId)> dfs = [&](insight::NodeId u) {
        if (u == target) {
            if (result.paths.size() < max_paths) {
                result.paths.push_back(current);
            } else {
                result.truncated = true;
            }
            return;
        }
        if (result.paths.size() >= max_paths) {
            result.truncated = true;
            return;
        }
        if (current.size() >= max_depth || ++steps > max_steps) {
            result.truncated = true;
            return;
        }
        const insight::Node* u_node = graph.get_node(u);
        const bool is_loop_header =
            u_node != nullptr &&
            u_node->category == insight::NodeCategory::Control &&
            u_node->subkind == static_cast<uint32_t>(insight::ControlKind::LoopHeader);

        for (const auto& edge : graph.get_outgoing_edges(u)) {
            if (!is_cfg_edge(edge.kind)) {
                continue;
            }
            if (on_path.contains(edge.target)) {
                continue;
            }
            // At loop headers, prune arms (such as loop bodies with back-edges only) that
            // cannot reach `target` without revisiting a node already on the simple path.
            if (is_loop_header && !can_reach_avoiding(graph, edge.target, target, on_path)) {
                continue;
            }
            on_path.insert(edge.target);
            current.push_back(edge.target);
            dfs(edge.target);
            current.pop_back();
            on_path.erase(edge.target);
            if (result.truncated && (result.paths.size() >= max_paths || steps > max_steps)) {
                return;
            }
        }
    };

    dfs(start);
    if (result.paths.empty()) {
        auto shortest = find_shortest_cfg_path(graph, start, target);
        if (!shortest.empty()) {
            result.paths.push_back(std::move(shortest));
            result.truncated = true;
        }
    }
    return result;
}

uint64_t elapsed_ms_since(std::chrono::steady_clock::time_point start) noexcept {
    const auto delta = std::chrono::steady_clock::now() - start;
    const auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(delta).count();
    return ms > 0 ? static_cast<uint64_t>(ms) : 0ULL;
}

void compute_slice_impact(const insight::InsightGraph& graph,
                          const std::unordered_map<std::string, insight::NodeId>& sym_to_node,
                          const std::vector<std::string>& seed_symbol_ids,
                          size_t& forward_nodes_accum,
                          size_t& backward_nodes_accum,
                          std::unordered_set<std::string>& affected_symbol_ids) {
    if (seed_symbol_ids.empty()) {
        return;
    }

    insight::SDGSlicer slicer(graph);
    std::unordered_set<insight::NodeId> fwd_union;
    std::unordered_set<insight::NodeId> bwd_union;

    for (const auto& sym_id : seed_symbol_ids) {
        const auto it = sym_to_node.find(sym_id);
        if (it == sym_to_node.end()) {
            continue;
        }
        const auto fwd = slicer.forward_slice(it->second, /*interprocedural=*/true);
        const auto bwd = slicer.backward_slice(it->second, /*interprocedural=*/true);
        fwd_union.insert(fwd.slice_nodes.begin(), fwd.slice_nodes.end());
        bwd_union.insert(bwd.slice_nodes.begin(), bwd.slice_nodes.end());
    }

    forward_nodes_accum += fwd_union.size();
    backward_nodes_accum += bwd_union.size();

    auto collect_fn_symbol = [&](const insight::Node* fn_node) {
        if (fn_node == nullptr ||
            fn_node->category != insight::NodeCategory::Symbol ||
            fn_node->subkind != static_cast<uint32_t>(insight::SymbolKind::Function)) {
            return;
        }
        std::string sid = fn_node->get_attribute("telos.symbol_id");
        if (sid.empty()) {
            sid = fn_node->get_attribute("telos.origin_symbol_id");
        }
        if (!sid.empty()) {
            affected_symbol_ids.insert(std::move(sid));
        }
    };

    auto collect_symbols = [&](const std::unordered_set<insight::NodeId>& nodes) {
        for (insight::NodeId nid : nodes) {
            const insight::Node* n = graph.get_node(nid);
            if (n == nullptr) {
                continue;
            }
            if (n->category == insight::NodeCategory::Symbol &&
                n->subkind == static_cast<uint32_t>(insight::SymbolKind::Function)) {
                collect_fn_symbol(n);
            } else if ((n->category == insight::NodeCategory::Data &&
                        n->subkind == static_cast<uint32_t>(insight::DataKind::Variable)) ||
                       (n->category == insight::NodeCategory::Symbol &&
                        n->subkind == static_cast<uint32_t>(insight::SymbolKind::GlobalVar))) {
                const std::string gid = n->get_attribute("telos.global_id");
                if (!gid.empty()) {
                    affected_symbol_ids.insert(gid);
                }
            }
            for (const auto& edge : graph.get_incoming_edges(nid)) {
                if (edge.kind == insight::EdgeKind::CONTAINS) {
                    collect_fn_symbol(graph.get_node(edge.source));
                }
            }
        }
    };

    collect_symbols(fwd_union);
    collect_symbols(bwd_union);
}

void prefix_module_diags(const std::string& mod_name,
                         std::vector<RepairDiagnostic>& dst,
                         std::vector<RepairDiagnostic> src) {
    for (auto& d : src) {
        if (d.json_path.starts_with("$")) {
            d.json_path = mod_name + ":" + d.json_path;
        }
        dst.push_back(std::move(d));
    }
}

void merge_z3_status(ProofCheckStatus& dst, ProofCheckStatus incoming) {
    if (incoming == ProofCheckStatus::Counterexample) {
        dst = ProofCheckStatus::Counterexample;
    } else if (incoming == ProofCheckStatus::Unknown) {
        if (dst != ProofCheckStatus::Counterexample) {
            dst = ProofCheckStatus::Unknown;
        }
    } else if (incoming == ProofCheckStatus::Proven) {
        if (dst == ProofCheckStatus::Skipped) {
            dst = ProofCheckStatus::Proven;
        }
    }
}

bool matches_default_exact(std::string_view name, const std::vector<std::string>& defaults) {
    return std::find(defaults.begin(), defaults.end(), name) != defaults.end();
}

std::optional<insight::NodeId> parse_node_id_attr(std::string_view s) {
    if (s.empty()) {
        return std::nullopt;
    }
    insight::NodeId val = 0;
    const auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), val);
    if (ec == std::errc{} && ptr == s.data() + s.size()) {
        return val;
    }
    return std::nullopt;
}

void populate_taint_config_for_module(const TelosModule& mod,
                                      const ImportedSymbolTable* imports,
                                      bool qualify_fn_names,
                                      const insight::TaintAnalysisConfig& default_taint,
                                      insight::TaintAnalysisConfig& taint_cfg) {
    auto register_taint_role = [&](const std::string& name, TaintRole role) {
        if (name.empty()) {
            return;
        }
        if (role == TaintRole::Source) {
            taint_cfg.source_patterns.push_back(name);
        } else if (role == TaintRole::Sink) {
            taint_cfg.sink_patterns.push_back(name);
        } else if (role == TaintRole::Sanitizer) {
            taint_cfg.sanitizer_patterns.push_back(name);
        }
    };
    for (const auto& ext : mod.externs) {
        const std::string ext_label =
            qualify_fn_names ? (mod.module_name + "::extern::" + ext.c_name) : ext.c_name;
        if (ext.taint_role != TaintRole::None) {
            register_taint_role(ext_label, ext.taint_role);
        } else if (ext.typestate_op == TypestateOp::None) {
            if (matches_default_exact(ext.c_name, default_taint.source_patterns)) {
                taint_cfg.source_patterns.push_back(ext_label);
            }
            if (matches_default_exact(ext.c_name, default_taint.sink_patterns)) {
                taint_cfg.sink_patterns.push_back(ext_label);
            }
            if (matches_default_exact(ext.c_name, default_taint.sanitizer_patterns)) {
                taint_cfg.sanitizer_patterns.push_back(ext_label);
            }
        }
    }
    for (const auto& fn : mod.functions) {
        if (fn.taint_role != TaintRole::None) {
            const std::string label =
                qualify_fn_names ? (mod.module_name + "::" + fn.name) : fn.name;
            register_taint_role(label, fn.taint_role);
        }
    }
    if (!qualify_fn_names && imports != nullptr) {
        for (const auto& [_, view] : imports->modules_by_alias) {
            for (const auto& ifn : view.functions) {
                if (ifn.taint_role != TaintRole::None) {
                    register_taint_role(view.module_name + "::" + ifn.name, ifn.taint_role);
                }
            }
        }
    }
}

void populate_typestate_config_for_module(const TelosModule& mod,
                                          const ImportedSymbolTable* imports,
                                          bool qualify_fn_names,
                                          const insight::TypestateConfig& default_ts,
                                          insight::TypestateConfig& ts_cfg) {
    auto register_typestate_op = [&](const std::string& name, TypestateOp op) {
        if (name.empty()) {
            return;
        }
        if (op == TypestateOp::Open) {
            ts_cfg.open_patterns.push_back(name);
        } else if (op == TypestateOp::Use) {
            ts_cfg.use_patterns.push_back(name);
        } else if (op == TypestateOp::Close) {
            ts_cfg.close_patterns.push_back(name);
        }
    };
    for (const auto& ext : mod.externs) {
        const std::string ext_label =
            qualify_fn_names ? (mod.module_name + "::extern::" + ext.c_name) : ext.c_name;
        if (ext.typestate_op != TypestateOp::None) {
            register_typestate_op(ext_label, ext.typestate_op);
        } else if (ext.taint_role == TaintRole::None) {
            if (matches_default_exact(ext.c_name, default_ts.open_patterns)) {
                ts_cfg.open_patterns.push_back(ext_label);
            }
            if (matches_default_exact(ext.c_name, default_ts.use_patterns)) {
                ts_cfg.use_patterns.push_back(ext_label);
            }
            if (matches_default_exact(ext.c_name, default_ts.close_patterns)) {
                ts_cfg.close_patterns.push_back(ext_label);
            }
        }
    }
    for (const auto& fn : mod.functions) {
        if (fn.typestate_op != TypestateOp::None) {
            const std::string label =
                qualify_fn_names ? (mod.module_name + "::" + fn.name) : fn.name;
            register_typestate_op(label, fn.typestate_op);
        }
    }
    if (!qualify_fn_names && imports != nullptr) {
        for (const auto& [_, view] : imports->modules_by_alias) {
            for (const auto& ifn : view.functions) {
                if (ifn.typestate_op != TypestateOp::None) {
                    register_typestate_op(view.module_name + "::" + ifn.name, ifn.typestate_op);
                }
            }
        }
    }
}

void run_ifds_uninit_pass(
    const insight::InsightGraph& graph,
    const insight::InterproceduralCFG& icfg,
    const std::unordered_map<insight::NodeId, std::string>& node_id_to_json_path,
    TelosVerificationReport& report,
    std::vector<RepairDiagnostic>& diagnostics) {
    insight::UninitializedVariableProblem uninit_problem(graph, icfg);
    insight::IFDSSolver<insight::UninitFact> uninit_solver(uninit_problem, icfg);
    uninit_solver.solve();

    auto warnings = uninit_problem.collect_warnings(uninit_solver);
    auto path_for = [&](insight::NodeId nid) -> std::string {
        auto it = node_id_to_json_path.find(nid);
        return it != node_id_to_json_path.end() ? it->second : std::string("$");
    };

    std::sort(warnings.begin(), warnings.end(), [&](const auto& a, const auto& b) {
        const std::string pa = path_for(a.use_node);
        const std::string pb = path_for(b.use_node);
        if (pa != pb) return pa < pb;
        if (a.variable_name != b.variable_name) return a.variable_name < b.variable_name;
        return a.use_node < b.use_node;
    });

    report.uninit_warnings = warnings.size();
    for (const auto& w : warnings) {
        const std::string json_path = path_for(w.use_node);
        diagnostics.push_back(make_diag(
            SynthStage::Validate,
            ErrorCode::DomainValidationFailed,
            "UninitializedUse",
            json_path,
            "Use of possibly uninitialized variable '" + w.variable_name + "'",
            "variable initialized on all paths before use",
            w.variable_name));
    }
}

void run_ifds_taint_pass(
    const insight::InsightGraph& graph,
    const insight::InterproceduralCFG& icfg,
    const std::unordered_map<insight::NodeId, std::string>& node_id_to_json_path,
    insight::TaintAnalysisConfig taint_cfg,
    const TelosVerifyOptions& opts,
    TelosVerificationReport& report,
    std::vector<RepairDiagnostic>& diagnostics) {
    auto path_for = [&](insight::NodeId nid) -> std::string {
        auto it = node_id_to_json_path.find(nid);
        return it != node_id_to_json_path.end() ? it->second : std::string("$");
    };

    insight::TaintAnalysisProblem taint_problem(graph, icfg, std::move(taint_cfg));
    insight::IFDSSolver<insight::TaintFact> taint_solver(taint_problem, icfg);
    taint_solver.solve();

    auto vulns = taint_problem.collect_vulnerabilities(taint_solver);
    std::sort(vulns.begin(), vulns.end(), [&](const auto& a, const auto& b) {
        const std::string pa = path_for(a.sink_node);
        const std::string pb = path_for(b.sink_node);
        if (pa != pb) return pa < pb;
        if (a.sink_name != b.sink_name) return a.sink_name < b.sink_name;
        if (a.source_name != b.source_name) return a.source_name < b.source_name;
        return a.sink_node < b.sink_node;
    });

    report.taint_violations = vulns.size();
    if (opts.strict_taint) {
        for (const auto& v : vulns) {
            const std::string sink_path = path_for(v.sink_node);
            const std::string src_label =
                v.source_name.empty() ? std::string("taint_source") : v.source_name;
            const std::string snk_label =
                v.sink_name.empty() ? std::string("taint_sink") : v.sink_name;
            diagnostics.push_back(make_diag(
                SynthStage::Validate,
                ErrorCode::DomainValidationFailed,
                "TaintViolation",
                sink_path,
                "Unsanitized tainted data from '" + src_label + "' flows into sink '" +
                    snk_label + "'",
                "tainted value sanitized before reaching sink",
                snk_label));
        }
    }
}

void run_ide_typestate_pass(
    const insight::InsightGraph& graph,
    const insight::InterproceduralCFG& icfg,
    const std::unordered_map<insight::NodeId, std::string>& node_id_to_json_path,
    insight::TypestateConfig ts_cfg,
    const TelosVerifyOptions& opts,
    TelosVerificationReport& report,
    std::vector<RepairDiagnostic>& diagnostics) {
    auto path_for = [&](insight::NodeId nid) -> std::string {
        auto it = node_id_to_json_path.find(nid);
        return it != node_id_to_json_path.end() ? it->second : std::string("$");
    };

    insight::TypestateProblem ts_problem(graph, icfg, std::move(ts_cfg));
    insight::IDESolver<insight::TypestateFact, insight::ResourceState> ts_solver(ts_problem, icfg);
    ts_solver.solve();

    auto raw_violations = ts_problem.collect_violations(ts_solver);
    std::unordered_set<std::string> seen_vkeys;
    for (const auto& v : raw_violations) {
        seen_vkeys.insert(std::to_string(v.site_node) + ":" +
                          std::to_string(v.resource_node) + ":" + v.violation_type);
    }
    auto add_extra_violation = [&](insight::NodeId site_node,
                                   insight::NodeId res_node,
                                   const std::string& vtype) {
        const std::string key =
            std::to_string(site_node) + ":" + std::to_string(res_node) + ":" + vtype;
        if (!seen_vkeys.insert(key).second) {
            return;
        }
        insight::TypestateViolation v;
        v.site_node = site_node;
        v.resource_node = res_node;
        v.violation_type = vtype;
        v.resource_name = ts_problem.get_variable_name(res_node);
        raw_violations.push_back(std::move(v));
    };

    // Supplement 1: Inspect call sites for Bottom join states, POINTS_TO aliases, and
    // open-call overwrites of already-opened resources.
    for (const auto& [nid, node] : graph.nodes()) {
        if (node.category != insight::NodeCategory::Control) {
            continue;
        }
        if (ts_problem.is_close_call(nid) || ts_problem.is_use_call(nid)) {
            const std::string vtype =
                ts_problem.is_close_call(nid) ? "DOUBLE_CLOSE" : "USE_AFTER_CLOSE";
            const auto args = ts_problem.get_call_args(nid);
            const auto ret_sites = icfg.get_return_sites(nid);
            for (const auto& [_, arg_var] : args) {
                std::vector<insight::NodeId> candidates = {arg_var};
                for (const auto& pt_e :
                     graph.get_outgoing_edges(arg_var, insight::EdgeKind::POINTS_TO)) {
                    candidates.push_back(pt_e.target);
                }
                for (insight::NodeId res_id : candidates) {
                    const insight::TypestateFact fact{res_id, false};
                    const insight::ResourceState in_state = ts_solver.get_result_at(nid, fact);
                    bool ret_is_error = false;
                    for (insight::NodeId r : ret_sites) {
                        if (ts_solver.get_result_at(r, fact) == insight::ResourceState::Error) {
                            ret_is_error = true;
                            break;
                        }
                    }
                    if (in_state == insight::ResourceState::Closed ||
                        in_state == insight::ResourceState::Error ||
                        in_state == insight::ResourceState::Bottom ||
                        ret_is_error) {
                        add_extra_violation(nid, res_id, vtype);
                    }
                }
            }
        }
        if (ts_problem.is_open_call(nid)) {
            const insight::NodeId lhs = ts_problem.get_call_lhs(nid);
            if (lhs != 0) {
                const insight::ResourceState in_state =
                    ts_solver.get_result_at(nid, insight::TypestateFact{lhs, false});
                if (in_state == insight::ResourceState::Opened ||
                    in_state == insight::ResourceState::Bottom) {
                    add_extra_violation(nid, lhs, "RESOURCE_LEAK");
                }
            }
        }
    }

    // Supplement 2: Inspect exit nodes where a non-param, non-returned resource reached
    // ResourceState::Bottom (e.g. closed on only one branch of an if/match -> leak on other).
    std::unordered_set<insight::NodeId> checked_exits;
    std::unordered_map<insight::NodeId, insight::NodeId> exit_to_fn_entry;
    for (const auto& [nid, node] : graph.nodes()) {
        if (node.category != insight::NodeCategory::Control) {
            continue;
        }
        const auto ck = static_cast<insight::ControlKind>(node.subkind);
        if (ck == insight::ControlKind::FunctionEntry) {
            for (insight::NodeId ex : icfg.get_exit_nodes(nid)) {
                checked_exits.insert(ex);
                exit_to_fn_entry[ex] = nid;
            }
        } else if ((ck == insight::ControlKind::FunctionExit ||
                    ck == insight::ControlKind::ScopeExit) &&
                   icfg.is_exit_node(nid)) {
            checked_exits.insert(nid);
        }
    }

    auto is_aliased_to = [&](insight::NodeId a, insight::NodeId b) -> bool {
        if (a == 0 || b == 0) {
            return false;
        }
        if (a == b) {
            return true;
        }
        for (const auto& e : graph.get_outgoing_edges(a, insight::EdgeKind::POINTS_TO)) {
            if (e.target == b) return true;
        }
        for (const auto& e : graph.get_outgoing_edges(b, insight::EdgeKind::POINTS_TO)) {
            if (e.target == a) return true;
        }
        return false;
    };

    for (insight::NodeId exit_node : checked_exits) {
        insight::NodeId func_entry = 0;
        const insight::NodeId enclosing_fn = icfg.get_enclosing_function(exit_node);
        if (enclosing_fn != 0) {
            const insight::Node* fn_node = graph.get_node(enclosing_fn);
            if (fn_node != nullptr && fn_node->category == insight::NodeCategory::Control &&
                fn_node->subkind == static_cast<uint32_t>(insight::ControlKind::FunctionEntry)) {
                func_entry = enclosing_fn;
            } else {
                for (const auto& e :
                     graph.get_outgoing_edges(enclosing_fn, insight::EdgeKind::CONTAINS)) {
                    const insight::Node* dest = graph.get_node(e.target);
                    if (dest != nullptr && dest->category == insight::NodeCategory::Control &&
                        dest->subkind ==
                            static_cast<uint32_t>(insight::ControlKind::FunctionEntry)) {
                        func_entry = e.target;
                        break;
                    }
                }
            }
        }
        if (func_entry == 0) {
            if (auto it = exit_to_fn_entry.find(exit_node); it != exit_to_fn_entry.end()) {
                func_entry = it->second;
            }
        }

        std::vector<std::pair<unsigned, insight::NodeId>> fn_params;
        if (func_entry != 0) {
            fn_params = ts_problem.get_callee_params(func_entry);
        } else if (enclosing_fn != 0) {
            fn_params = ts_problem.get_callee_params(enclosing_fn);
        }

        std::vector<insight::NodeId> ret_vars;
        auto collect_ret_vars = [&](insight::NodeId n) {
            if (const insight::Node* pn = graph.get_node(n)) {
                if (auto parsed = parse_node_id_attr(pn->get_attribute("return_var"));
                    parsed.has_value()) {
                    ret_vars.push_back(*parsed);
                }
            }
            for (const auto& e : graph.get_outgoing_edges(n, insight::EdgeKind::RET_FLOW)) {
                ret_vars.push_back(e.target);
            }
        };
        collect_ret_vars(exit_node);
        for (insight::NodeId pred : icfg.get_intra_predecessors(exit_node)) {
            collect_ret_vars(pred);
        }

        const auto& results = ts_solver.get_results_at(exit_node);
        for (const auto& [fact, state] : results) {
            if (fact.is_zero || state != insight::ResourceState::Bottom) {
                continue;
            }
            bool is_param = false;
            for (const auto& [_, p_node] : fn_params) {
                if (is_aliased_to(p_node, fact.resource_node)) {
                    is_param = true;
                    break;
                }
            }
            if (is_param) {
                continue;
            }
            bool is_returned = false;
            for (insight::NodeId rv : ret_vars) {
                if (is_aliased_to(rv, fact.resource_node)) {
                    is_returned = true;
                    break;
                }
            }
            if (is_returned) {
                continue;
            }
            add_extra_violation(exit_node, fact.resource_node, "RESOURCE_LEAK");
        }
    }

    // Deduplicate FunctionExit RESOURCE_LEAK when a more specific ScopeExit already reports it.
    std::unordered_set<insight::NodeId> scope_exit_leaked_resources;
    for (const auto& v : raw_violations) {
        if (v.violation_type == "RESOURCE_LEAK") {
            const insight::Node* n = graph.get_node(v.site_node);
            if (n != nullptr && n->category == insight::NodeCategory::Control &&
                n->subkind == static_cast<uint32_t>(insight::ControlKind::ScopeExit)) {
                scope_exit_leaked_resources.insert(v.resource_node);
            }
        }
    }

    std::vector<insight::TypestateViolation> violations;
    violations.reserve(raw_violations.size());
    for (auto& v : raw_violations) {
        if (v.violation_type == "RESOURCE_LEAK" &&
            scope_exit_leaked_resources.contains(v.resource_node)) {
            const insight::Node* n = graph.get_node(v.site_node);
            if (n != nullptr && n->category == insight::NodeCategory::Control &&
                n->subkind == static_cast<uint32_t>(insight::ControlKind::FunctionExit)) {
                continue;
            }
        }
        violations.push_back(std::move(v));
    }

    std::sort(violations.begin(), violations.end(), [&](const auto& a, const auto& b) {
        const std::string pa = path_for(a.site_node);
        const std::string pb = path_for(b.site_node);
        if (pa != pb) return pa < pb;
        if (a.violation_type != b.violation_type) return a.violation_type < b.violation_type;
        if (a.resource_name != b.resource_name) return a.resource_name < b.resource_name;
        return a.site_node < b.site_node;
    });

    report.typestate_violations = violations.size();
    if (opts.strict_typestate) {
        for (const auto& v : violations) {
            const std::string site_path = path_for(v.site_node);
            const std::string res_name =
                v.resource_name.empty() ? std::string("<resource>") : v.resource_name;
            diagnostics.push_back(make_diag(
                SynthStage::Validate,
                ErrorCode::DomainValidationFailed,
                "TypestateViolation",
                site_path,
                v.violation_type + " on resource '" + res_name + "'",
                "valid resource open -> use* -> close lifecycle",
                v.violation_type));
        }
    }
}

void run_concurrency_pass(
    const insight::InsightGraph& graph,
    const insight::InterproceduralCFG& icfg,
    const std::unordered_map<insight::NodeId, std::string>& node_id_to_json_path,
    const TelosVerifyOptions& opts,
    TelosVerificationReport& report,
    std::vector<RepairDiagnostic>& diagnostics) {
    auto path_for = [&](insight::NodeId nid) -> std::string {
        auto it = node_id_to_json_path.find(nid);
        return it != node_id_to_json_path.end() ? it->second : std::string("$");
    };

    insight::ConcurrencyConfig conc_cfg;
    conc_cfg.check_deadlocks = true;
    conc_cfg.check_lock_leaks = true;
    conc_cfg.check_data_races = true;
    conc_cfg.verify_smt = false;

    insight::ConcurrencyAnalyzer conc_analyzer(graph, icfg, conc_cfg);
    insight::ConcurrencyReport conc_report = conc_analyzer.analyze();

    std::sort(conc_report.findings.begin(), conc_report.findings.end(),
              [&](const insight::ConcurrencyFinding& a, const insight::ConcurrencyFinding& b) {
                  const std::string pa = path_for(a.site_node);
                  const std::string pb = path_for(b.site_node);
                  if (pa != pb) return pa < pb;
                  if (a.kind != b.kind) {
                      return static_cast<int>(a.kind) < static_cast<int>(b.kind);
                  }
                  if (a.description != b.description) return a.description < b.description;
                  return a.site_node < b.site_node;
              });

    report.concurrency_violations = conc_report.findings.size();
    if (opts.strict_concurrency) {
        for (const auto& f : conc_report.findings) {
            const std::string site_path = path_for(f.site_node);
            const std::string kind_str(insight::finding_kind_to_string(f.kind));
            std::string msg = kind_str + ": " + f.description;
            if (f.kind == insight::ConcurrencyFindingKind::DeadlockCycle &&
                !f.cycle_summary.empty()) {
                msg += " [cycle: ";
                for (size_t ci = 0; ci < f.cycle_summary.size(); ++ci) {
                    if (ci > 0) msg += " | ";
                    msg += f.cycle_summary[ci];
                }
                msg += "]";
            }
            diagnostics.push_back(make_diag(
                SynthStage::Validate,
                ErrorCode::DomainValidationFailed,
                "ConcurrencyViolation",
                site_path,
                std::move(msg),
                "deadlock-free and race-free lock discipline",
                kind_str));
        }
    }
}

std::string canonical_sync_target_key(const Expr& expr, uint32_t depth = 0) {
    if (depth > 128u) return {};
    return std::visit(
        [&](const auto& node) -> std::string {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Var>) {
                return node.name;
            } else if constexpr (std::is_same_v<T, Expr::Borrow> || std::is_same_v<T, Expr::BorrowMut>) {
                return node.var_name;
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                return node.operand ? canonical_sync_target_key(*node.operand, depth + 1) : std::string{};
            } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                return node.arc ? canonical_sync_target_key(*node.arc, depth + 1) : std::string{};
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                const std::string base = node.base ? canonical_sync_target_key(*node.base, depth + 1) : std::string{};
                return base.empty() ? node.field_name : (base + "." + node.field_name);
            } else {
                return {};
            }
        },
        expr.node);
}

void check_m9_expr_lock_discipline(
    const Expr& expr,
    const std::string& path,
    const std::vector<std::string>& held_mutexes,
    const TelosVerifyOptions& opts,
    TelosVerificationReport& report,
    std::vector<RepairDiagnostic>& diagnostics,
    uint32_t depth = 0) {
    if (depth > 128u) return;
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                const std::string mkey = node.mutex ? canonical_sync_target_key(*node.mutex) : std::string{};
                const bool held = !mkey.empty() &&
                                  std::find(held_mutexes.begin(), held_mutexes.end(), mkey) != held_mutexes.end();
                if (!held) {
                    ++report.concurrency_violations;
                    if (opts.strict_concurrency) {
                        diagnostics.push_back(make_diag(
                            SynthStage::Validate,
                            ErrorCode::DomainValidationFailed,
                            "CondVarWaitWithoutLock",
                            path,
                            "condvar_wait_timeout must be called lexically inside with_lock holding the same mutex ('" + mkey + "')",
                            "enclosing with_lock on matching mutex",
                            mkey));
                    }
                }
                if (node.condvar) check_m9_expr_lock_discipline(*node.condvar, path + ".condvar", held_mutexes, opts, report, diagnostics, depth + 1);
                if (node.mutex) check_m9_expr_lock_discipline(*node.mutex, path + ".mutex", held_mutexes, opts, report, diagnostics, depth + 1);
                if (node.timeout_ns) check_m9_expr_lock_discipline(*node.timeout_ns, path + ".timeout_ns", held_mutexes, opts, report, diagnostics, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Unary> || std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast> || std::is_same_v<T, Expr::BitCast> ||
                                 std::is_same_v<T, Expr::FnPtrIsNull>) {
                if (node.operand) check_m9_expr_lock_discipline(*node.operand, path, held_mutexes, opts, report, diagnostics, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) check_m9_expr_lock_discipline(*node.lhs, path, held_mutexes, opts, report, diagnostics, depth + 1);
                if (node.rhs) check_m9_expr_lock_discipline(*node.rhs, path, held_mutexes, opts, report, diagnostics, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Call> || std::is_same_v<T, Expr::Spawn>) {
                for (const auto& a : node.args) check_m9_expr_lock_discipline(a, path, held_mutexes, opts, report, diagnostics, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                if (node.callee) check_m9_expr_lock_discipline(*node.callee, path, held_mutexes, opts, report, diagnostics, depth + 1);
                for (const auto& a : node.args) check_m9_expr_lock_discipline(a, path, held_mutexes, opts, report, diagnostics, depth + 1);
            }
        },
        expr.node);
}

void check_m9_stmts_lock_discipline(
    const std::vector<Stmt>& stmts,
    const std::string& path,
    std::vector<std::string>& held_mutexes,
    std::vector<std::pair<std::string, bool>>& held_rwlocks,
    const TelosVerifyOptions& opts,
    TelosVerificationReport& report,
    std::vector<RepairDiagnostic>& diagnostics,
    uint32_t depth = 0) {
    if (depth > 128u) return;
    for (size_t i = 0; i < stmts.size(); ++i) {
        const std::string spath = path + "[" + std::to_string(i) + "]";
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (node.init.has_value()) {
                        check_m9_expr_lock_discipline(*node.init, spath + ".init", held_mutexes, opts, report, diagnostics);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::Assign> || std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    check_m9_expr_lock_discipline(node.value, spath + ".value", held_mutexes, opts, report, diagnostics);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    check_m9_expr_lock_discipline(node.expr, spath + ".expr", held_mutexes, opts, report, diagnostics);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value.has_value()) {
                        check_m9_expr_lock_discipline(*node.value, spath + ".value", held_mutexes, opts, report, diagnostics);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    check_m9_expr_lock_discipline(node.cond, spath + ".cond", held_mutexes, opts, report, diagnostics);
                    check_m9_stmts_lock_discipline(node.then_body, spath + ".then_body", held_mutexes, held_rwlocks, opts, report, diagnostics, depth + 1);
                    check_m9_stmts_lock_discipline(node.else_body, spath + ".else_body", held_mutexes, held_rwlocks, opts, report, diagnostics, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    check_m9_expr_lock_discipline(node.cond, spath + ".cond", held_mutexes, opts, report, diagnostics);
                    check_m9_stmts_lock_discipline(node.body, spath + ".body", held_mutexes, held_rwlocks, opts, report, diagnostics, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    check_m9_expr_lock_discipline(node.scrutinee, spath + ".scrutinee", held_mutexes, opts, report, diagnostics);
                    for (size_t j = 0; j < node.arms.size(); ++j) {
                        check_m9_stmts_lock_discipline(node.arms[j].body, spath + ".arms[" + std::to_string(j) + "].body",
                                                       held_mutexes, held_rwlocks, opts, report, diagnostics, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    const std::string mkey = canonical_sync_target_key(node.mutex_expr);
                    held_mutexes.push_back(mkey);
                    check_m9_stmts_lock_discipline(node.body, spath + ".body", held_mutexes, held_rwlocks, opts, report, diagnostics, depth + 1);
                    held_mutexes.pop_back();
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    const std::string mkey = canonical_sync_target_key(node.mutex);
                    const bool held = !mkey.empty() &&
                                      std::find(held_mutexes.begin(), held_mutexes.end(), mkey) != held_mutexes.end();
                    if (!held) {
                        ++report.concurrency_violations;
                        if (opts.strict_concurrency) {
                            diagnostics.push_back(make_diag(
                                SynthStage::Validate,
                                ErrorCode::DomainValidationFailed,
                                "CondVarWaitWithoutLock",
                                spath,
                                "condvar_wait must be called lexically inside with_lock holding the same mutex ('" + mkey + "')",
                                "enclosing with_lock on matching mutex",
                                mkey));
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> || std::is_same_v<T, Stmt::WithWriteLock>) {
                    constexpr bool is_write = std::is_same_v<T, Stmt::WithWriteLock>;
                    const std::string rkey = canonical_sync_target_key(node.rwlock_expr);
                    if (!rkey.empty()) {
                        for (const auto& [hk, hwrite] : held_rwlocks) {
                            if (hk == rkey && (is_write || hwrite)) {
                                ++report.concurrency_violations;
                                if (opts.strict_concurrency) {
                                    diagnostics.push_back(make_diag(
                                        SynthStage::Validate,
                                        ErrorCode::DomainValidationFailed,
                                        "ConcurrencyViolation",
                                        spath,
                                        std::string(is_write ? "RwLock self-deadlock/upgrade deadlock acquiring write lock on '"
                                                             : "RwLock self-deadlock acquiring read lock while holding write lock on '") +
                                            rkey + "'",
                                        "deadlock-free rwlock discipline",
                                        rkey));
                                }
                                break;
                            }
                        }
                    }
                    held_rwlocks.emplace_back(rkey, is_write);
                    check_m9_stmts_lock_discipline(node.body, spath + ".body", held_mutexes, held_rwlocks, opts, report, diagnostics, depth + 1);
                    held_rwlocks.pop_back();
                }
            },
            stmts[i].node);
    }
}

void run_m9_concurrency_rules_for_module(
    const TelosModule& mod,
    const std::string& prefix,
    const TelosVerifyOptions& opts,
    TelosVerificationReport& report,
    std::vector<RepairDiagnostic>& diagnostics) {
    for (size_t i = 0; i < mod.functions.size(); ++i) {
        std::vector<std::string> held_mutexes;
        std::vector<std::pair<std::string, bool>> held_rwlocks;
        const std::string fpath = prefix + "$.functions[" + std::to_string(i) + "].body";
        check_m9_stmts_lock_discipline(
            mod.functions[i].body, fpath, held_mutexes, held_rwlocks, opts, report, diagnostics);
    }
}

GraphGateOptions make_graph_gate_options(const TelosVerifyOptions& opts) {
    GraphGateOptions g;
    g.enable_insight_deep_analysis = opts.enable_insight_deep_analysis;
    g.strict_constant_time = opts.strict_constant_time;
    g.strict_mutual_recursion = opts.strict_mutual_recursion;
    g.strict_lock_hazards = opts.strict_lock_hazards;
    g.strict_lock_blocking = opts.strict_lock_blocking;
    g.strict_lock_alloc = opts.strict_lock_alloc;
    g.strict_hot_loop_hazards = opts.strict_hot_loop_hazards;
    g.max_stack_depth = opts.max_stack_depth;
    g.max_modref_clusters = opts.max_modref_clusters;
    return g;
}

void merge_graph_gate_summary(TelosVerificationReport& rep, const GraphGateSummary& s) {
    rep.lcp_constants_found += s.lcp_constants_found;
    rep.lcp_branches_pruned += s.lcp_branches_pruned;
    rep.alias_edges_materialized += s.alias_edges_materialized;
    rep.memory_ssa_annotations += s.memory_ssa_annotations;
    rep.svfg_edges_materialized += s.svfg_edges_materialized;
    rep.cdg_edges_materialized += s.cdg_edges_materialized;
    rep.constant_time_fns_verified += s.constant_time_fns_verified;
    rep.constant_time_violations += s.constant_time_violations;
    rep.mutual_recursion_sccs += s.mutual_recursion_sccs;
    rep.lock_hazards += s.lock_hazards;
    rep.hot_loop_hazards += s.hot_loop_hazards;
    rep.max_call_depth = std::max(rep.max_call_depth, s.max_call_depth);
    rep.modref_cluster_count = std::max(rep.modref_cluster_count, s.modref_cluster_count);
    rep.provenance_findings.insert(
        rep.provenance_findings.end(), s.provenance_findings.begin(), s.provenance_findings.end());
    rep.hot_loop_findings.insert(
        rep.hot_loop_findings.end(), s.hot_loop_findings.begin(), s.hot_loop_findings.end());
    rep.lock_hazard_findings.insert(
        rep.lock_hazard_findings.end(), s.lock_hazard_findings.begin(),
        s.lock_hazard_findings.end());
}

// Evaluate a formatted SMT branch condition string over LCP-proven signed integer constants.
// Returns std::nullopt unless EVERY variable referenced in `cond_expr` resolves to an LCP
// constant, at least one variable was resolved via LCP, and all arithmetic is overflow-free.
std::optional<bool> eval_lcp_branch_condition(
    std::string_view cond_expr,
    const std::unordered_map<std::string, int64_t>& node_consts) {
    if (cond_expr.empty() || node_consts.empty()) {
        return std::nullopt;
    }

    struct Val {
        bool is_bool = false;
        bool b = false;
        int64_t i = 0;
    };

    size_t pos = 0;
    bool used_lcp_var = false;

    auto skip_ws = [&]() {
        while (pos < cond_expr.size() &&
               std::isspace(static_cast<unsigned char>(cond_expr[pos]))) {
            ++pos;
        }
    };

    auto lookup_var_const = [&](std::string_view tok) -> std::optional<int64_t> {
        if (tok.ends_with("__len") || tok.ends_with("__deref") ||
            tok.find("__field_") != std::string_view::npos) {
            return std::nullopt;
        }
        if (const size_t npos = tok.rfind("__n"); npos != std::string_view::npos) {
            const size_t vpos = tok.find("_v", npos + 3);
            if (vpos != std::string_view::npos && vpos > npos + 3) {
                bool digits_ok = true;
                for (size_t k = npos + 3; k < vpos; ++k) {
                    if (!std::isdigit(static_cast<unsigned char>(tok[k]))) {
                        digits_ok = false;
                        break;
                    }
                }
                if (digits_ok) {
                    const std::string nkey(tok.substr(npos, vpos - npos));
                    if (const auto it = node_consts.find(nkey); it != node_consts.end()) {
                        return it->second;
                    }
                }
            }
        }
        if (const auto it = node_consts.find(std::string(tok)); it != node_consts.end()) {
            return it->second;
        }
        return std::nullopt;
    };

    auto parse_expr = [&](auto& self, uint32_t depth) -> std::optional<Val> {
        if (depth > 128u) return std::nullopt;
        skip_ws();
        if (pos >= cond_expr.size()) return std::nullopt;

        if (cond_expr[pos] == '(') {
            ++pos;
            skip_ws();
            if (pos >= cond_expr.size()) return std::nullopt;

            // Prefix unary `(- x)` or `(! x)`
            if (cond_expr[pos] == '!' &&
                (pos + 1 >= cond_expr.size() || cond_expr[pos + 1] != '=')) {
                ++pos;
                const auto sub = self(self, depth + 1);
                if (!sub.has_value()) return std::nullopt;
                skip_ws();
                if (pos >= cond_expr.size() || cond_expr[pos] != ')') return std::nullopt;
                ++pos;
                const bool bv = sub->is_bool ? sub->b : (sub->i != 0);
                return Val{true, !bv, 0};
            }
            if (cond_expr[pos] == '-' && pos + 1 < cond_expr.size() &&
                std::isspace(static_cast<unsigned char>(cond_expr[pos + 1]))) {
                ++pos;
                const auto sub = self(self, depth + 1);
                if (!sub.has_value() || sub->is_bool) return std::nullopt;
                skip_ws();
                if (pos >= cond_expr.size() || cond_expr[pos] != ')') return std::nullopt;
                ++pos;
                if (sub->i == std::numeric_limits<int64_t>::min()) return std::nullopt;
                return Val{false, false, -sub->i};
            }

            const auto lhs = self(self, depth + 1);
            if (!lhs.has_value()) return std::nullopt;
            skip_ws();
            if (pos >= cond_expr.size()) return std::nullopt;
            if (cond_expr[pos] == ')') {
                ++pos;
                return lhs;
            }

            // Parse binary operator token
            const size_t op_start = pos;
            while (pos < cond_expr.size() &&
                   !std::isspace(static_cast<unsigned char>(cond_expr[pos])) &&
                   cond_expr[pos] != '(' && cond_expr[pos] != ')' &&
                   !std::isalnum(static_cast<unsigned char>(cond_expr[pos])) &&
                   cond_expr[pos] != '_') {
                ++pos;
            }
            const std::string_view op = cond_expr.substr(op_start, pos - op_start);
            const auto rhs = self(self, depth + 1);
            if (!rhs.has_value()) return std::nullopt;
            skip_ws();
            if (pos >= cond_expr.size() || cond_expr[pos] != ')') return std::nullopt;
            ++pos;

            if (op == "&&") {
                const bool lb = lhs->is_bool ? lhs->b : (lhs->i != 0);
                const bool rb = rhs->is_bool ? rhs->b : (rhs->i != 0);
                return Val{true, lb && rb, 0};
            }
            if (op == "||") {
                const bool lb = lhs->is_bool ? lhs->b : (lhs->i != 0);
                const bool rb = rhs->is_bool ? rhs->b : (rhs->i != 0);
                return Val{true, lb || rb, 0};
            }
            if (lhs->is_bool || rhs->is_bool) {
                return std::nullopt;
            }
            if (op == "==") return Val{true, lhs->i == rhs->i, 0};
            if (op == "!=") return Val{true, lhs->i != rhs->i, 0};
            if (op == "<") return Val{true, lhs->i < rhs->i, 0};
            if (op == "<=") return Val{true, lhs->i <= rhs->i, 0};
            if (op == ">") return Val{true, lhs->i > rhs->i, 0};
            if (op == ">=") return Val{true, lhs->i >= rhs->i, 0};
            if (op == "+") {
                int64_t r = 0;
                if (__builtin_add_overflow(lhs->i, rhs->i, &r)) return std::nullopt;
                return Val{false, false, r};
            }
            if (op == "-") {
                int64_t r = 0;
                if (__builtin_sub_overflow(lhs->i, rhs->i, &r)) return std::nullopt;
                return Val{false, false, r};
            }
            if (op == "*") {
                int64_t r = 0;
                if (__builtin_mul_overflow(lhs->i, rhs->i, &r)) return std::nullopt;
                return Val{false, false, r};
            }
            if (op == "/") {
                if (rhs->i == 0 ||
                    (lhs->i == std::numeric_limits<int64_t>::min() && rhs->i == -1)) {
                    return std::nullopt;
                }
                return Val{false, false, lhs->i / rhs->i};
            }
            return std::nullopt;
        }

        // Integer literal
        if (std::isdigit(static_cast<unsigned char>(cond_expr[pos]))) {
            const size_t start = pos;
            while (pos < cond_expr.size() &&
                   std::isdigit(static_cast<unsigned char>(cond_expr[pos]))) {
                ++pos;
            }
            int64_t iv = 0;
            const auto [ptr, ec] =
                std::from_chars(cond_expr.data() + start, cond_expr.data() + pos, iv);
            if (ec != std::errc{} || ptr != cond_expr.data() + pos) {
                return std::nullopt;
            }
            return Val{false, false, iv};
        }

        // Identifier
        if (std::isalpha(static_cast<unsigned char>(cond_expr[pos])) || cond_expr[pos] == '_') {
            const size_t start = pos;
            while (pos < cond_expr.size() &&
                   (std::isalnum(static_cast<unsigned char>(cond_expr[pos])) ||
                    cond_expr[pos] == '_')) {
                ++pos;
            }
            const std::string_view tok = cond_expr.substr(start, pos - start);
            const auto cv = lookup_var_const(tok);
            if (!cv.has_value()) return std::nullopt;
            used_lcp_var = true;
            return Val{false, false, *cv};
        }

        return std::nullopt;
    };

    const auto res = parse_expr(parse_expr, 0);
    skip_ws();
    if (!res.has_value() || pos != cond_expr.size() || !used_lcp_var) {
        return std::nullopt;
    }
    return res->is_bool ? res->b : (res->i != 0);
}

void run_smt_branch_pass(
    const insight::InsightGraph& graph,
    const insight::InterproceduralCFG& icfg,
    const std::vector<BranchRecord>& branches,
    const TelosVerifyOptions& opts,
    TelosVerificationReport& report,
    VerificationCertificate& cert,
    std::vector<RepairDiagnostic>& diagnostics,
    const std::unordered_map<insight::NodeId, std::unordered_map<std::string, int64_t>>*
        lcp_node_constants = nullptr) {
    const insight::SMTPathVerifier smt(opts.smt_timeout_ms);
    bool saw_cex = false;
    bool saw_unknown = false;

    if (branches.empty()) {
        ProofCheckResult chk;
        chk.name = "branch_feasibility";
        chk.status = ProofCheckStatus::Proven;
        chk.elapsed_ms = 0;
        chk.detail = "0 branches checked; vacuously feasible";
        cert.checks.push_back(std::move(chk));
        merge_z3_status(cert.z3_status, ProofCheckStatus::Proven);
        return;
    }

    for (const auto& br : branches) {
        const auto t0 = std::chrono::steady_clock::now();
        report.checked_branches.push_back(br.json_path + ": " + br.condition_expr);

        // Stage 2 Feed-Forward: O(1) LCP dead-branch pruning before spawning Z3 SMT solver
        if (lcp_node_constants != nullptr) {
            if (const auto cit = lcp_node_constants->find(br.branch_node);
                cit != lcp_node_constants->end()) {
                if (const auto static_cond =
                        eval_lcp_branch_condition(br.condition_expr, cit->second);
                    static_cond.has_value()) {
                    ++report.lcp_branches_pruned;
                    ++report.dead_branches;
                    saw_cex = true;

                    const std::string dead_arm = *static_cond ? "else" : "then";
                    const uint64_t elapsed = elapsed_ms_since(t0);

                    ProofCheckResult chk;
                    chk.name = br.json_path;
                    chk.status = ProofCheckStatus::Counterexample;
                    chk.elapsed_ms = elapsed;
                    chk.detail = "LCP-pruned infeasible " + dead_arm +
                                 " branch for condition '" + br.condition_expr + "'";
                    cert.checks.push_back(std::move(chk));

                    if (opts.strict_dead_branches) {
                        diagnostics.push_back(make_diag(
                            SynthStage::FormalProof,
                            ErrorCode::DomainValidationFailed,
                            "DeadBranch",
                            br.json_path,
                            "Branch condition '" + br.condition_expr +
                                "' has an infeasible " + dead_arm +
                                " path (statically proved by LCP)",
                            "both then and else paths satisfiable",
                            br.condition_expr));
                    }
                    continue;
                }
            }
        }

        const insight::PathFeasibilityResult local_then =
            smt.verify_path({br.branch_node, br.then_entry}, graph, icfg);
        const insight::PathFeasibilityResult local_else =
            smt.verify_path({br.branch_node, br.else_entry}, graph, icfg);

        const bool local_then_dead = (local_then.status == insight::PathFeasibility::Infeasible);
        const bool local_else_dead = (local_else.status == insight::PathFeasibility::Infeasible);

        const PrefixPathSearchResult prefix_res =
            find_cfg_prefix_paths(graph, br.fn_entry, br.branch_node);

        insight::PathFeasibilityResult then_res = local_then;
        insight::PathFeasibilityResult else_res = local_else;

        if (prefix_res.paths.empty()) {
            if (!prefix_res.truncated) {
                then_res.status = insight::PathFeasibility::Infeasible;
                then_res.unsat_proof = "UNSAT: branch unreachable from function entry";
                else_res.status = insight::PathFeasibility::Infeasible;
                else_res.unsat_proof = "UNSAT: branch unreachable from function entry";
            } else {
                if (!local_then_dead) {
                    then_res.status = insight::PathFeasibility::Unknown;
                }
                if (!local_else_dead) {
                    else_res.status = insight::PathFeasibility::Unknown;
                }
            }
        } else {
            if (!local_then_dead) {
                std::vector<std::vector<insight::NodeId>> then_paths;
                then_paths.reserve(prefix_res.paths.size());
                for (const auto& pref : prefix_res.paths) {
                    auto tp = pref;
                    tp.push_back(br.then_entry);
                    then_paths.push_back(std::move(tp));
                }
                then_res = smt.verify_candidate_paths(then_paths, graph, icfg);
                if (prefix_res.truncated &&
                    then_res.status == insight::PathFeasibility::Infeasible) {
                    then_res.status = insight::PathFeasibility::Unknown;
                }
            }
            if (!local_else_dead) {
                std::vector<std::vector<insight::NodeId>> else_paths;
                else_paths.reserve(prefix_res.paths.size());
                for (const auto& pref : prefix_res.paths) {
                    auto ep = pref;
                    ep.push_back(br.else_entry);
                    else_paths.push_back(std::move(ep));
                }
                else_res = smt.verify_candidate_paths(else_paths, graph, icfg);
                if (prefix_res.truncated &&
                    else_res.status == insight::PathFeasibility::Infeasible) {
                    else_res.status = insight::PathFeasibility::Unknown;
                }
            }
        }

        const uint64_t elapsed = elapsed_ms_since(t0);
        const bool then_dead =
            local_then_dead ||
            (!prefix_res.truncated && then_res.status == insight::PathFeasibility::Infeasible);
        const bool else_dead =
            local_else_dead ||
            (!prefix_res.truncated && else_res.status == insight::PathFeasibility::Infeasible);

        if (then_dead || else_dead) {
            ++report.dead_branches;
            saw_cex = true;

            std::string dead_arm;
            if (then_dead && else_dead) {
                dead_arm = "then and else";
            } else if (then_dead) {
                dead_arm = "then";
            } else {
                dead_arm = "else";
            }

            ProofCheckResult chk;
            chk.name = br.json_path;
            chk.status = ProofCheckStatus::Counterexample;
            chk.elapsed_ms = elapsed;
            chk.detail = "Infeasible " + dead_arm + " branch for condition '" + br.condition_expr + "'";
            cert.checks.push_back(std::move(chk));

            if (opts.strict_dead_branches) {
                diagnostics.push_back(make_diag(
                    SynthStage::FormalProof,
                    ErrorCode::DomainValidationFailed,
                    "DeadBranch",
                    br.json_path,
                    "Branch condition '" + br.condition_expr + "' has an infeasible " +
                        dead_arm + " path",
                    "both then and else paths satisfiable",
                    br.condition_expr));
            }
        } else if (then_res.status == insight::PathFeasibility::Unknown ||
                   else_res.status == insight::PathFeasibility::Unknown) {
            saw_unknown = true;
            ProofCheckResult chk;
            chk.name = br.json_path;
            chk.status = ProofCheckStatus::Unknown;
            chk.elapsed_ms = elapsed;
            chk.detail = "SMT solver returned Unknown for condition '" + br.condition_expr + "'";
            cert.checks.push_back(std::move(chk));
        } else {
            ProofCheckResult chk;
            chk.name = br.json_path;
            chk.status = ProofCheckStatus::Proven;
            chk.elapsed_ms = elapsed;
            chk.detail = "Both branches satisfiable for '" + br.condition_expr + "'";
            cert.checks.push_back(std::move(chk));
        }
    }

    if (saw_cex) {
        merge_z3_status(cert.z3_status, ProofCheckStatus::Counterexample);
    } else if (saw_unknown) {
        merge_z3_status(cert.z3_status, ProofCheckStatus::Unknown);
    } else {
        merge_z3_status(cert.z3_status, ProofCheckStatus::Proven);
    }
}

}  // namespace

TelosVerifyOutcome TelosVerifier::verify(const TelosModule& mod, TelosVerifyOptions opts) {
    return verify_with_imports(mod, nullptr, opts, nullptr, nullptr, nullptr);
}

TelosVerifyOutcome TelosVerifier::verify_with_imports(const TelosModule& mod,
                                                      const ImportedSymbolTable* imports,
                                                      TelosVerifyOptions opts,
                                                      IVcProofCache* proof_cache,
                                                      size_t* cache_hits_out,
                                                      size_t* cache_misses_out) {
    if (cache_hits_out != nullptr) {
        *cache_hits_out = 0;
    }
    if (cache_misses_out != nullptr) {
        *cache_misses_out = 0;
    }

    TelosVerifyOutcome outcome;

    // Stage 0: IR version & Zero-Overhead Monomorphization Pass (ir_version 6 generics -> concrete IR)
    if (mod.ir_version < 1 || mod.ir_version > kMaxIrVersion) {
        outcome.ok = false;
        outcome.diagnostics.push_back(make_diag(
            SynthStage::Validate,
            ErrorCode::EnumConstraintViolation,
            "InvalidIrVersion",
            "$.ir_version",
            "Unsupported Telos IR version " + std::to_string(mod.ir_version),
            "1 | 2 | 3 | 4 | 5 | 6",
            std::to_string(mod.ir_version)));
        return outcome;
    }
    MonomorphizeOutcome mono = TelosMonomorphizer::monomorphize(mod, imports);
    if (!mono.ok) {
        outcome.ok = false;
        outcome.diagnostics = std::move(mono.diagnostics);
        return outcome;
    }
    const TelosModule& concrete_mod = mono.module;

    // Stage 1: Static Type, Symbol, Effect & Control-Flow Check
    const TypeCheckResult tc = TelosTypeChecker{}.check(concrete_mod, imports);
    if (!tc.ok) {
        outcome.ok = false;
        outcome.diagnostics = tc.diagnostics;
        return outcome;
    }

    // Stage 1b: Lexical Affine Ownership & Scoped Borrow Check
    const BorrowCheckResult bc = TelosBorrowChecker{}.check(concrete_mod, imports);
    if (!bc.ok) {
        outcome.ok = false;
        outcome.diagnostics = bc.diagnostics;
        return outcome;
    }

    // Stage 2: Lower verified-typed IR to InsightGraph
    LoweredGraph lowered = lower_to_insight_graph(concrete_mod, 0, imports);
    outcome.report.graph_nodes = lowered.graph.node_count();
    outcome.report.graph_edges = lowered.graph.edge_count();

    const insight::InterproceduralCFG icfg(lowered.graph);

    // Stage 3: IFDS Uninitialized Variable Analysis
    run_ifds_uninit_pass(
        lowered.graph, icfg, lowered.node_id_to_json_path, outcome.report, outcome.diagnostics);

    // Stage 3b: insight_analysis IFDS Taint & IDE Typestate Security Gates
    {
        const insight::TaintAnalysisConfig default_taint = insight::default_taint_config();
        insight::TaintAnalysisConfig taint_cfg{};
        populate_taint_config_for_module(
            concrete_mod, imports, /*qualify_fn_names=*/false, default_taint, taint_cfg);
        run_ifds_taint_pass(
            lowered.graph, icfg, lowered.node_id_to_json_path, std::move(taint_cfg), opts,
            outcome.report, outcome.diagnostics);

        const insight::TypestateConfig default_ts{};
        insight::TypestateConfig ts_cfg{{}, {}, {}};
        populate_typestate_config_for_module(
            concrete_mod, imports, /*qualify_fn_names=*/false, default_ts, ts_cfg);
        run_ide_typestate_pass(
            lowered.graph, icfg, lowered.node_id_to_json_path, std::move(ts_cfg), opts,
            outcome.report, outcome.diagnostics);
    }

    // Stage 3c: insight_analysis ConcurrencyAnalyzer (DeadlockCycle, DoubleLock, Lock Leak, Data Race)
    run_concurrency_pass(
        lowered.graph, icfg, lowered.node_id_to_json_path, opts, outcome.report,
        outcome.diagnostics);
    run_m9_concurrency_rules_for_module(
        concrete_mod, "", opts, outcome.report, outcome.diagnostics);

    // Stage 3d: Milestone B1 Deep-Analysis Bundle & Systems-Safety Graph Gates
    GraphGateOutcome gate_outcome = run_module_graph_gates(
        concrete_mod,
        imports,
        lowered.graph,
        lowered.node_id_to_json_path,
        lowered.fn_entry_nodes,
        lowered.branches,
        make_graph_gate_options(opts));
    outcome.report.graph_nodes = lowered.graph.node_count();
    outcome.report.graph_edges = lowered.graph.edge_count();
    merge_graph_gate_summary(outcome.report, gate_outcome.summary);
    for (auto& gd : gate_outcome.diagnostics) {
        outcome.diagnostics.push_back(std::move(gd));
    }

    // Stage 4: Z3 SMT Branch Feasibility Proof Gate (with LCP dead-branch pruning)
    VerificationCertificate cert;
    run_smt_branch_pass(
        lowered.graph, icfg, lowered.branches, opts, outcome.report, cert, outcome.diagnostics,
        &gate_outcome.summary.lcp_node_constants);

    // Stage 4b: Modular Z3 Bitvector VC Proof Gate (Contracts, Overflow/Div0 Safety, Inductive Loops)
    if (opts.verify_contracts) {
        VcProofOptions vc_opts;
        vc_opts.check_overflow = opts.strict_overflow_checks;
        vc_opts.check_all_functions_overflow = opts.verify_all_functions_overflow;
        vc_opts.strict_tautological_ensures = opts.strict_tautological_ensures;
        vc_opts.timeout_ms = opts.smt_timeout_ms;
        vc_opts.auto_synth_invariants = opts.auto_synth_invariants;
        vc_opts.synth_timeout_ms = opts.synth_timeout_ms;

        VcProofSummary vc_res = TelosVcProver::verify_module(
            concrete_mod, vc_opts, imports, proof_cache, cache_hits_out, cache_misses_out,
            &gate_outcome.summary.vc_hints);
        outcome.report.vc_checks_passed = vc_res.checks_passed;
        outcome.report.vc_checks_failed = vc_res.checks_failed;
        outcome.report.loops_proved = vc_res.loops_proved;
        outcome.report.slice_bounds_proved = vc_res.slice_bounds_proved;
        outcome.report.overflow_proved = vc_res.overflow_proved;
        outcome.report.overflow_proved_fn_ids = std::move(vc_res.overflow_proved_fn_ids);
        outcome.report.loops_proved_fn_ids = std::move(vc_res.loops_proved_fn_ids);
        outcome.report.synthesized_invariants = std::move(vc_res.synthesized_invariants);

        bool vc_saw_cex = false;
        bool vc_saw_unknown = false;
        for (auto& chk : vc_res.proof_checks) {
            if (chk.status == ProofCheckStatus::Counterexample) {
                vc_saw_cex = true;
            } else if (chk.status == ProofCheckStatus::Unknown) {
                vc_saw_unknown = true;
            }
            cert.checks.push_back(std::move(chk));
        }
        for (auto& diag : vc_res.diagnostics) {
            outcome.diagnostics.push_back(std::move(diag));
        }

        if (vc_saw_cex) {
            cert.z3_status = ProofCheckStatus::Counterexample;
        } else if (vc_saw_unknown && cert.z3_status != ProofCheckStatus::Counterexample) {
            cert.z3_status = ProofCheckStatus::Unknown;
        } else if (cert.z3_status == ProofCheckStatus::Skipped && !vc_res.proof_checks.empty()) {
            cert.z3_status = ProofCheckStatus::Proven;
        }
    }

    // Stage 4c: Test-to-Contract Soundness (T |= S) & Path-Completeness Gate
    if (opts.verify_contracts && (!concrete_mod.tests.empty() || opts.require_path_complete_tests)) {
        const auto t0 = std::chrono::steady_clock::now();
        TestAuditResult test_audit = TelosTestEngine::audit_and_measure_coverage(
            concrete_mod, opts.require_path_complete_tests, opts.smt_timeout_ms, imports);
        const uint64_t elapsed = elapsed_ms_since(t0);
        outcome.report.tests_audited = test_audit.tests_audited;
        outcome.report.feasible_paths = test_audit.coverage.total_feasible_paths;
        outcome.report.covered_paths = test_audit.coverage.covered_paths;
        outcome.report.paths_truncated = test_audit.coverage.truncated;

        bool test_saw_cex = false;
        bool test_saw_unknown = false;
        for (auto& diag : test_audit.diagnostics) {
            ProofCheckResult chk;
            chk.name = diag.json_path + ":" + diag.code;
            if (diag.code == "ProofTimeout") {
                chk.status = ProofCheckStatus::Unknown;
                test_saw_unknown = true;
            } else {
                chk.status = ProofCheckStatus::Counterexample;
                test_saw_cex = true;
            }
            chk.elapsed_ms = elapsed;
            chk.detail = diag.message;
            chk.witness_json = diag.witness_json;
            cert.checks.push_back(std::move(chk));
            outcome.diagnostics.push_back(std::move(diag));
        }

        if (!test_saw_cex && !test_saw_unknown) {
            ProofCheckResult chk;
            chk.name = "test_soundness_and_coverage";
            chk.status = ProofCheckStatus::Proven;
            chk.elapsed_ms = elapsed;
            chk.detail = "Audited " + std::to_string(test_audit.tests_audited) +
                         " test(s); path coverage " +
                         std::to_string(test_audit.coverage.covered_paths) + "/" +
                         std::to_string(test_audit.coverage.total_feasible_paths) +
                         (test_audit.coverage.truncated ? " (truncated)" : "");
            cert.checks.push_back(std::move(chk));
        }

        if (test_saw_cex) {
            cert.z3_status = ProofCheckStatus::Counterexample;
        } else if (test_saw_unknown && cert.z3_status != ProofCheckStatus::Counterexample) {
            cert.z3_status = ProofCheckStatus::Unknown;
        } else if (cert.z3_status == ProofCheckStatus::Skipped) {
            cert.z3_status = ProofCheckStatus::Proven;
        }
    }

    // Stage 5: GraphStatsAnalyzer Dead Code Gate
    {
        const insight::GraphStatsAnalyzer stats_analyzer;
        const insight::GraphMetricsReport metrics = stats_analyzer.analyze(lowered.graph);

        std::unordered_map<std::string, size_t> fn_id_to_index;
        fn_id_to_index.reserve(concrete_mod.functions.size());
        for (size_t i = 0; i < concrete_mod.functions.size(); ++i) {
            fn_id_to_index.emplace(concrete_mod.functions[i].id, i);
        }
        std::unordered_set<std::string> test_target_ids;
        for (const auto& t : concrete_mod.tests) {
            test_target_ids.insert(t.target_fn_id);
        }

        for (const auto& unref_node : metrics.unreferenced_symbols) {
            if (unref_node.get_attribute("telos.is_imported") == "true") {
                continue;
            }
            const std::string sym_id = unref_node.get_attribute("telos.symbol_id");
            const auto it = fn_id_to_index.find(sym_id);
            if (it == fn_id_to_index.end()) {
                continue;
            }
            const size_t fn_idx = it->second;
            const auto& fn = concrete_mod.functions[fn_idx];
            const bool is_public_v5 = (concrete_mod.ir_version >= 5 && fn.visibility == Visibility::Public);
            if (!fn.export_c && fn.name != "main" && !is_public_v5 &&
                !test_target_ids.contains(fn.id)) {
                ++outcome.report.unreferenced_internal_symbols;
                outcome.report.dead_symbol_names.push_back(fn.name);
                if (opts.strict_dead_code) {
                    outcome.diagnostics.push_back(make_diag(
                        SynthStage::Validate,
                        ErrorCode::DomainValidationFailed,
                        "DeadCode",
                        "$.functions[" + std::to_string(fn_idx) + "]",
                        "Internal function '" + fn.name + "' (id '" + fn.id + "') is unreferenced",
                        "called by another function or marked export_c = true",
                        fn.id));
                }
            }
        }
    }

    // Final Pre-Commit Verification Barrier
    if (!outcome.diagnostics.empty()) {
        outcome.ok = false;
        outcome.verified = std::nullopt;
        return outcome;
    }

    cert.validated = true;
    cert.dry_run_passed = true;
    cert.dry_run_count = 0;

    outcome.ok = true;
    outcome.verified.emplace(VerifiedTelosModule(
        concrete_mod,
        std::move(lowered.graph),
        std::move(lowered.node_id_to_json_path),
        std::move(lowered.symbol_id_to_node_id),
        outcome.report,
        std::move(cert)));
    return outcome;
}

WorkspaceVerifyOutcome TelosVerifier::verify_workspace(const std::vector<TelosModule>& modules,
                                                       TelosVerifyOptions opts,
                                                       IVcProofCache* proof_cache) {
    WorkspaceVerifyOutcome outcome;

    // 1. Topological sort (fails closed on CircularModuleImport, DuplicateModuleName, UnknownImportModule)
    const TopoSortResult topo = resolve_topological_order(modules);
    if (!topo.ok) {
        outcome.ok = false;
        outcome.diagnostics = topo.diagnostics;
        return outcome;
    }

    std::vector<TelosModule> ordered_orig_mods;
    ordered_orig_mods.reserve(topo.ordered_indices.size());
    for (size_t idx : topo.ordered_indices) {
        ordered_orig_mods.push_back(modules[idx]);
    }
    outcome.ordered_module_names = topo.ordered_module_names;

    std::unordered_map<std::string, const TelosModule*> orig_ptr_by_name;
    orig_ptr_by_name.reserve(ordered_orig_mods.size());
    for (const auto& m : ordered_orig_mods) {
        orig_ptr_by_name.emplace(m.module_name, &m);
    }

    // 2. Build ImportedSymbolTable & Monomorphize in topological order (deps before dependents)
    std::vector<TelosModule> ordered_mods(ordered_orig_mods.size());
    std::unordered_map<std::string, const TelosModule*> concrete_ptr_by_name;
    concrete_ptr_by_name.reserve(ordered_orig_mods.size());
    std::unordered_map<std::string, ImportedSymbolTable> import_tables;
    import_tables.reserve(ordered_orig_mods.size());
    for (size_t i = 0; i < ordered_orig_mods.size(); ++i) {
        const auto& orig_mod = ordered_orig_mods[i];
        ImportBuildResult imp =
            build_imported_symbol_table(orig_mod, concrete_ptr_by_name, &orig_ptr_by_name);
        if (!imp.ok) {
            prefix_module_diags(orig_mod.module_name, outcome.diagnostics, std::move(imp.diagnostics));
            ordered_mods[i] = orig_mod;
            concrete_ptr_by_name.emplace(orig_mod.module_name, &ordered_mods[i]);
            import_tables.emplace(orig_mod.module_name, std::move(imp.table));
            continue;
        }
        auto [it, _] = import_tables.emplace(orig_mod.module_name, std::move(imp.table));
        const ImportedSymbolTable* imp_ptr = &it->second;

        if (orig_mod.ir_version < 1 || orig_mod.ir_version > kMaxIrVersion) {
            prefix_module_diags(
                orig_mod.module_name,
                outcome.diagnostics,
                {make_diag(
                    SynthStage::Validate,
                    ErrorCode::EnumConstraintViolation,
                    "InvalidIrVersion",
                    "$.ir_version",
                    "Unsupported Telos IR version " + std::to_string(orig_mod.ir_version),
                    "1 | 2 | 3 | 4 | 5 | 6",
                    std::to_string(orig_mod.ir_version))});
            ordered_mods[i] = orig_mod;
            concrete_ptr_by_name.emplace(orig_mod.module_name, &ordered_mods[i]);
            continue;
        }

        MonomorphizeOutcome mono = TelosMonomorphizer::monomorphize(orig_mod, imp_ptr);
        if (!mono.ok) {
            prefix_module_diags(orig_mod.module_name, outcome.diagnostics, std::move(mono.diagnostics));
            ordered_mods[i] = orig_mod;
        } else {
            ordered_mods[i] = std::move(mono.module);
        }
        concrete_ptr_by_name.emplace(orig_mod.module_name, &ordered_mods[i]);
    }
    if (!outcome.diagnostics.empty()) {
        outcome.ok = false;
        return outcome;
    }

    // 3. Per-module Static TypeCheck + BorrowCheck (with cross-module ImportedSymbolTable)
    for (const auto& mod : ordered_mods) {
        const ImportedSymbolTable* imp_ptr = &import_tables.at(mod.module_name);
        TypeCheckResult tc = TelosTypeChecker{}.check(mod, imp_ptr);
        if (!tc.ok) {
            prefix_module_diags(mod.module_name, outcome.diagnostics, std::move(tc.diagnostics));
            continue;
        }
        BorrowCheckResult bc = TelosBorrowChecker{}.check(mod, imp_ptr);
        if (!bc.ok) {
            prefix_module_diags(mod.module_name, outcome.diagnostics, std::move(bc.diagnostics));
        }
    }
    if (!outcome.diagnostics.empty()) {
        outcome.ok = false;
        return outcome;
    }

    // Per-module reports & certificates
    std::vector<TelosVerificationReport> per_mod_reports(ordered_mods.size());
    std::vector<VerificationCertificate> per_mod_certs(ordered_mods.size());

    // 4. Stitch whole-workspace InsightGraph (deterministic module-namespaced NodeIds)
    LoweredWorkspaceGraph ws_lowered =
        lower_workspace_to_insight_graph(ordered_mods, import_tables);
    outcome.report.graph_nodes = ws_lowered.graph.node_count();
    outcome.report.graph_edges = ws_lowered.graph.edge_count();

    const insight::InterproceduralCFG icfg(ws_lowered.graph);

    // 5. Stage 3: Whole-workspace IFDS Uninitialized Variable Analysis
    run_ifds_uninit_pass(
        ws_lowered.graph, icfg, ws_lowered.node_id_to_json_path, outcome.report,
        outcome.diagnostics);

    // 6. Stage 3b: Whole-workspace IFDS Taint & IDE Typestate Security Gates
    {
        const insight::TaintAnalysisConfig default_taint = insight::default_taint_config();
        insight::TaintAnalysisConfig taint_cfg{};
        const insight::TypestateConfig default_ts{};
        insight::TypestateConfig ts_cfg{{}, {}, {}};

        for (const auto& mod : ordered_mods) {
            populate_taint_config_for_module(
                mod, nullptr, /*qualify_fn_names=*/true, default_taint, taint_cfg);
            populate_typestate_config_for_module(
                mod, nullptr, /*qualify_fn_names=*/true, default_ts, ts_cfg);
        }

        run_ifds_taint_pass(
            ws_lowered.graph, icfg, ws_lowered.node_id_to_json_path, std::move(taint_cfg), opts,
            outcome.report, outcome.diagnostics);
        run_ide_typestate_pass(
            ws_lowered.graph, icfg, ws_lowered.node_id_to_json_path, std::move(ts_cfg), opts,
            outcome.report, outcome.diagnostics);
    }

    // 7. Stage 3c: Whole-workspace ConcurrencyAnalyzer (cross-module DeadlockCycle, DoubleLock, etc.)
    run_concurrency_pass(
        ws_lowered.graph, icfg, ws_lowered.node_id_to_json_path, opts, outcome.report,
        outcome.diagnostics);
    for (const auto& cm : ordered_mods) {
        run_m9_concurrency_rules_for_module(
            cm, cm.module_name + ":", opts, outcome.report, outcome.diagnostics);
    }

    // 7b. Stage 3d: Milestone B1 Whole-Workspace Deep-Analysis Bundle & Systems-Safety Graph Gates
    GraphGateOutcome ws_gate_outcome = run_workspace_graph_gates(
        ordered_mods,
        import_tables,
        ws_lowered.graph,
        ws_lowered.node_id_to_json_path,
        ws_lowered.fn_entry_nodes,
        ws_lowered.branches,
        make_graph_gate_options(opts));
    outcome.report.graph_nodes = ws_lowered.graph.node_count();
    outcome.report.graph_edges = ws_lowered.graph.edge_count();
    merge_graph_gate_summary(outcome.report, ws_gate_outcome.summary);
    for (auto& gd : ws_gate_outcome.diagnostics) {
        outcome.diagnostics.push_back(std::move(gd));
    }

    // 8. Per-module Modular Z3 Bitvector VC Proof Gate (with optional IVcProofCache & GraphGateVcHints)
    if (opts.verify_contracts) {
        VcProofOptions vc_opts;
        vc_opts.check_overflow = opts.strict_overflow_checks;
        vc_opts.check_all_functions_overflow = opts.verify_all_functions_overflow;
        vc_opts.strict_tautological_ensures = opts.strict_tautological_ensures;
        vc_opts.timeout_ms = opts.smt_timeout_ms;
        vc_opts.auto_synth_invariants = opts.auto_synth_invariants;
        vc_opts.synth_timeout_ms = opts.synth_timeout_ms;

        bool all_mods_overflow_proved = opts.strict_overflow_checks;
        for (size_t i = 0; i < ordered_mods.size(); ++i) {
            const auto& mod = ordered_mods[i];
            const ImportedSymbolTable* imp_ptr = &import_tables.at(mod.module_name);
            size_t mod_hits = 0;
            size_t mod_misses = 0;

            VcProofSummary vc_res = TelosVcProver::verify_module(
                mod, vc_opts, imp_ptr, proof_cache, &mod_hits, &mod_misses,
                &ws_gate_outcome.summary.vc_hints);
            outcome.proof_cache_hits += mod_hits;
            outcome.proof_cache_misses += mod_misses;

            auto& mrep = per_mod_reports[i];
            auto& mcert = per_mod_certs[i];
            mrep.vc_checks_passed = vc_res.checks_passed;
            mrep.vc_checks_failed = vc_res.checks_failed;
            mrep.loops_proved = vc_res.loops_proved;
            mrep.slice_bounds_proved = vc_res.slice_bounds_proved;
            mrep.overflow_proved = vc_res.overflow_proved;
            mrep.overflow_proved_fn_ids = vc_res.overflow_proved_fn_ids;
            mrep.loops_proved_fn_ids = vc_res.loops_proved_fn_ids;
            mrep.synthesized_invariants = vc_res.synthesized_invariants;

            outcome.report.vc_checks_passed += vc_res.checks_passed;
            outcome.report.vc_checks_failed += vc_res.checks_failed;
            outcome.report.loops_proved += vc_res.loops_proved;
            outcome.report.slice_bounds_proved += vc_res.slice_bounds_proved;
            for (const auto& fid : vc_res.overflow_proved_fn_ids) {
                outcome.report.overflow_proved_fn_ids.push_back(mod.module_name + "::" + fid);
            }
            for (const auto& fid : vc_res.loops_proved_fn_ids) {
                outcome.report.loops_proved_fn_ids.push_back(mod.module_name + "::" + fid);
            }
            for (const auto& si : vc_res.synthesized_invariants) {
                SynthesizedLoopInvariants ws_si = si;
                ws_si.function_id = mod.module_name + "::" + si.function_id;
                ws_si.loop_json_path = mod.module_name + ":" + si.loop_json_path;
                outcome.report.synthesized_invariants.push_back(std::move(ws_si));
            }
            if (!vc_res.overflow_proved) {
                all_mods_overflow_proved = false;
            }

            bool vc_saw_cex = false;
            bool vc_saw_unknown = false;
            for (auto& chk : vc_res.proof_checks) {
                if (chk.status == ProofCheckStatus::Counterexample) {
                    vc_saw_cex = true;
                } else if (chk.status == ProofCheckStatus::Unknown) {
                    vc_saw_unknown = true;
                }
                mcert.checks.push_back(std::move(chk));
            }
            prefix_module_diags(mod.module_name, outcome.diagnostics, std::move(vc_res.diagnostics));

            if (vc_saw_cex) {
                mcert.z3_status = ProofCheckStatus::Counterexample;
            } else if (vc_saw_unknown && mcert.z3_status != ProofCheckStatus::Counterexample) {
                mcert.z3_status = ProofCheckStatus::Unknown;
            } else if (mcert.z3_status == ProofCheckStatus::Skipped && !mcert.checks.empty()) {
                mcert.z3_status = ProofCheckStatus::Proven;
            }
        }
        outcome.report.overflow_proved =
            opts.strict_overflow_checks && outcome.report.vc_checks_failed == 0 &&
            all_mods_overflow_proved;
    }

    // 9. Stage 4: Per-Module Z3 SMT Branch Feasibility Gate (over stitched workspace graph + LCP pruning)
    {
        std::unordered_map<std::string, size_t> mod_idx_by_name;
        mod_idx_by_name.reserve(ordered_mods.size());
        for (size_t i = 0; i < ordered_mods.size(); ++i) {
            mod_idx_by_name.emplace(ordered_mods[i].module_name, i);
        }

        std::vector<std::vector<BranchRecord>> branches_by_mod(ordered_mods.size());
        for (const auto& wb : ws_lowered.branches) {
            if (const auto it = mod_idx_by_name.find(wb.module_name);
                it != mod_idx_by_name.end()) {
                branches_by_mod[it->second].push_back(wb.branch);
            }
        }

        for (size_t i = 0; i < ordered_mods.size(); ++i) {
            run_smt_branch_pass(
                ws_lowered.graph, icfg, branches_by_mod[i], opts, per_mod_reports[i],
                per_mod_certs[i], outcome.diagnostics,
                &ws_gate_outcome.summary.lcp_node_constants);
            outcome.report.dead_branches += per_mod_reports[i].dead_branches;
            outcome.report.lcp_branches_pruned += per_mod_reports[i].lcp_branches_pruned;
            for (const auto& cb : per_mod_reports[i].checked_branches) {
                outcome.report.checked_branches.push_back(cb);
            }
        }
    }

    // 10. Stage 4c: Test-to-Contract Soundness (T |= S) & Path-Completeness across workspace modules
    for (size_t i = 0; i < ordered_mods.size(); ++i) {
        const auto& mod = ordered_mods[i];
        if (opts.verify_contracts && (!mod.tests.empty() || opts.require_path_complete_tests)) {
            const ImportedSymbolTable* imp_ptr = &import_tables.at(mod.module_name);
            const auto t0 = std::chrono::steady_clock::now();
            TestAuditResult test_audit = TelosTestEngine::audit_and_measure_coverage(
                mod, opts.require_path_complete_tests, opts.smt_timeout_ms, imp_ptr);
            const uint64_t elapsed = elapsed_ms_since(t0);

            auto& mrep = per_mod_reports[i];
            auto& mcert = per_mod_certs[i];
            mrep.tests_audited = test_audit.tests_audited;
            mrep.feasible_paths = test_audit.coverage.total_feasible_paths;
            mrep.covered_paths = test_audit.coverage.covered_paths;
            mrep.paths_truncated = test_audit.coverage.truncated;

            outcome.report.tests_audited += test_audit.tests_audited;
            outcome.report.feasible_paths += test_audit.coverage.total_feasible_paths;
            outcome.report.covered_paths += test_audit.coverage.covered_paths;
            outcome.report.paths_truncated =
                outcome.report.paths_truncated || test_audit.coverage.truncated;

            bool test_saw_cex = false;
            bool test_saw_unknown = false;
            for (auto& diag : test_audit.diagnostics) {
                ProofCheckResult chk;
                chk.name = diag.json_path + ":" + diag.code;
                if (diag.code == "ProofTimeout") {
                    chk.status = ProofCheckStatus::Unknown;
                    test_saw_unknown = true;
                } else {
                    chk.status = ProofCheckStatus::Counterexample;
                    test_saw_cex = true;
                }
                chk.elapsed_ms = elapsed;
                chk.detail = diag.message;
                chk.witness_json = diag.witness_json;
                mcert.checks.push_back(std::move(chk));
            }
            prefix_module_diags(
                mod.module_name, outcome.diagnostics, std::move(test_audit.diagnostics));

            if (!test_saw_cex && !test_saw_unknown) {
                ProofCheckResult chk;
                chk.name = "test_soundness_and_coverage";
                chk.status = ProofCheckStatus::Proven;
                chk.elapsed_ms = elapsed;
                chk.detail = "Audited " + std::to_string(test_audit.tests_audited) +
                             " test(s); path coverage " +
                             std::to_string(test_audit.coverage.covered_paths) + "/" +
                             std::to_string(test_audit.coverage.total_feasible_paths) +
                             (test_audit.coverage.truncated ? " (truncated)" : "");
                mcert.checks.push_back(std::move(chk));
            }

            if (test_saw_cex) {
                merge_z3_status(mcert.z3_status, ProofCheckStatus::Counterexample);
            } else if (test_saw_unknown) {
                merge_z3_status(mcert.z3_status, ProofCheckStatus::Unknown);
            } else {
                merge_z3_status(mcert.z3_status, ProofCheckStatus::Proven);
            }
        }
    }

    // 11. Stage 5: Whole-workspace GraphStatsAnalyzer Dead Code Gate
    {
        const insight::GraphStatsAnalyzer stats_analyzer;
        const insight::GraphMetricsReport metrics = stats_analyzer.analyze(ws_lowered.graph);

        std::unordered_map<std::string, std::pair<size_t, size_t>> fn_lookup;
        for (size_t mi = 0; mi < ordered_mods.size(); ++mi) {
            const auto& mod = ordered_mods[mi];
            for (size_t fi = 0; fi < mod.functions.size(); ++fi) {
                fn_lookup.emplace(mod.module_name + "::" + mod.functions[fi].id, std::pair{mi, fi});
            }
        }

        // Seed all TestDecl targets across every module (both local and imported qualified targets)
        std::unordered_set<std::string> seeded_test_targets;
        for (const auto& mod : ordered_mods) {
            const auto& imp_tbl = import_tables.at(mod.module_name);
            for (const auto& t : mod.tests) {
                if (const auto q = split_qualified_name(t.target_fn_id); q.has_value()) {
                    if (const auto* view = imp_tbl.find_module_by_alias(q->alias);
                        view != nullptr) {
                        if (const auto* ifn = view->find_func(q->local); ifn != nullptr) {
                            seeded_test_targets.insert(view->module_name + "::" + ifn->id);
                        }
                    }
                } else {
                    seeded_test_targets.insert(mod.module_name + "::" + t.target_fn_id);
                }
            }
        }

        for (const auto& unref_node : metrics.unreferenced_symbols) {
            const auto info_it = ws_lowered.node_id_to_symbol_info.find(unref_node.id);
            if (info_it == ws_lowered.node_id_to_symbol_info.end() ||
                info_it->second.kind != "fn") {
                continue;
            }
            const std::string qual_id = info_it->second.module_name + "::" + info_it->second.symbol_id;
            const auto fit = fn_lookup.find(qual_id);
            if (fit == fn_lookup.end()) {
                continue;
            }
            const auto [mi, fi] = fit->second;
            const auto& mod = ordered_mods[mi];
            const auto& fn = mod.functions[fi];

            const bool is_live_root =
                fn.export_c ||
                fn.name == "main" ||
                fn.visibility == Visibility::Public ||
                seeded_test_targets.contains(qual_id);
            if (!is_live_root) {
                ++outcome.report.unreferenced_internal_symbols;
                ++per_mod_reports[mi].unreferenced_internal_symbols;
                outcome.report.dead_symbol_names.push_back(mod.module_name + "::" + fn.name);
                per_mod_reports[mi].dead_symbol_names.push_back(fn.name);
                if (opts.strict_dead_code) {
                    outcome.diagnostics.push_back(make_diag(
                        SynthStage::Validate,
                        ErrorCode::DomainValidationFailed,
                        "DeadCode",
                        mod.module_name + ":$.functions[" + std::to_string(fi) + "]",
                        "Internal function '" + fn.name + "' (id '" + fn.id + "' in module '" +
                            mod.module_name + "') is unreferenced across the workspace",
                        "called by another function, targeted by a test, or marked Public / export_c",
                        qual_id));
                }
            }
        }
    }

    for (size_t i = 0; i < ordered_mods.size(); ++i) {
        outcome.module_reports.emplace(ordered_mods[i].module_name, per_mod_reports[i]);
    }

    // 12. Final Pre-Commit Workspace Verification Barrier
    if (!outcome.diagnostics.empty()) {
        outcome.ok = false;
        outcome.verified = std::nullopt;
        return outcome;
    }

    std::vector<VerifiedTelosModule> verified_mods;
    verified_mods.reserve(ordered_mods.size());
    for (size_t i = 0; i < ordered_mods.size(); ++i) {
        const auto& mod = ordered_mods[i];
        const ImportedSymbolTable* imp_ptr = &import_tables.at(mod.module_name);
        LoweredGraph mod_graph =
            lower_to_insight_graph(mod, static_cast<uint32_t>(i + 1), imp_ptr);
        auto& mrep = per_mod_reports[i];
        mrep.graph_nodes = mod_graph.graph.node_count();
        mrep.graph_edges = mod_graph.graph.edge_count();
        outcome.module_reports[mod.module_name] = mrep;

        auto& mcert = per_mod_certs[i];
        mcert.validated = true;
        mcert.dry_run_passed = true;
        mcert.dry_run_count = 0;

        verified_mods.push_back(VerifiedTelosModule(
            mod,
            std::move(mod_graph.graph),
            std::move(mod_graph.node_id_to_json_path),
            std::move(mod_graph.symbol_id_to_node_id),
            mrep,
            std::move(mcert)));
    }

    outcome.ok = true;
    outcome.verified.emplace(VerifiedWorkspace(
        std::move(verified_mods),
        std::move(import_tables),
        std::move(ws_lowered.graph),
        std::move(ws_lowered.node_id_to_json_path),
        std::move(ws_lowered.node_id_to_symbol_info),
        std::move(ws_lowered.symbol_id_to_node_id),
        outcome.report,
        outcome.proof_cache_hits,
        outcome.proof_cache_misses));
    return outcome;
}

PatchOutcome TelosVerifier::apply_and_verify_patch(const TelosModule& base,
                                                   const TelosPatch& patch,
                                                   TelosVerifyOptions opts) {
    PatchOutcome out;
    TelosModule staged = base;

    // 0a. Validate and apply remove_struct_names
    {
        std::unordered_set<std::string> seen;
        for (size_t i = 0; i < patch.remove_struct_names.size(); ++i) {
            const std::string& name = patch.remove_struct_names[i];
            const std::string path = "$.remove_struct_names[" + std::to_string(i) + "]";
            if (name.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::MissingRequiredAttr, "EmptyTypeName", path,
                    "remove_struct_names entry must not be empty", "non-empty struct name", ""));
                continue;
            }
            if (!seen.insert(name).second) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::DuplicateDefinition, "DuplicateRemoveStruct", path,
                    "Duplicate struct name '" + name + "' in remove_struct_names",
                    "unique struct name", name));
                continue;
            }
            auto it = std::find_if(staged.structs.begin(), staged.structs.end(),
                                   [&](const StructDecl& s) { return s.name == name; });
            if (it != staged.structs.end()) {
                staged.structs.erase(it);
            } else {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::DomainValidationFailed, "UnknownStructName", path,
                    "Cannot remove unknown struct '" + name + "'", "existing struct name", name));
            }
        }
    }

    // 0b. Validate and apply remove_enum_names
    {
        std::unordered_set<std::string> seen;
        for (size_t i = 0; i < patch.remove_enum_names.size(); ++i) {
            const std::string& name = patch.remove_enum_names[i];
            const std::string path = "$.remove_enum_names[" + std::to_string(i) + "]";
            if (name.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::MissingRequiredAttr, "EmptyTypeName", path,
                    "remove_enum_names entry must not be empty", "non-empty enum name", ""));
                continue;
            }
            if (!seen.insert(name).second) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::DuplicateDefinition, "DuplicateRemoveEnum", path,
                    "Duplicate enum name '" + name + "' in remove_enum_names",
                    "unique enum name", name));
                continue;
            }
            auto it = std::find_if(staged.enums.begin(), staged.enums.end(),
                                   [&](const EnumDecl& e) { return e.name == name; });
            if (it != staged.enums.end()) {
                staged.enums.erase(it);
            } else {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::DomainValidationFailed, "UnknownEnumName", path,
                    "Cannot remove unknown enum '" + name + "'", "existing enum name", name));
            }
        }
    }

    // 0c. Validate and apply upsert_structs
    {
        std::unordered_set<std::string> seen;
        for (size_t i = 0; i < patch.upsert_structs.size(); ++i) {
            const auto& s = patch.upsert_structs[i];
            const std::string path = "$.upsert_structs[" + std::to_string(i) + "]";
            if (s.name.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::MissingRequiredAttr, "EmptyTypeName",
                    path + ".name", "Upserted struct name must not be empty", "non-empty struct name", ""));
                continue;
            }
            if (!seen.insert(s.name).second) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::DuplicateDefinition, "DuplicateUpsertStruct",
                    path + ".name", "Duplicate struct name '" + s.name + "' in upsert_structs",
                    "unique struct name", s.name));
                continue;
            }
            const bool collides_with_enum = std::any_of(
                staged.enums.begin(), staged.enums.end(),
                [&](const EnumDecl& e) { return e.name == s.name; });
            if (collides_with_enum) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::DuplicateDefinition, "TypeKindConflict",
                    path + ".name", "Struct upsert '" + s.name + "' collides with an existing enum",
                    "distinct type name", s.name));
                continue;
            }
            auto it = std::find_if(staged.structs.begin(), staged.structs.end(),
                                   [&](const StructDecl& existing) { return existing.name == s.name; });
            if (it != staged.structs.end()) {
                *it = s;
            } else {
                staged.structs.push_back(s);
            }
        }
    }

    // 0d. Validate and apply upsert_enums
    {
        std::unordered_set<std::string> seen;
        for (size_t i = 0; i < patch.upsert_enums.size(); ++i) {
            const auto& e = patch.upsert_enums[i];
            const std::string path = "$.upsert_enums[" + std::to_string(i) + "]";
            if (e.name.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::MissingRequiredAttr, "EmptyTypeName",
                    path + ".name", "Upserted enum name must not be empty", "non-empty enum name", ""));
                continue;
            }
            if (!seen.insert(e.name).second) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::DuplicateDefinition, "DuplicateUpsertEnum",
                    path + ".name", "Duplicate enum name '" + e.name + "' in upsert_enums",
                    "unique enum name", e.name));
                continue;
            }
            const bool collides_with_struct = std::any_of(
                staged.structs.begin(), staged.structs.end(),
                [&](const StructDecl& s) { return s.name == e.name; });
            if (collides_with_struct) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::DuplicateDefinition, "TypeKindConflict",
                    path + ".name", "Enum upsert '" + e.name + "' collides with an existing struct",
                    "distinct type name", e.name));
                continue;
            }
            auto it = std::find_if(staged.enums.begin(), staged.enums.end(),
                                   [&](const EnumDecl& existing) { return existing.name == e.name; });
            if (it != staged.enums.end()) {
                *it = e;
            } else {
                staged.enums.push_back(e);
            }
        }
    }

    // 0e. Validate and apply remove_global_ids
    {
        std::unordered_set<std::string> seen_global_removals;
        for (size_t i = 0; i < patch.remove_global_ids.size(); ++i) {
            const std::string& id = patch.remove_global_ids[i];
            const std::string path = "$.remove_global_ids[" + std::to_string(i) + "]";
            if (id.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::MissingRequiredAttr, "EmptyGlobalId",
                    path, "remove_global_ids entry must not be empty", "non-empty global id", ""));
                continue;
            }
            if (!seen_global_removals.insert(id).second) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::DuplicateDefinition, "DuplicateRemoveGlobal",
                    path, "Duplicate global id '" + id + "' in remove_global_ids",
                    "unique global id", id));
                continue;
            }
            auto it = std::find_if(staged.globals.begin(), staged.globals.end(),
                                   [&](const GlobalDecl& g) { return g.id == id; });
            if (it != staged.globals.end()) {
                staged.globals.erase(it);
                out.blast_radius.removed_symbols.push_back(id);
            } else {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::DomainValidationFailed, "UnknownGlobalId",
                    path, "Cannot remove unknown global id '" + id + "'",
                    "existing global id", id));
            }
        }
    }

    // 1. Validate and apply remove_symbol_ids (before upserts so cross-kind replace is clean)
    {
        std::unordered_set<std::string> seen_removals;
        for (size_t i = 0; i < patch.remove_symbol_ids.size(); ++i) {
            const std::string& id = patch.remove_symbol_ids[i];
            const std::string path = "$.remove_symbol_ids[" + std::to_string(i) + "]";
            if (id.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::MissingRequiredAttr,
                    "EmptySymbolId",
                    path,
                    "remove_symbol_ids entry must not be empty",
                    "non-empty symbol id",
                    ""));
                continue;
            }
            if (!seen_removals.insert(id).second) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DuplicateDefinition,
                    "DuplicateRemoveSymbol",
                    path,
                    "Duplicate symbol id '" + id + "' in remove_symbol_ids",
                    "unique symbol id",
                    id));
                continue;
            }

            bool removed = false;
            auto ext_it = std::find_if(staged.externs.begin(), staged.externs.end(),
                                       [&](const ExternFuncDecl& e) { return e.id == id; });
            if (ext_it != staged.externs.end()) {
                staged.externs.erase(ext_it);
                removed = true;
            }
            auto fn_it = std::find_if(staged.functions.begin(), staged.functions.end(),
                                      [&](const FuncDecl& f) { return f.id == id; });
            if (fn_it != staged.functions.end()) {
                staged.functions.erase(fn_it);
                removed = true;
            }
            if (!removed) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DomainValidationFailed,
                    "UnknownSymbolId",
                    path,
                    "Cannot remove unknown symbol id '" + id + "'",
                    "existing symbol id",
                    id));
            } else {
                out.blast_radius.removed_symbols.push_back(id);
            }
        }
    }

    // 1b. Validate and apply upsert_globals
    {
        std::unordered_set<std::string> seen_global_upserts;
        for (size_t i = 0; i < patch.upsert_globals.size(); ++i) {
            const auto& g = patch.upsert_globals[i];
            const std::string path = "$.upsert_globals[" + std::to_string(i) + "]";
            if (g.id.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::MissingRequiredAttr, "EmptyGlobalId",
                    path + ".id", "Upserted global id must not be empty", "non-empty global id", ""));
                continue;
            }
            if (!seen_global_upserts.insert(g.id).second) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate, ErrorCode::DuplicateDefinition, "DuplicateUpsertGlobal",
                    path + ".id", "Duplicate global id '" + g.id + "' in upsert_globals",
                    "unique global id", g.id));
                continue;
            }
            const bool collides_with_ext = std::any_of(
                staged.externs.begin(), staged.externs.end(),
                [&](const ExternFuncDecl& e) { return e.id == g.id; });
            const bool collides_with_fn = std::any_of(
                staged.functions.begin(), staged.functions.end(),
                [&](const FuncDecl& f) { return f.id == g.id; });
            if (collides_with_ext || collides_with_fn) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DuplicateDefinition,
                    "SymbolKindConflict",
                    path + ".id",
                    "Global upsert id '" + g.id + "' collides with an existing " +
                        std::string(collides_with_ext ? "extern" : "function") + " symbol",
                    "distinct symbol id",
                    g.id));
                continue;
            }
            auto it = std::find_if(staged.globals.begin(), staged.globals.end(),
                                   [&](const GlobalDecl& existing) { return existing.id == g.id; });
            if (it != staged.globals.end()) {
                *it = g;
                out.blast_radius.modified_symbols.push_back(g.id);
            } else {
                staged.globals.push_back(g);
                out.blast_radius.added_symbols.push_back(g.id);
            }
        }
    }

    // 2. Validate and apply upsert_externs
    {
        std::unordered_set<std::string> seen_extern_upserts;
        for (size_t i = 0; i < patch.upsert_externs.size(); ++i) {
            const auto& ext = patch.upsert_externs[i];
            const std::string path = "$.upsert_externs[" + std::to_string(i) + "]";
            if (ext.id.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::MissingRequiredAttr,
                    "EmptySymbolId",
                    path + ".id",
                    "Upserted extern id must not be empty",
                    "non-empty symbol id",
                    ""));
                continue;
            }
            if (!seen_extern_upserts.insert(ext.id).second) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DuplicateDefinition,
                    "DuplicateUpsertSymbol",
                    path + ".id",
                    "Duplicate extern id '" + ext.id + "' in upsert_externs",
                    "unique symbol id",
                    ext.id));
                continue;
            }
            const bool collides_with_fn = std::any_of(
                staged.functions.begin(), staged.functions.end(),
                [&](const FuncDecl& f) { return f.id == ext.id; });
            const bool collides_with_global = std::any_of(
                staged.globals.begin(), staged.globals.end(),
                [&](const GlobalDecl& g) { return g.id == ext.id; });
            if (collides_with_fn || collides_with_global) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DuplicateDefinition,
                    "SymbolKindConflict",
                    path + ".id",
                    "Extern upsert id '" + ext.id + "' collides with an existing " +
                        std::string(collides_with_fn ? "function" : "global") + " symbol",
                    "distinct symbol id",
                    ext.id));
                continue;
            }

            auto it = std::find_if(staged.externs.begin(), staged.externs.end(),
                                   [&](const ExternFuncDecl& e) { return e.id == ext.id; });
            if (it != staged.externs.end()) {
                *it = ext;
                out.blast_radius.modified_symbols.push_back(ext.id);
            } else {
                staged.externs.push_back(ext);
                out.blast_radius.added_symbols.push_back(ext.id);
            }
        }
    }

    // 3. Validate and apply upsert_functions
    {
        std::unordered_set<std::string> seen_fn_upserts;
        for (size_t i = 0; i < patch.upsert_functions.size(); ++i) {
            const auto& fn = patch.upsert_functions[i];
            const std::string path = "$.upsert_functions[" + std::to_string(i) + "]";
            if (fn.id.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::MissingRequiredAttr,
                    "EmptySymbolId",
                    path + ".id",
                    "Upserted function id must not be empty",
                    "non-empty symbol id",
                    ""));
                continue;
            }
            if (!seen_fn_upserts.insert(fn.id).second) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DuplicateDefinition,
                    "DuplicateUpsertSymbol",
                    path + ".id",
                    "Duplicate function id '" + fn.id + "' in upsert_functions",
                    "unique symbol id",
                    fn.id));
                continue;
            }
            const bool collides_with_ext = std::any_of(
                staged.externs.begin(), staged.externs.end(),
                [&](const ExternFuncDecl& e) { return e.id == fn.id; });
            const bool collides_with_global = std::any_of(
                staged.globals.begin(), staged.globals.end(),
                [&](const GlobalDecl& g) { return g.id == fn.id; });
            if (collides_with_ext || collides_with_global) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DuplicateDefinition,
                    "SymbolKindConflict",
                    path + ".id",
                    "Function upsert id '" + fn.id + "' collides with an existing " +
                        std::string(collides_with_ext ? "extern" : "global") + " symbol",
                    "distinct symbol id",
                    fn.id));
                continue;
            }

            auto it = std::find_if(staged.functions.begin(), staged.functions.end(),
                                   [&](const FuncDecl& f) { return f.id == fn.id; });
            if (it != staged.functions.end()) {
                *it = fn;
                out.blast_radius.modified_symbols.push_back(fn.id);
            } else {
                staged.functions.push_back(fn);
                out.blast_radius.added_symbols.push_back(fn.id);
            }
        }
    }

    // 4. Validate and apply O(1) rename_symbols (Call::callee_id stays untouched!)
    {
        std::unordered_set<std::string> seen_renames;
        for (size_t i = 0; i < patch.rename_symbols.size(); ++i) {
            const auto& r = patch.rename_symbols[i];
            const std::string path = "$.rename_symbols[" + std::to_string(i) + "]";
            if (r.id.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::MissingRequiredAttr,
                    "EmptySymbolId",
                    path + ".id",
                    "rename_symbols entry id must not be empty",
                    "non-empty symbol id",
                    ""));
                continue;
            }
            if (r.new_name.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::MissingRequiredAttr,
                    "EmptySymbolName",
                    path + ".new_name",
                    "rename_symbols new_name must not be empty",
                    "non-empty identifier",
                    ""));
                continue;
            }
            if (!seen_renames.insert(r.id).second) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DuplicateDefinition,
                    "DuplicateRename",
                    path + ".id",
                    "Duplicate rename entry for symbol id '" + r.id + "'",
                    "unique symbol id",
                    r.id));
                continue;
            }

            bool found = false;
            for (auto& fn : staged.functions) {
                if (fn.id == r.id) {
                    fn.name = r.new_name;
                    found = true;
                    break;
                }
            }
            if (!found) {
                for (auto& ext : staged.externs) {
                    if (ext.id == r.id) {
                        ext.c_name = r.new_name;
                        found = true;
                        break;
                    }
                }
            }

            if (!found) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DomainValidationFailed,
                    "UnknownSymbolId",
                    path + ".id",
                    "Cannot rename unknown symbol id '" + r.id + "'",
                    "existing symbol id",
                    r.id));
            } else {
                out.blast_radius.renamed_symbols.push_back(r.id);
            }
        }
    }

    // 4b. Validate and apply remove_test_ids
    {
        std::unordered_set<std::string> seen_test_removals;
        for (size_t i = 0; i < patch.remove_test_ids.size(); ++i) {
            const std::string& id = patch.remove_test_ids[i];
            const std::string path = "$.remove_test_ids[" + std::to_string(i) + "]";
            if (id.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::MissingRequiredAttr,
                    "EmptyTestId",
                    path,
                    "remove_test_ids entry must not be empty",
                    "non-empty test id",
                    ""));
                continue;
            }
            if (!seen_test_removals.insert(id).second) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DuplicateDefinition,
                    "DuplicateRemoveTest",
                    path,
                    "Duplicate test id '" + id + "' in remove_test_ids",
                    "unique test id",
                    id));
                continue;
            }
            auto it = std::find_if(staged.tests.begin(), staged.tests.end(),
                                   [&](const TestDecl& t) { return t.id == id; });
            if (it != staged.tests.end()) {
                staged.tests.erase(it);
            } else {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DomainValidationFailed,
                    "UnknownTestId",
                    path,
                    "Cannot remove unknown test id '" + id + "'",
                    "existing test id",
                    id));
            }
        }
    }

    // 4c. Validate and apply upsert_tests
    {
        std::unordered_set<std::string> seen_test_upserts;
        for (size_t i = 0; i < patch.upsert_tests.size(); ++i) {
            const auto& t = patch.upsert_tests[i];
            const std::string path = "$.upsert_tests[" + std::to_string(i) + "]";
            if (t.id.empty()) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::MissingRequiredAttr,
                    "EmptyTestId",
                    path + ".id",
                    "Upserted test id must not be empty",
                    "non-empty test id",
                    ""));
                continue;
            }
            if (!seen_test_upserts.insert(t.id).second) {
                out.diagnostics.push_back(make_diag(
                    SynthStage::Validate,
                    ErrorCode::DuplicateDefinition,
                    "DuplicateUpsertTest",
                    path + ".id",
                    "Duplicate test id '" + t.id + "' in upsert_tests",
                    "unique test id",
                    t.id));
                continue;
            }
            auto it = std::find_if(staged.tests.begin(), staged.tests.end(),
                                   [&](const TestDecl& existing) { return existing.id == t.id; });
            if (it != staged.tests.end()) {
                *it = t;
            } else {
                staged.tests.push_back(t);
            }
        }
    }

    if (!out.diagnostics.empty()) {
        out.ok = false;
        out.verified = std::nullopt;
        return out;
    }

    // 5. Run full TelosVerifier barrier on staged module
    TelosVerifyOutcome verify_res = TelosVerifier::verify(staged, opts);

    // 6. Compute SDGSlicer blast radius across removed (on base) and added/modified/renamed (on staged)
    std::unordered_set<std::string> affected_ids;

    if (!out.blast_radius.removed_symbols.empty()) {
        const LoweredGraph base_lowered = lower_to_insight_graph(base);
        compute_slice_impact(
            base_lowered.graph,
            base_lowered.symbol_id_to_node_id,
            out.blast_radius.removed_symbols,
            out.blast_radius.forward_slice_nodes,
            out.blast_radius.backward_slice_nodes,
            affected_ids);
    }

    std::vector<std::string> staged_seeds;
    staged_seeds.reserve(out.blast_radius.added_symbols.size() +
                         out.blast_radius.modified_symbols.size() +
                         out.blast_radius.renamed_symbols.size());
    staged_seeds.insert(staged_seeds.end(),
                        out.blast_radius.added_symbols.begin(),
                        out.blast_radius.added_symbols.end());
    staged_seeds.insert(staged_seeds.end(),
                        out.blast_radius.modified_symbols.begin(),
                        out.blast_radius.modified_symbols.end());
    staged_seeds.insert(staged_seeds.end(),
                        out.blast_radius.renamed_symbols.begin(),
                        out.blast_radius.renamed_symbols.end());

    if (!staged_seeds.empty()) {
        if (verify_res.verified.has_value()) {
            compute_slice_impact(
                verify_res.verified->graph(),
                verify_res.verified->symbol_id_to_node_id(),
                staged_seeds,
                out.blast_radius.forward_slice_nodes,
                out.blast_radius.backward_slice_nodes,
                affected_ids);
        } else {
            const LoweredGraph staged_lowered = lower_to_insight_graph(staged);
            compute_slice_impact(
                staged_lowered.graph,
                staged_lowered.symbol_id_to_node_id,
                staged_seeds,
                out.blast_radius.forward_slice_nodes,
                out.blast_radius.backward_slice_nodes,
                affected_ids);
        }
    }

    out.blast_radius.affected_symbol_ids.assign(affected_ids.begin(), affected_ids.end());
    std::sort(out.blast_radius.affected_symbol_ids.begin(),
              out.blast_radius.affected_symbol_ids.end());

    out.ok = verify_res.ok;
    out.verified = std::move(verify_res.verified);
    out.diagnostics = std::move(verify_res.diagnostics);
    return out;
}

}  // namespace telos
