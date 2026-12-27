#pragma once

#include "telos/ir.hpp"
#include "telos/module_index.hpp"
#include "telos/vc_prover.hpp"

#include <z3++.h>

#include <optional>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

namespace telos {

struct LoopSynthContext {
    const FuncDecl* fn = nullptr;
    const Stmt::While* loop = nullptr;
    std::string loop_json_path;
    // In-scope variables at loop entry mapped to their TelosType.
    std::unordered_map<std::string, TelosType> var_types;
    // Outer variables modified inside the loop (auto-computed if empty).
    std::set<std::string> modified_vars;
    // Outer variables whose slice/vec/buf length may change inside the loop.
    std::set<std::string> length_may_change;
    // Ordered pre-loop statements leading up to this while loop.
    std::vector<Stmt> pre_stmts;
    // Additional pre-loop boolean facts (e.g. enclosing branch guards, extra preconditions).
    std::vector<Expr> pre_facts;
    // Ordered post-loop statements immediately following this while loop (for ensures goal).
    std::vector<Stmt> post_stmts;
    // Optional enclosing module and imported symbol table.
    const TelosModule* mod = nullptr;
    const ImportedSymbolTable* imports = nullptr;
    // Per-synthesis timeout in milliseconds (0 disables timeout).
    unsigned synth_timeout_ms = 2000;
};

struct LoopSynthResult {
    bool ok = false;
    std::string engine;  // "houdini" | "spacer" | "hybrid" | ""
    std::vector<Expr> synthesized_invariants;
    std::string diagnostic;
};

// Hybrid Houdini + Z3 Spacer CHC automatic loop-invariant synthesizer.
// Pure zero-LLVM verification component; all synthesized invariants are intended to be
// re-verified fail-closed by TelosVcProver's exact bitvector verifier.
class InvariantSynthesizer {
public:
    // Tier 1: Fast Houdini Template Mining + Z3 fixed-point inductive pruning.
    [[nodiscard]] static LoopSynthResult synthesize_houdini(const LoopSynthContext& ctx);

    // Tier 2: Z3 Spacer CHC solver (z3::fixedpoint, engine = spacer) for relational
    // linear integer/boolean loop invariants.
    [[nodiscard]] static LoopSynthResult synthesize_spacer(const LoopSynthContext& ctx);

    // Translates a Z3 LIA/Boolean expression back into canonical Telos IR Expr
    // (and, or, not, <=, <, >=, >, =, !=, +, -, *, unary -, integer literals, Var,
    // plus synthetic slice/vec/buf length symbols).
    [[nodiscard]] static std::optional<Expr> z3_expr_to_telos_expr(
        const z3::expr& e,
        const std::unordered_map<std::string, TelosType>& var_types);

    // Pure AST rewriter that splices synthesized invariants into matching Stmt::While
    // nodes by loop_json_path (avoiding duplicates and preserving all existing user invariants).
    [[nodiscard]] static TelosModule apply_synthesized_invariants(
        const TelosModule& mod,
        const std::vector<SynthesizedLoopInvariants>& synth);
};

}  // namespace telos
