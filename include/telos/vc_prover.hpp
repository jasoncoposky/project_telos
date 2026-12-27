#pragma once

#include "telos/ir.hpp"
#include "telos/module_index.hpp"

#include "dendron/synth.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace telos {

struct SynthesizedLoopInvariants {
    std::string function_id;
    std::string loop_json_path;
    std::string engine;  // "houdini" | "spacer" | "hybrid"
    std::vector<Expr> invariants;
    std::vector<std::string> invariants_sexpr;
};

struct VcProofOptions {
    bool check_overflow = true;
    bool check_all_functions_overflow = false;
    bool strict_tautological_ensures = true;
    // Per-check Z3 solver timeout in milliseconds (0 disables the Z3 timeout limit).
    unsigned timeout_ms = 5000;
    // Automatic hybrid Houdini + Z3 Spacer CHC loop-invariant synthesis.
    bool auto_synth_invariants = true;
    unsigned synth_timeout_ms = 2000;
};

struct FnProofCacheEntry {
    bool proved = false;
    size_t vc_checks_passed = 0;
    size_t loops_proved = 0;
    size_t slice_bounds_proved = 0;
    bool overflow_proved = false;
    bool loop_proved = false;
};

// Per-function modular Z3 proof cache interface.
// On a cache hit (entry.proved == true), TelosVcProver replays the cached counts and
// overflow/loop flags and emits a single summary ProofCheckResult (`$.functions[i]:CachedProof`)
// rather than reproducing individual per-VC check entries.
class IVcProofCache {
public:
    virtual ~IVcProofCache() = default;
    [[nodiscard]] virtual std::optional<FnProofCacheEntry> lookup(std::string_view key) const = 0;
    virtual void store(std::string_view key, const FnProofCacheEntry& entry) = 0;
};

struct VcProofSummary {
    size_t checks_passed = 0;
    size_t checks_failed = 0;
    size_t functions_proved = 0;
    size_t loops_proved = 0;
    size_t slice_bounds_proved = 0;
    bool overflow_proved = false;
    std::vector<std::string> overflow_proved_fn_ids;
    std::vector<std::string> loops_proved_fn_ids;
    std::vector<dendron::synth::ProofCheckResult> proof_checks;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
    std::vector<SynthesizedLoopInvariants> synthesized_invariants;
};

struct GraphGateVcHints;

// Fail-closed content-addressed SHA-256 proof key for modular per-function Z3 proofs.
[[nodiscard]] std::string compute_fn_proof_key(
    const TelosModule& mod,
    const FuncDecl& fn,
    const VcProofOptions& opts,
    const ImportedSymbolTable* imports = nullptr,
    const GraphGateVcHints* vc_hints = nullptr);

// Modular Z3 bitvector Verification Condition (VC) prover.
// Precondition: `mod` must already have passed `TelosTypeChecker`.
class TelosVcProver {
public:
    [[nodiscard]] static VcProofSummary verify_module(
        const TelosModule& mod,
        const VcProofOptions& opts = {},
        const ImportedSymbolTable* imports = nullptr,
        IVcProofCache* cache = nullptr,
        size_t* cache_hits_out = nullptr,
        size_t* cache_misses_out = nullptr,
        const GraphGateVcHints* vc_hints = nullptr);
};

}  // namespace telos
