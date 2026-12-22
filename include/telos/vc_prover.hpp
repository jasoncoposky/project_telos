#pragma once

#include "telos/ir.hpp"

#include "dendron/synth.hpp"

#include <cstddef>
#include <string>
#include <vector>

namespace telos {

struct VcProofOptions {
    bool check_overflow = true;
    bool check_all_functions_overflow = false;
    bool strict_tautological_ensures = true;
    // Per-check Z3 solver timeout in milliseconds (0 disables the Z3 timeout limit).
    unsigned timeout_ms = 5000;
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
};

// Modular Z3 bitvector Verification Condition (VC) prover.
// Precondition: `mod` must already have passed `TelosTypeChecker`.
class TelosVcProver {
public:
    [[nodiscard]] static VcProofSummary verify_module(
        const TelosModule& mod,
        const VcProofOptions& opts = {});
};

}  // namespace telos
