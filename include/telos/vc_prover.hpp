#pragma once

#include "telos/ir.hpp"

#include "dendron/synth.hpp"

#include <cstddef>
#include <vector>

namespace telos {

struct VcProofOptions {
    bool check_overflow = true;
    bool check_all_functions_overflow = false;
    bool strict_tautological_ensures = true;
    unsigned timeout_ms = 5000;
};

struct VcProofSummary {
    size_t checks_passed = 0;
    size_t checks_failed = 0;
    size_t functions_proved = 0;
    size_t loops_proved = 0;
    std::vector<dendron::synth::ProofCheckResult> proof_checks;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

class TelosVcProver {
public:
    [[nodiscard]] static VcProofSummary verify_module(
        const TelosModule& mod,
        const VcProofOptions& opts = {});
};

}  // namespace telos
