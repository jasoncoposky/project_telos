#pragma once

#include "telos/ir.hpp"

#include "dendron/synth.hpp"

#include <vector>

namespace telos {

struct BorrowCheckResult {
    bool ok = false;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

[[nodiscard]] bool is_copy_type(const TelosType& t, const TelosModule& mod);

class TelosBorrowChecker {
public:
    [[nodiscard]] BorrowCheckResult check(const TelosModule& mod) const;
};

}  // namespace telos
