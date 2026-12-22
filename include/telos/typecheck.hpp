#pragma once

#include "telos/ir.hpp"
#include "telos/module_index.hpp"

#include "dendron/synth.hpp"

#include <vector>

namespace telos {

struct TypeCheckResult {
    bool ok = false;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

class TelosTypeChecker {
public:
    [[nodiscard]] TypeCheckResult check(const TelosModule& mod,
                                        const ImportedSymbolTable* imports = nullptr) const;
};

}  // namespace telos
