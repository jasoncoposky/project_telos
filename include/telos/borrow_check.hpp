#pragma once

#include "telos/ir.hpp"
#include "telos/module_index.hpp"

#include "dendron/synth.hpp"

#include <vector>

namespace telos {

struct BorrowCheckResult {
    bool ok = false;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

[[nodiscard]] bool is_copy_type(const TelosType& t,
                                const TelosModule& mod,
                                const ImportedSymbolTable* imports = nullptr);

[[nodiscard]] bool is_linear_type(const TelosType& t,
                                  const TelosModule& mod,
                                  const ImportedSymbolTable* imports = nullptr);

class TelosBorrowChecker {
public:
    [[nodiscard]] BorrowCheckResult check(const TelosModule& mod,
                                          const ImportedSymbolTable* imports = nullptr) const;
};

}  // namespace telos
