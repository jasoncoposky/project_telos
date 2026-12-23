#pragma once

#include "telos/ir.hpp"
#include "telos/module_index.hpp"

#include "dendron/synth.hpp"

#include <cstddef>
#include <cstdint>
#include <vector>

namespace telos {

inline constexpr uint32_t kMaxMonomorphDepth = 16;
inline constexpr size_t kMaxMonomorphInstantiations = 256;

struct MonomorphizeOutcome {
    bool ok = false;
    TelosModule module;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

class TelosMonomorphizer {
public:
    [[nodiscard]] static MonomorphizeOutcome monomorphize(
        const TelosModule& mod,
        const ImportedSymbolTable* imports = nullptr);
};

}  // namespace telos
