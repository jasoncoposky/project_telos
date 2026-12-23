#pragma once

#include "telos/ir.hpp"
#include "telos/module_index.hpp"

#include "dendron/synth.hpp"

#include <cstddef>
#include <cstdint>
#include <string_view>
#include <vector>

namespace telos {

inline constexpr uint32_t kMaxMonomorphDepth = 16;
inline constexpr size_t kMaxMonomorphInstantiations = 256;
// Upper bound on any generated specialization name / cache key (bytes). Exceeding it fails closed
// with MonomorphizationLimitExceeded, bounding memory under nested TypeApp growth.
inline constexpr size_t kMaxMonomorphNameLength = 4096;
// Upper bound on the node count of any type bound to a type parameter during substitution.
inline constexpr size_t kMaxMonomorphTypeNodes = 1024;
// Reserved, unforgeable prefix of every generated specialization (struct name / fn name / fn id
// after "fn:"). Generic-using (ir_version 6) modules may not declare identifiers with this prefix
// (ReservedIdentifier), so a dependency symbol carrying it is always a genuine specialization.
inline constexpr std::string_view kMonomorphReservedPrefix = "__tg";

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
