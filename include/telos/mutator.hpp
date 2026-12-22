#pragma once

#include "telos/ir.hpp"
#include "telos/verifier.hpp"

#include "dendron/synth.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace telos {

inline constexpr size_t kMaxMutantsPerFn = 32;

enum class MutationStatus : uint8_t {
    Equivalent,
    KilledByContract,
    KilledByTest,
    Survived,
};

struct MutationAuditOptions {
    std::string fn_filter;
    size_t max_mutants_per_fn = kMaxMutantsPerFn;
    unsigned smt_timeout_ms = 5000;
    bool fail_on_ambiguity = false;
    bool strict_taint = true;
    bool strict_typestate = true;
    bool strict_concurrency = true;
};

struct ContractWeaknessRecord {
    std::string mutant_id;
    std::string function_id;
    std::string json_path;
    std::string operator_name;
    std::string original_sexpr;
    std::string mutated_sexpr;
    std::string killed_by_test_id;
};

struct SpecAmbiguityRecord {
    std::string mutant_id;
    std::string function_id;
    std::string json_path;
    std::string operator_name;
    std::string original_sexpr;
    std::string mutated_sexpr;
    std::string distinguishing_args_json;
    std::string orig_output;
    std::string mutant_output;
};

struct MutationAuditReport {
    bool ok = true;
    size_t total_mutants = 0;
    size_t equivalent_mutants = 0;
    size_t killed_by_contract = 0;
    size_t killed_by_test = 0;
    size_t survived_ambiguities = 0;
    double mutation_score_pct = 100.0;
    std::vector<ContractWeaknessRecord> contract_weaknesses;
    std::vector<SpecAmbiguityRecord> spec_ambiguities;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

// Internal handoff from telos_verify Stage A to telos_llvm Stage B (keeps telos_verify zero-LLVM!).
struct SurvivingMutantCandidate {
    std::string mutant_id;
    std::string function_id;
    std::string json_path;
    std::string operator_name;
    std::string original_sexpr;
    std::string mutated_sexpr;
    bool has_distinguishing_witness = false;
    std::vector<Expr> distinguishing_args;
    std::string distinguishing_args_json;
    std::optional<VerifiedTelosModule> verified_mutant;
};

struct StaticMutationStageResult {
    MutationAuditReport partial_report;
    std::vector<SurvivingMutantCandidate> contract_survivors;
};

class TelosMutator {
public:
    [[nodiscard]] static StaticMutationStageResult analyze_static(
        const TelosModule& mod,
        const MutationAuditOptions& opts = {});
};

}  // namespace telos
