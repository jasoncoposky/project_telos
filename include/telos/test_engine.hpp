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

inline constexpr size_t kMaxSynthPathsPerFn = 64;

struct FeasiblePathRecord {
    std::string path_id;
    std::string function_id;
    std::vector<Expr> witness_args;
    std::string witness_json;
    std::vector<std::string> covered_by_test_ids;
};

struct PathCoverageReport {
    size_t total_feasible_paths = 0;
    size_t covered_paths = 0;
    double coverage_pct = 100.0;
    bool truncated = false;
    std::vector<FeasiblePathRecord> paths;
    std::vector<FeasiblePathRecord> uncovered_paths;
};

struct TestAuditResult {
    size_t tests_audited = 0;
    PathCoverageReport coverage;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

struct CandidateTestInput {
    std::string suggested_id;
    std::string target_fn_id;
    std::string path_id;
    std::vector<Expr> args;
};

class TelosTestEngine {
public:
    [[nodiscard]] static TestAuditResult audit_and_measure_coverage(
        const TelosModule& mod,
        bool require_path_complete = false,
        unsigned timeout_ms = 5000,
        const ImportedSymbolTable* imports = nullptr);

    [[nodiscard]] static std::vector<CandidateTestInput> synthesize_missing_inputs(
        const TelosModule& mod,
        std::string_view fn_filter = {},
        unsigned timeout_ms = 5000,
        const ImportedSymbolTable* imports = nullptr);

    [[nodiscard]] static bool check_ensures_for_concrete_io(
        const TelosModule& mod,
        std::string_view target_fn_id,
        const std::vector<Expr>& args,
        const std::optional<Expr>& ret_val,
        unsigned timeout_ms = 5000,
        const ImportedSymbolTable* imports = nullptr);
};

}  // namespace telos
