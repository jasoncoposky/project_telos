#pragma once

#include "telos/ir.hpp"
#include "telos/verifier.hpp"

#include <nlohmann/json.hpp>

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace telos {

enum class ContractStrength : uint8_t {
    Strong,
    Partial,
    Unconstrained,
    Vacuous,
    Tautological,
};

[[nodiscard]] std::string_view contract_strength_name(ContractStrength s) noexcept;

struct ContractExplainOptions {
    std::string fn_filter;          // empty = all matching functions; matches fn.name or fn.id
    bool include_private = false;   // when fn_filter is empty, default explains public fns (unless none exist)
    size_t max_valid_examples = 5;
    size_t max_rejected_examples = 3;
    bool with_mutations = false;    // when true in TelosLlvmBackend::explain_*_jit, runs audit_mutations_jit
    size_t max_mutants_per_fn = 16;
    unsigned smt_timeout_ms = 2000;
};

struct ConcreteWitnessExample {
    std::string kind;  // "typical", "zero_boundary", "min_boundary", "max_boundary", "diverse", "near_miss_rejected"
    std::string summary;
    std::vector<std::pair<std::string, std::string>> args;
    std::vector<Expr> arg_exprs;
    bool evaluated_jit = false;
    std::string observed_output;
    std::string violated_clause;
};

struct SpecAmbiguityQuestion {
    std::string mutant_id;
    std::string json_path;
    std::string operator_name;
    std::string original_sexpr;
    std::string mutated_sexpr;
    std::string distinguishing_args_json;
    std::string current_output;
    std::string mutant_output;
    std::string question_text;
    std::string suggested_test_sexpr;
};

struct FunctionContractExplanation {
    std::string module_name;
    std::string fn_id;
    std::string fn_name;
    std::string signature_display;
    bool is_public = false;
    bool export_c = false;
    ContractStrength strength = ContractStrength::Unconstrained;
    std::string strength_reason;
    std::vector<std::string> requires_english;
    std::vector<std::string> requires_sexpr;
    std::vector<std::string> ensures_english;
    std::vector<std::string> ensures_sexpr;
    std::vector<std::string> allowed_effects;
    std::vector<std::string> forbidden_effects;
    std::vector<std::string> loop_summaries;
    std::vector<std::string> security_notes;
    std::vector<ConcreteWitnessExample> valid_examples;
    std::vector<ConcreteWitnessExample> rejected_examples;
    bool mutations_audited = false;
    size_t total_mutants = 0;
    size_t killed_by_contract = 0;
    size_t killed_by_test = 0;
    std::vector<SpecAmbiguityQuestion> ambiguity_questions;
};

struct ContractExplanationReport {
    bool ok = true;
    std::string workspace_or_module;
    std::vector<FunctionContractExplanation> functions;
    std::string error;
};

[[nodiscard]] std::string render_expr_english(const Expr& expr);

[[nodiscard]] ContractExplanationReport explain_module_contracts_static(
    const VerifiedTelosModule& verified,
    const ContractExplainOptions& opts = {},
    const ImportedSymbolTable* imports = nullptr);

[[nodiscard]] nlohmann::json contract_explanation_to_json(
    const ContractExplanationReport& report);

[[nodiscard]] std::string contract_explanation_to_markdown(
    const ContractExplanationReport& report);

}  // namespace telos
