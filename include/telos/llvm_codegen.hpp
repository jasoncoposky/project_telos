#pragma once

#include "telos/contract_explainer.hpp"
#include "telos/mutator.hpp"
#include "telos/test_engine.hpp"
#include "telos/verifier.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace telos {

enum class OptLevel : uint8_t { O0, O2, O3 };

struct LinkOptions {
    std::vector<std::string> link_libs;    // e.g. "crypto", "z", "erasurecode" (-l<name>)
    std::vector<std::string> link_dirs;    // e.g. "/usr/local/lib" (-L<dir> + -Wl,-rpath,<dir>)
    std::vector<std::string> pkg_config;   // e.g. "libcrypto", "zlib", "fuse"
    std::vector<std::string> extra_objs;   // additional .o/.a/.so files to link

    bool empty() const noexcept {
        return link_libs.empty() && link_dirs.empty() && pkg_config.empty() && extra_objs.empty();
    }
};

struct CodegenOptions {
    std::string target_triple = {};   // empty -> host default target triple
    std::string cpu = {};             // empty -> "x86-64" on x86_64, else "generic"
    OptLevel opt_level = OptLevel::O2;
    bool emit_node_metadata = true;
    LinkOptions jit_link_opts = {};   // external C libraries to dlopen for ORC JIT execution
};

struct CodegenResult {
    bool ok = false;
    std::string llvm_ir;
    std::string error;
};

struct JitRunResult {
    bool ok = false;
    int64_t exit_value = 0;
    std::string error;
};

struct LinkResult {
    bool ok = false;
    std::string error;
};

struct TestCaseResult {
    std::string test_id;
    std::string target_fn_id;
    bool passed = false;
    std::string expected_str;
    std::string actual_str;
    std::string error;
};

struct TestSuiteRunResult {
    bool ok = false;
    size_t passed_tests = 0;
    size_t failed_tests = 0;
    std::vector<TestCaseResult> results;
    PathCoverageReport coverage;
    std::string error;
};

struct TestSynthesisResult {
    bool ok = false;
    std::vector<TestDecl> synthesized_tests;
    PathCoverageReport before_coverage;
    PathCoverageReport after_coverage;
    std::string error;
};

struct ImportedModuleProofHints {
    std::unordered_set<std::string> overflow_proved_fn_ids;
    std::unordered_set<std::string> loops_proved_fn_ids;
    std::unordered_set<std::string> pure_terminating_fn_ids;
};

// Type-enforced barrier: EVERY codegen entrypoint accepts ONLY const VerifiedTelosModule&
// or const VerifiedWorkspace&!
class TelosLlvmBackend {
public:
    [[nodiscard]] static CodegenResult emit_ir(
        const VerifiedTelosModule& verified,
        const CodegenOptions& opts = {});

    [[nodiscard]] static std::unordered_map<std::string, ImportedModuleProofHints>
    build_workspace_proof_hints(const VerifiedWorkspace& ws);

    [[nodiscard]] static CodegenResult emit_module_ir(
        const VerifiedTelosModule& verified,
        const ImportedSymbolTable* imports,
        const std::unordered_map<std::string, ImportedModuleProofHints>* import_hints = nullptr,
        const CodegenOptions& opts = {});

    [[nodiscard]] static CodegenResult emit_object(
        const VerifiedTelosModule& verified,
        const std::string& obj_path,
        const CodegenOptions& opts = {});

    [[nodiscard]] static CodegenResult emit_module_object(
        const VerifiedTelosModule& verified,
        const ImportedSymbolTable* imports,
        const std::unordered_map<std::string, ImportedModuleProofHints>* import_hints,
        const std::string& obj_path,
        const CodegenOptions& opts = {});

    [[nodiscard]] static CodegenResult emit_workspace_lto_object(
        const VerifiedWorkspace& ws,
        const std::string& obj_path,
        const CodegenOptions& opts = {});

    [[nodiscard]] static LinkResult link_executable(
        const std::string& obj_path,
        const std::string& exe_path,
        const LinkOptions& link_opts = {});

    [[nodiscard]] static LinkResult link_objects_to_executable(
        const std::vector<std::string>& obj_paths,
        const std::string& exe_path,
        const LinkOptions& link_opts = {});

    [[nodiscard]] static LinkResult link_objects_to_shared_lib(
        const std::vector<std::string>& obj_paths,
        const std::string& shared_lib_path,
        const LinkOptions& link_opts = {});

    [[nodiscard]] static LinkResult link_objects_to_static_lib(
        const std::vector<std::string>& obj_paths,
        const std::string& lib_path);

    [[nodiscard]] static JitRunResult run_jit(
        const VerifiedTelosModule& verified,
        std::string_view entry_fn = "main",
        const CodegenOptions& opts = {});

    [[nodiscard]] static JitRunResult run_workspace_jit(
        const VerifiedWorkspace& ws,
        std::string_view entry_module,
        std::string_view entry_fn = "main",
        const CodegenOptions& opts = {});

    [[nodiscard]] static std::string emit_c_header(
        const VerifiedTelosModule& verified);

    [[nodiscard]] static std::string emit_workspace_c_header(
        const VerifiedWorkspace& ws);

    [[nodiscard]] static TestSuiteRunResult run_tests_jit(
        const VerifiedTelosModule& verified,
        const CodegenOptions& opts = {});

    [[nodiscard]] static TestSuiteRunResult run_workspace_tests_jit(
        const VerifiedWorkspace& ws,
        const CodegenOptions& opts = {});

    [[nodiscard]] static TestSynthesisResult synthesize_tests_jit(
        const VerifiedTelosModule& verified,
        std::string_view fn_filter = {},
        const CodegenOptions& opts = {});

    [[nodiscard]] static MutationAuditReport audit_mutations_jit(
        const VerifiedTelosModule& verified,
        const MutationAuditOptions& opts = {},
        const CodegenOptions& cg_opts = {});

    [[nodiscard]] static ContractExplanationReport explain_module_contracts_jit(
        const VerifiedTelosModule& verified,
        const ContractExplainOptions& opts = {},
        const CodegenOptions& cg_opts = {});

    [[nodiscard]] static ContractExplanationReport explain_workspace_contracts_jit(
        const VerifiedWorkspace& ws,
        std::string_view module_filter = {},
        const ContractExplainOptions& opts = {},
        const CodegenOptions& cg_opts = {});
};

}  // namespace telos
