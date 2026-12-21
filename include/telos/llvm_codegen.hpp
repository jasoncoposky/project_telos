#pragma once

#include "telos/verifier.hpp"

#include <cstdint>
#include <string>
#include <string_view>

namespace telos {

enum class OptLevel : uint8_t { O0, O2 };

struct CodegenOptions {
    std::string target_triple = {};   // empty -> host default target triple
    std::string cpu = {};             // empty -> "x86-64" on x86_64, else "generic"
    OptLevel opt_level = OptLevel::O2;
    bool emit_node_metadata = true;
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

// Type-enforced barrier: EVERY codegen entrypoint accepts ONLY const VerifiedTelosModule&!
class TelosLlvmBackend {
public:
    [[nodiscard]] static CodegenResult emit_ir(
        const VerifiedTelosModule& verified,
        const CodegenOptions& opts = {});

    [[nodiscard]] static CodegenResult emit_object(
        const VerifiedTelosModule& verified,
        const std::string& obj_path,
        const CodegenOptions& opts = {});

    [[nodiscard]] static LinkResult link_executable(
        const std::string& obj_path,
        const std::string& exe_path);

    [[nodiscard]] static JitRunResult run_jit(
        const VerifiedTelosModule& verified,
        std::string_view entry_fn = "main",
        const CodegenOptions& opts = {});

    [[nodiscard]] static std::string emit_c_header(
        const VerifiedTelosModule& verified);
};

}  // namespace telos
