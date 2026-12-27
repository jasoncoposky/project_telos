#include "llvm_codegen_internal.hpp"
#include "telos/codec.hpp"

#include <nlohmann/json.hpp>

#include <llvm/ADT/StringMap.h>
#include <llvm/Analysis/CGSCCPassManager.h>
#include <llvm/Analysis/LoopAnalysisManager.h>
#include <llvm/ExecutionEngine/Orc/ExecutionUtils.h>
#include <llvm/ExecutionEngine/Orc/LLJIT.h>
#include <llvm/ExecutionEngine/Orc/ThreadSafeModule.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/LegacyPassManager.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/PassManager.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Linker/Linker.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Passes/OptimizationLevel.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Support/CodeGen.h>
#include <llvm/Support/Error.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/Support/raw_ostream.h>
#include <llvm/Target/TargetMachine.h>
#include <llvm/Target/TargetOptions.h>
#include <llvm/TargetParser/Host.h>
#include <llvm/TargetParser/Triple.h>
#include <llvm/Transforms/Utils/Cloning.h>

#include <algorithm>
#include <bit>
#include <cerrno>
#include <charconv>
#include <cstdio>
#include <dlfcn.h>
#include <fcntl.h>
#include <filesystem>
#include <memory>
#include <mutex>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#include <unordered_map>
#include <utility>
#include <variant>
#include <vector>

namespace telos {

namespace codegen_detail {

std::optional<ConcreteValue> eval_test_literal_concrete(const Expr& expr, TelosType expected_type) {
    if (const auto* lit_b = std::get_if<Expr::LitBool>(&expr.node)) {
        if (expected_type.kind != TypeKind::Bool) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::Bool;
        v.bool_val = lit_b->value;
        return v;
    }
    if (const auto* lit_i32 = std::get_if<Expr::LitI32>(&expr.node)) {
        if (expected_type.kind == TypeKind::I32) {
            ConcreteValue v;
            v.kind = TypeKind::I32;
            v.i32_val = lit_i32->value;
            return v;
        }
        if (expected_type.kind == TypeKind::U8) {
            if (lit_i32->value < 0 || lit_i32->value > 255) {
                return std::nullopt;
            }
            ConcreteValue v;
            v.kind = TypeKind::U8;
            v.u8_val = static_cast<uint8_t>(lit_i32->value);
            return v;
        }
        return std::nullopt;
    }
    if (const auto* lit_i64 = std::get_if<Expr::LitI64>(&expr.node)) {
        if (expected_type.kind != TypeKind::I64) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::I64;
        v.i64_val = lit_i64->value;
        return v;
    }
    if (const auto* lit_u32 = std::get_if<Expr::LitU32>(&expr.node)) {
        if (expected_type.kind != TypeKind::U32) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::U32;
        v.u32_val = lit_u32->value;
        return v;
    }
    if (const auto* lit_u64 = std::get_if<Expr::LitU64>(&expr.node)) {
        if (expected_type.kind != TypeKind::U64) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::U64;
        v.u64_val = lit_u64->value;
        return v;
    }
    if (const auto* lit_f32 = std::get_if<Expr::LitF32>(&expr.node)) {
        if (expected_type.kind != TypeKind::F32) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::F32;
        v.f32_val = lit_f32->value;
        return v;
    }
    if (const auto* lit_f64 = std::get_if<Expr::LitF64>(&expr.node)) {
        if (expected_type.kind != TypeKind::F64) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::F64;
        v.f64_val = lit_f64->value;
        return v;
    }
    if (const auto* lit_s = std::get_if<Expr::LitStrZ>(&expr.node)) {
        if (expected_type.kind != TypeKind::StrZ) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::StrZ;
        v.str_val = lit_s->value;
        return v;
    }
    if (const auto* unary = std::get_if<Expr::Unary>(&expr.node)) {
        if (unary->op == UnaryOp::Neg && unary->operand != nullptr) {
            if (const auto* inner_i32 = std::get_if<Expr::LitI32>(&unary->operand->node)) {
                if (expected_type.kind != TypeKind::I32) {
                    return std::nullopt;
                }
                ConcreteValue v;
                v.kind = TypeKind::I32;
                v.i32_val = static_cast<int32_t>(0u - static_cast<uint32_t>(inner_i32->value));
                return v;
            }
            if (const auto* inner_i64 = std::get_if<Expr::LitI64>(&unary->operand->node)) {
                if (expected_type.kind != TypeKind::I64) {
                    return std::nullopt;
                }
                ConcreteValue v;
                v.kind = TypeKind::I64;
                v.i64_val = static_cast<int64_t>(0ULL - static_cast<uint64_t>(inner_i64->value));
                return v;
            }
            if (const auto* inner_f32 = std::get_if<Expr::LitF32>(&unary->operand->node)) {
                if (expected_type.kind != TypeKind::F32) {
                    return std::nullopt;
                }
                ConcreteValue v;
                v.kind = TypeKind::F32;
                v.f32_val = -inner_f32->value;
                return v;
            }
            if (const auto* inner_f64 = std::get_if<Expr::LitF64>(&unary->operand->node)) {
                if (expected_type.kind != TypeKind::F64) {
                    return std::nullopt;
                }
                ConcreteValue v;
                v.kind = TypeKind::F64;
                v.f64_val = -inner_f64->value;
                return v;
            }
        }
    }
    return std::nullopt;
}

}  // namespace codegen_detail

using codegen_detail::ConcreteValue;
using codegen_detail::ModuleLowerer;
using codegen_detail::ThunkSpec;
using codegen_detail::eval_test_literal_concrete;

namespace {

struct TargetSetup {
    bool ok = false;
    std::string triple;
    std::string cpu;
    std::unique_ptr<llvm::TargetMachine> tm;
    std::string error;
};

void init_llvm_targets_once() {
    static std::once_flag init_flag;
    std::call_once(init_flag, []() {
        llvm::InitializeAllTargetInfos();
        llvm::InitializeAllTargets();
        llvm::InitializeAllTargetMCs();
        llvm::InitializeAllAsmPrinters();
        llvm::InitializeAllAsmParsers();
    });
}

TargetSetup create_target_machine(const CodegenOptions& opts,
                                  const std::string& override_triple = {}) {
    init_llvm_targets_once();

    TargetSetup setup;
    if (!override_triple.empty()) {
        setup.triple = override_triple;
    } else if (!opts.target_triple.empty()) {
        setup.triple = opts.target_triple;
    } else {
        setup.triple = llvm::sys::getDefaultTargetTriple();
    }

    const llvm::Triple parsed_triple(setup.triple);
    std::string features;
    if (opts.cpu == "native") {
        const llvm::Triple host_triple(llvm::sys::getDefaultTargetTriple());
        if (parsed_triple.getArch() == host_triple.getArch()) {
            std::string host_cpu = llvm::sys::getHostCPUName().str();
            if (!host_cpu.empty() && host_cpu != "generic") {
                setup.cpu = std::move(host_cpu);
            } else if (parsed_triple.getArch() == llvm::Triple::x86_64) {
                setup.cpu = "x86-64";
            } else {
                setup.cpu = "generic";
            }
            llvm::StringMap<bool> host_features;
            if (llvm::sys::getHostCPUFeatures(host_features)) {
                std::vector<std::string> feat_list;
                feat_list.reserve(host_features.size());
                for (const auto& kv : host_features) {
                    feat_list.push_back((kv.second ? "+" : "-") + kv.first().str());
                }
                std::sort(feat_list.begin(), feat_list.end());
                for (size_t i = 0; i < feat_list.size(); ++i) {
                    if (i > 0) features.push_back(',');
                    features += feat_list[i];
                }
            }
        } else {
            setup.error = "Cannot use --cpu native when cross-compiling for target '" + setup.triple + "'";
            return setup;
        }
    } else if (!opts.cpu.empty()) {
        setup.cpu = opts.cpu;
    } else if (parsed_triple.getArch() == llvm::Triple::x86_64) {
        setup.cpu = "x86-64";
    } else {
        setup.cpu = "generic";
    }

    std::string lookup_err;
    const llvm::Target* target = llvm::TargetRegistry::lookupTarget(setup.triple, lookup_err);
    if (target == nullptr) {
        setup.error = "Unsupported target triple '" + setup.triple + "': " + lookup_err;
        return setup;
    }

    llvm::TargetOptions topts;
    llvm::CodeGenOptLevel cg_opt = llvm::CodeGenOptLevel::None;
    switch (opts.opt_level) {
        case OptLevel::O0:
            cg_opt = llvm::CodeGenOptLevel::None;
            break;
        case OptLevel::O2:
            cg_opt = llvm::CodeGenOptLevel::Default;
            break;
        case OptLevel::O3:
            cg_opt = llvm::CodeGenOptLevel::Aggressive;
            break;
    }

    setup.tm.reset(target->createTargetMachine(
        setup.triple,
        setup.cpu,
        features,
        topts,
        llvm::Reloc::PIC_,
        llvm::CodeModel::Small,
        cg_opt));
    if (!setup.tm) {
        setup.error = "Failed to create TargetMachine for triple '" + setup.triple +
                      "' cpu '" + setup.cpu + "'";
        return setup;
    }

    setup.ok = true;
    return setup;
}

std::string format_concrete_value(const ConcreteValue& v) {
    switch (v.kind) {
        case TypeKind::Void:
            return "void";
        case TypeKind::Bool:
            return v.bool_val ? "true" : "false";
        case TypeKind::I32:
            return std::to_string(v.i32_val);
        case TypeKind::I64:
            return std::to_string(v.i64_val);
        case TypeKind::U8:
            return std::to_string(static_cast<unsigned>(v.u8_val));
        case TypeKind::U32:
            return std::to_string(v.u32_val);
        case TypeKind::U64:
            return std::to_string(v.u64_val);
        case TypeKind::F32: {
            char buf[64];
            auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), v.f32_val);
            return (ec == std::errc{}) ? std::string(buf, ptr) : std::to_string(v.f32_val);
        }
        case TypeKind::F64: {
            char buf[64];
            auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), v.f64_val);
            return (ec == std::errc{}) ? std::string(buf, ptr) : std::to_string(v.f64_val);
        }
        case TypeKind::StrZ:
            return v.str_is_null ? "<null>" : v.str_val;
        default:
            return "<unsupported>";
    }
}

bool concrete_values_equal(const ConcreteValue& a, const ConcreteValue& b) noexcept {
    if (a.kind != b.kind) {
        return false;
    }
    switch (a.kind) {
        case TypeKind::Void:
            return true;
        case TypeKind::Bool:
            return a.bool_val == b.bool_val;
        case TypeKind::I32:
            return a.i32_val == b.i32_val;
        case TypeKind::I64:
            return a.i64_val == b.i64_val;
        case TypeKind::U8:
            return a.u8_val == b.u8_val;
        case TypeKind::U32:
            return a.u32_val == b.u32_val;
        case TypeKind::U64:
            return a.u64_val == b.u64_val;
        case TypeKind::F32:
            return std::bit_cast<uint32_t>(a.f32_val) == std::bit_cast<uint32_t>(b.f32_val);
        case TypeKind::F64:
            return std::bit_cast<uint64_t>(a.f64_val) == std::bit_cast<uint64_t>(b.f64_val);
        case TypeKind::StrZ:
            return !a.str_is_null && !b.str_is_null && a.str_val == b.str_val;
        default:
            return false;
    }
}

bool run_optimization_pipeline(llvm::Module& mod,
                               llvm::TargetMachine& tm,
                               OptLevel opt_level,
                               std::string& error_out) {
    if (opt_level == OptLevel::O2 || opt_level == OptLevel::O3) {
        llvm::LoopAnalysisManager LAM;
        llvm::FunctionAnalysisManager FAM;
        llvm::CGSCCAnalysisManager CGAM;
        llvm::ModuleAnalysisManager MAM;

        llvm::PassBuilder PB(&tm);
        PB.registerModuleAnalyses(MAM);
        PB.registerCGSCCAnalyses(CGAM);
        PB.registerFunctionAnalyses(FAM);
        PB.registerLoopAnalyses(LAM);
        PB.crossRegisterProxies(LAM, FAM, CGAM, MAM);

        const llvm::OptimizationLevel llvm_opt =
            (opt_level == OptLevel::O3) ? llvm::OptimizationLevel::O3
                                        : llvm::OptimizationLevel::O2;
        llvm::ModulePassManager MPM = PB.buildPerModuleDefaultPipeline(llvm_opt);
        MPM.run(mod, MAM);
    }

    std::string verify_err;
    llvm::raw_string_ostream verify_os(verify_err);
    if (llvm::verifyModule(mod, &verify_os)) {
        verify_os.flush();
        error_out = "LLVM module verification failed after optimization: " + verify_err;
        return false;
    }
    return true;
}

std::optional<std::string> validate_link_path(const std::string& path, std::string_view label) {
    if (path.empty()) {
        return std::string(label) + " must not be empty";
    }
    if (path.find('\0') != std::string::npos) {
        return std::string(label) + " must not contain embedded NUL bytes";
    }
    if (path.front() == '-' || path.front() == '@') {
        return std::string(label) +
               " must not start with '-' or '@' (disallowed linker flag or response file)";
    }
    return std::nullopt;
}

LinkResult run_linker_tool(const std::string& tool, const std::vector<std::string>& args) {
    // Build argv vector strictly BEFORE fork() so child only calls async-signal-safe functions.
    std::vector<char*> argv;
    argv.reserve(args.size() + 1);
    for (const auto& a : args) {
        argv.push_back(const_cast<char*>(a.c_str()));
    }
    argv.push_back(nullptr);
    const char* tool_cstr = tool.c_str();

    int err_pipe[2] = {-1, -1};
    if (pipe2(err_pipe, O_CLOEXEC) != 0) {
        return LinkResult{false, "Failed to create pipe for linker output capture"};
    }

    const pid_t pid = fork();
    if (pid < 0) {
        close(err_pipe[0]);
        close(err_pipe[1]);
        return LinkResult{false, "fork() failed while invoking '" + tool + "'"};
    }

    if (pid == 0) {
        close(err_pipe[0]);
        while (dup2(err_pipe[1], STDOUT_FILENO) < 0 && errno == EINTR) {}
        while (dup2(err_pipe[1], STDERR_FILENO) < 0 && errno == EINTR) {}
        if (err_pipe[1] != STDOUT_FILENO && err_pipe[1] != STDERR_FILENO) {
            close(err_pipe[1]);
        }

        execvp(tool_cstr, argv.data());
        _exit(127);
    }

    close(err_pipe[1]);
    constexpr size_t kMaxLinkerErrorBytes = 256u * 1024u;
    std::string err_buf;
    bool truncated = false;
    char chunk[4096];
    for (;;) {
        const ssize_t n = read(err_pipe[0], chunk, sizeof(chunk));
        if (n > 0) {
            const size_t n_sz = static_cast<size_t>(n);
            if (err_buf.size() < kMaxLinkerErrorBytes) {
                const size_t avail = kMaxLinkerErrorBytes - err_buf.size();
                const size_t to_copy = std::min(n_sz, avail);
                err_buf.append(chunk, to_copy);
                if (to_copy < n_sz) {
                    truncated = true;
                }
            } else {
                truncated = true;
            }
        } else if (n == 0) {
            break;
        } else if (errno == EINTR) {
            continue;
        } else {
            break;
        }
    }
    close(err_pipe[0]);
    if (truncated) {
        err_buf += "\n... [linker output truncated]";
    }

    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            return LinkResult{false, "waitpid() failed while waiting for '" + tool + "'"};
        }
    }

    if (WIFEXITED(status) && WEXITSTATUS(status) == 0) {
        return LinkResult{true, {}};
    }

    std::string msg = "Linker '" + tool + "' failed";
    if (WIFEXITED(status)) {
        msg += " with exit code " + std::to_string(WEXITSTATUS(status));
    } else if (WIFSIGNALED(status)) {
        msg += " with signal " + std::to_string(WTERMSIG(status));
    }
    if (!err_buf.empty()) {
        msg += ": " + err_buf;
    }
    return LinkResult{false, std::move(msg)};
}

CodegenResult emit_ir_impl(
    const VerifiedTelosModule& verified,
    const ImportedSymbolTable* imports,
    const std::unordered_map<std::string, ImportedModuleProofHints>* import_hints,
    const CodegenOptions& opts,
    bool multimodule_mode) {
    TargetSetup ts = create_target_machine(opts);
    if (!ts.ok) {
        return CodegenResult{false, {}, std::move(ts.error)};
    }

    llvm::LLVMContext ctx;
    ModuleLowerer lowerer(verified,
                          ctx,
                          ts.triple,
                          ts.cpu,
                          ts.tm->createDataLayout(),
                          opts.emit_node_metadata,
                          std::nullopt,
                          {},
                          imports,
                          import_hints,
                          multimodule_mode);
    auto lowered = lowerer.run();
    if (!lowered.ok) {
        return CodegenResult{false, {}, std::move(lowered.error)};
    }

    std::string opt_err;
    if (!run_optimization_pipeline(*lowered.module, *ts.tm, opts.opt_level, opt_err)) {
        return CodegenResult{false, {}, std::move(opt_err)};
    }

    std::string ir_str;
    llvm::raw_string_ostream ir_os(ir_str);
    lowered.module->print(ir_os, nullptr);
    ir_os.flush();
    return CodegenResult{true, std::move(ir_str), {}};
}

CodegenResult emit_object_impl(
    const VerifiedTelosModule& verified,
    const ImportedSymbolTable* imports,
    const std::unordered_map<std::string, ImportedModuleProofHints>* import_hints,
    const std::string& obj_path,
    const CodegenOptions& opts,
    bool multimodule_mode) {
    if (obj_path.empty()) {
        return CodegenResult{false, {}, "Object output path must not be empty"};
    }

    TargetSetup ts = create_target_machine(opts);
    if (!ts.ok) {
        return CodegenResult{false, {}, std::move(ts.error)};
    }

    llvm::LLVMContext ctx;
    ModuleLowerer lowerer(verified,
                          ctx,
                          ts.triple,
                          ts.cpu,
                          ts.tm->createDataLayout(),
                          opts.emit_node_metadata,
                          std::nullopt,
                          {},
                          imports,
                          import_hints,
                          multimodule_mode);
    auto lowered = lowerer.run();
    if (!lowered.ok) {
        return CodegenResult{false, {}, std::move(lowered.error)};
    }

    std::string opt_err;
    if (!run_optimization_pipeline(*lowered.module, *ts.tm, opts.opt_level, opt_err)) {
        return CodegenResult{false, {}, std::move(opt_err)};
    }

    std::string ir_str;
    llvm::raw_string_ostream ir_os(ir_str);
    lowered.module->print(ir_os, nullptr);
    ir_os.flush();

    std::error_code ec;
    llvm::raw_fd_ostream dest(obj_path, ec, llvm::sys::fs::OF_None);
    if (ec) {
        return CodegenResult{
            false, {}, "Failed to open object file '" + obj_path + "': " + ec.message()};
    }

    llvm::legacy::PassManager emit_pm;
    if (ts.tm->addPassesToEmitFile(emit_pm, dest, nullptr, llvm::CodeGenFileType::ObjectFile)) {
        return CodegenResult{
            false,
            {},
            "TargetMachine cannot emit an object file for target '" + ts.triple + "'"};
    }

    emit_pm.run(*lowered.module);
    dest.flush();
    if (dest.has_error()) {
        const std::string err_msg = dest.error().message();
        dest.clear_error();
        return CodegenResult{
            false, {}, "Failed writing object file '" + obj_path + "': " + err_msg};
    }

    return CodegenResult{true, std::move(ir_str), {}};
}

bool invoke_jit_entry_addr(llvm::orc::ExecutorAddr addr,
                           TypeKind ret_kind,
                           int64_t& exit_val_out,
                           std::string& error_out) {
    switch (ret_kind) {
        case TypeKind::Void: {
            auto fn_ptr = addr.toPtr<void (*)()>();
            fn_ptr();
            exit_val_out = 0;
            return true;
        }
        case TypeKind::Bool: {
            auto fn_ptr = addr.toPtr<bool (*)()>();
            exit_val_out = fn_ptr() ? 1 : 0;
            return true;
        }
        case TypeKind::I32: {
            auto fn_ptr = addr.toPtr<int32_t (*)()>();
            exit_val_out = static_cast<int64_t>(fn_ptr());
            return true;
        }
        case TypeKind::I64: {
            auto fn_ptr = addr.toPtr<int64_t (*)()>();
            exit_val_out = fn_ptr();
            return true;
        }
        case TypeKind::U8: {
            auto fn_ptr = addr.toPtr<uint8_t (*)()>();
            exit_val_out = static_cast<int64_t>(fn_ptr());
            return true;
        }
        case TypeKind::U32: {
            auto fn_ptr = addr.toPtr<uint32_t (*)()>();
            exit_val_out = static_cast<int64_t>(fn_ptr());
            return true;
        }
        case TypeKind::U64: {
            auto fn_ptr = addr.toPtr<uint64_t (*)()>();
            exit_val_out = static_cast<int64_t>(fn_ptr());
            return true;
        }
        default:
            error_out = "Unsupported JIT return type";
            return false;
    }
}

bool invoke_jit_thunk_addr(llvm::orc::ExecutorAddr addr,
                           TypeKind ret_kind,
                           ConcreteValue& val_out,
                           std::string& error_out) {
    val_out = ConcreteValue{};
    val_out.kind = ret_kind;
    if (ret_kind == TypeKind::StrZ) {
        auto fn_ptr = addr.toPtr<const char* (*)()>();
        const char* raw_ptr = fn_ptr();
        if (raw_ptr == nullptr) {
            val_out.str_is_null = true;
        } else {
            val_out.str_val = std::string(raw_ptr);
        }
        return true;
    }
    if (ret_kind == TypeKind::F32) {
        auto fn_ptr = addr.toPtr<float (*)()>();
        val_out.f32_val = fn_ptr();
        return true;
    }
    if (ret_kind == TypeKind::F64) {
        auto fn_ptr = addr.toPtr<double (*)()>();
        val_out.f64_val = fn_ptr();
        return true;
    }
    auto fn_ptr = addr.toPtr<int64_t (*)()>();
    const int64_t raw = fn_ptr();
    switch (ret_kind) {
        case TypeKind::Void:
            return true;
        case TypeKind::Bool:
            val_out.bool_val = (raw != 0);
            return true;
        case TypeKind::U8:
            val_out.u8_val = static_cast<uint8_t>(static_cast<uint64_t>(raw) & 0xFFULL);
            return true;
        case TypeKind::U32:
            val_out.u32_val = static_cast<uint32_t>(static_cast<uint64_t>(raw) & 0xFFFFFFFFULL);
            return true;
        case TypeKind::U64:
            val_out.u64_val = static_cast<uint64_t>(raw);
            return true;
        case TypeKind::I32:
            val_out.i32_val = static_cast<int32_t>(raw);
            return true;
        case TypeKind::I64:
            val_out.i64_val = raw;
            return true;
        default:
            error_out = "Unsupported return type in JIT test thunk execution";
            return false;
    }
}

}  // namespace

std::unordered_map<std::string, ImportedModuleProofHints>
TelosLlvmBackend::build_workspace_proof_hints(const VerifiedWorkspace& ws) {
    std::unordered_map<std::string, ImportedModuleProofHints> hints;
    hints.reserve(ws.ordered_modules().size());

    // Iterate in topological order (dependencies first) so transitive pure_terminating facts
    // propagate soundly from callees to callers across module boundaries.
    for (const auto& vm : ws.ordered_modules()) {
        const TelosModule& mod = vm.module();
        const auto imp_it = ws.import_tables().find(mod.module_name);
        const ImportedSymbolTable* imports =
            (imp_it == ws.import_tables().end()) ? nullptr : &imp_it->second;

        ImportedModuleProofHints h;
        const auto& rep = vm.report();
        h.overflow_proved_fn_ids.reserve(rep.overflow_proved_fn_ids.size());
        for (const auto& id : rep.overflow_proved_fn_ids) {
            h.overflow_proved_fn_ids.insert(id);
        }
        h.loops_proved_fn_ids.reserve(rep.loops_proved_fn_ids.size());
        for (const auto& id : rep.loops_proved_fn_ids) {
            h.loops_proved_fn_ids.insert(id);
        }

        std::unordered_map<std::string, const StructDecl*> structs;
        std::unordered_map<std::string, const EnumDecl*> enums;
        structs.reserve(mod.structs.size() +
                        (imports != nullptr ? imports->canonical_structs.size() * 2 : 0));
        enums.reserve(mod.enums.size() +
                      (imports != nullptr ? imports->canonical_enums.size() * 2 : 0));
        for (const auto& sd : mod.structs) {
            structs.emplace(sd.name, &sd);
        }
        for (const auto& ed : mod.enums) {
            enums.emplace(ed.name, &ed);
        }
        if (imports != nullptr) {
            for (const auto& [k, sd] : imports->canonical_structs) {
                structs.emplace(k, &sd);
            }
            for (const auto& [k, ed] : imports->canonical_enums) {
                enums.emplace(k, &ed);
            }
            for (const auto& [alias, view] : imports->modules_by_alias) {
                for (const auto& sd : view.structs) {
                    const std::string ckey = view.module_name + "::" + sd.name;
                    const auto cit = imports->canonical_structs.find(ckey);
                    structs.emplace(alias + "::" + sd.name,
                                    (cit != imports->canonical_structs.end()) ? &cit->second : &sd);
                }
                for (const auto& ed : view.enums) {
                    const std::string ckey = view.module_name + "::" + ed.name;
                    const auto cit = imports->canonical_enums.find(ckey);
                    enums.emplace(alias + "::" + ed.name,
                                  (cit != imports->canonical_enums.end()) ? &cit->second : &ed);
                }
            }
        }

        const codegen_detail::CallGraphFacts facts =
            codegen_detail::compute_module_call_graph_facts(
                mod, structs, enums, h.loops_proved_fn_ids, imports, &hints);

        for (const auto& fn : mod.functions) {
            if (fn.effects != EffectBits::Pure) {
                continue;
            }
            if (!h.loops_proved_fn_ids.contains(fn.id)) {
                continue;
            }
            if (facts.cyclic_fn_ids.contains(fn.id) ||
                facts.calls_extern_fn_ids.contains(fn.id) ||
                facts.reaches_unproved_while_fn_ids.contains(fn.id) ||
                facts.touches_mutex_fn_ids.contains(fn.id)) {
                continue;
            }
            bool has_interior_mut =
                codegen_detail::type_contains_interior_mutability(fn.ret_type, structs, enums);
            for (const auto& p : fn.params) {
                if (has_interior_mut) {
                    break;
                }
                if (codegen_detail::type_contains_interior_mutability(p.type, structs, enums)) {
                    has_interior_mut = true;
                }
            }
            if (!has_interior_mut) {
                h.pure_terminating_fn_ids.insert(fn.id);
            }
        }

        hints.emplace(mod.module_name, std::move(h));
    }
    return hints;
}

CodegenResult TelosLlvmBackend::emit_ir(const VerifiedTelosModule& verified,
                                        const CodegenOptions& opts) {
    return emit_ir_impl(verified, nullptr, nullptr, opts, /*multimodule_mode=*/false);
}

CodegenResult TelosLlvmBackend::emit_module_ir(
    const VerifiedTelosModule& verified,
    const ImportedSymbolTable* imports,
    const std::unordered_map<std::string, ImportedModuleProofHints>* import_hints,
    const CodegenOptions& opts) {
    return emit_ir_impl(verified, imports, import_hints, opts, /*multimodule_mode=*/true);
}

CodegenResult TelosLlvmBackend::emit_object(const VerifiedTelosModule& verified,
                                            const std::string& obj_path,
                                            const CodegenOptions& opts) {
    return emit_object_impl(verified, nullptr, nullptr, obj_path, opts, /*multimodule_mode=*/false);
}

CodegenResult TelosLlvmBackend::emit_module_object(
    const VerifiedTelosModule& verified,
    const ImportedSymbolTable* imports,
    const std::unordered_map<std::string, ImportedModuleProofHints>* import_hints,
    const std::string& obj_path,
    const CodegenOptions& opts) {
    return emit_object_impl(verified, imports, import_hints, obj_path, opts,
                            /*multimodule_mode=*/true);
}

CodegenResult TelosLlvmBackend::emit_workspace_lto_object(
    const VerifiedWorkspace& ws,
    const std::string& obj_path,
    const CodegenOptions& opts) {
    if (obj_path.empty()) {
        return CodegenResult{false, {}, "Object output path must not be empty"};
    }
    if (ws.ordered_modules().empty()) {
        return CodegenResult{false, {}, "Cannot emit workspace LTO object: workspace has zero modules"};
    }

    TargetSetup ts = create_target_machine(opts);
    if (!ts.ok) {
        return CodegenResult{false, {}, std::move(ts.error)};
    }

    const auto all_hints = build_workspace_proof_hints(ws);
    const llvm::DataLayout dl = ts.tm->createDataLayout();

    llvm::LLVMContext ctx;
    auto merged = std::make_unique<llvm::Module>("telos_workspace_lto", ctx);
    merged->setTargetTriple(ts.triple);
    merged->setDataLayout(dl);

    std::unordered_set<std::string> exported_c_symbols;
    llvm::Linker linker(*merged);

    for (const auto& vm : ws.ordered_modules()) {
        const auto imp_it = ws.import_tables().find(vm.module().module_name);
        const ImportedSymbolTable* imports =
            (imp_it == ws.import_tables().end()) ? nullptr : &imp_it->second;

        ModuleLowerer lowerer(vm,
                              ctx,
                              ts.triple,
                              ts.cpu,
                              dl,
                              opts.emit_node_metadata,
                              std::nullopt,
                              {},
                              imports,
                              &all_hints,
                              /*multimodule_mode=*/true);
        auto lowered = lowerer.run();
        if (!lowered.ok || !lowered.module) {
            return CodegenResult{
                false,
                {},
                "Failed lowering workspace module '" + vm.module().module_name +
                    "' for LTO: " + lowered.error};
        }

        for (const auto& fn : vm.module().functions) {
            if (fn.export_c) {
                const auto name_it = lowered.fn_id_to_llvm_name.find(fn.id);
                if (name_it != lowered.fn_id_to_llvm_name.end()) {
                    exported_c_symbols.insert(name_it->second);
                } else {
                    exported_c_symbols.insert(fn.name);
                }
            }
        }

        if (linker.linkInModule(std::move(lowered.module))) {
            return CodegenResult{
                false,
                {},
                "LLVM IR linker failed merging workspace module '" + vm.module().module_name + "'"};
        }
    }

    // For any export_c function called internally by other functions in the same LTO workspace,
    // clone its body into an InternalLinkage + dso_local helper and redirect intra-workspace
    // direct calls to the clone. Under ELF PIC, external definitions are interposable (PLT) and
    // cannot be inlined by LLVM; redirecting intra-workspace callers to the internal clone
    // eliminates PLT overhead and enables full cross-module LTO inlining while preserving
    // standard ELF symbol interposition for external C callers.
    if (opts.opt_level == OptLevel::O2 || opts.opt_level == OptLevel::O3) {
        std::vector<llvm::Function*> to_clone;
        for (llvm::Function& fn : *merged) {
            if (fn.isDeclaration() || !exported_c_symbols.contains(fn.getName().str())) {
                continue;
            }
            bool has_internal_direct_call = false;
            for (llvm::User* u : fn.users()) {
                if (auto* cb = llvm::dyn_cast<llvm::CallBase>(u)) {
                    if (cb->getCalledFunction() == &fn && cb->getFunction() != &fn) {
                        has_internal_direct_call = true;
                        break;
                    }
                }
            }
            if (has_internal_direct_call) {
                to_clone.push_back(&fn);
            }
        }
        for (llvm::Function* fn : to_clone) {
            llvm::ValueToValueMapTy vmap;
            llvm::Function* clone = llvm::CloneFunction(fn, vmap);
            clone->setName(fn->getName() + ".__telos_local");
            clone->setLinkage(llvm::GlobalValue::InternalLinkage);
            clone->setDSOLocal(true);
            std::vector<llvm::CallBase*> calls;
            for (llvm::User* u : fn->users()) {
                if (auto* cb = llvm::dyn_cast<llvm::CallBase>(u)) {
                    if (cb->getCalledFunction() == fn && cb->getFunction() != fn) {
                        calls.push_back(cb);
                    }
                }
            }
            for (llvm::CallBase* cb : calls) {
                cb->setCalledFunction(clone);
            }
        }
    }

    // Internalize all cross-module non-export_c definitions so LLVM's optimizer can inline
    // and eliminate cross-module helper calls across the entire workspace.
    for (llvm::Function& fn : *merged) {
        if (fn.isDeclaration()) {
            continue;
        }
        if (!exported_c_symbols.contains(fn.getName().str())) {
            fn.setLinkage(llvm::GlobalValue::InternalLinkage);
            fn.setDSOLocal(true);
            // At -O3, aggressively inline internal non-recursive helpers:
            //  - pre-SROA Telos IR carries ~3-4x alloca load/store overhead that disappears
            //    under mem2reg/SROA, so a 1200-inst pre-opt helper optimizes to ~150-300 insts.
            //  - inline small-to-medium shared helpers (<= 4 callers, <= 1200 pre-opt IR insts,
            //    e.g. factored loop/commit stages and shared B-tree/WAL lookup cores wrapped by
            //    typed export_c entrypoints) to eliminate multi-arg / sret stack frames.
            if (opts.opt_level == OptLevel::O3 &&
                !fn.hasFnAttribute(llvm::Attribute::NoInline)) {
                const llvm::StringRef fname = fn.getName();
                if (fname.ends_with("_slow") || fname.ends_with("_cold")) {
                    fn.addFnAttr(llvm::Attribute::NoInline);
                    fn.addFnAttr(llvm::Attribute::Cold);
                } else {
                    const unsigned icount = fn.getInstructionCount();
                    // Detect whether fn contains any CFG cycle (loop) via 3-color DFS.
                    bool has_loop = false;
                    {
                        std::unordered_map<const llvm::BasicBlock*, uint8_t> color;
                        std::vector<std::pair<const llvm::BasicBlock*, llvm::const_succ_iterator>> stk;
                        if (!fn.empty()) {
                            const llvm::BasicBlock* entry = &fn.getEntryBlock();
                            color[entry] = 1;
                            stk.emplace_back(entry, llvm::succ_begin(entry));
                            while (!stk.empty() && !has_loop) {
                                auto& [bb, it] = stk.back();
                                if (it == llvm::succ_end(bb)) {
                                    color[bb] = 2;
                                    stk.pop_back();
                                    continue;
                                }
                                const llvm::BasicBlock* succ = *it;
                                ++it;
                                const uint8_t c = color[succ];
                                if (c == 1) {
                                    has_loop = true;
                                } else if (c == 0) {
                                    color[succ] = 1;
                                    stk.emplace_back(succ, llvm::succ_begin(succ));
                                }
                            }
                        }
                    }
                    size_t call_uses = 0;
                    bool self_recursive = false;
                    bool all_callers_thin = true;
                    for (const llvm::User* u : fn.users()) {
                        ++call_uses;
                        if (const auto* inst = llvm::dyn_cast<llvm::Instruction>(u)) {
                            const llvm::Function* caller = inst->getFunction();
                            if (caller == &fn) {
                                self_recursive = true;
                                break;
                            }
                            if (caller != nullptr && caller->getInstructionCount() > 220) {
                                all_callers_thin = false;
                            }
                        } else {
                            all_callers_thin = false;
                        }
                    }
                    // AlwaysInline:
                    //  1) small helpers (<= 180 pre-SROA insts),
                    //  2) loop-free helpers (<= 600 pre-SROA insts, e.g. leaf-commit / decode stages),
                    //  3) medium looping cores (<= 1200 insts) called only from thin wrappers (<= 220 insts).
                    // Never force-inline large looping helpers (e.g. cold B-tree split / collision loops)
                    // into already-large hot loops — keeps hot loops small and spill-free.
                    if (!self_recursive && call_uses >= 1 &&
                        (icount <= 180 ||
                         (!has_loop && icount <= 600) ||
                         (all_callers_thin && call_uses <= 8 && icount <= 1200))) {
                        fn.addFnAttr(llvm::Attribute::AlwaysInline);
                    } else if (!self_recursive && icount <= 600) {
                        fn.addFnAttr(llvm::Attribute::InlineHint);
                    }
                }
            }
        }
    }
    for (llvm::GlobalVariable& gv : merged->globals()) {
        if (gv.isDeclaration()) {
            continue;
        }
        const llvm::StringRef gname = gv.getName();
        if (gname.starts_with("llvm.")) {
            continue;
        }
        gv.setLinkage(llvm::GlobalValue::InternalLinkage);
        gv.setDSOLocal(true);
    }

    std::string verify_err;
    llvm::raw_string_ostream verify_os(verify_err);
    if (llvm::verifyModule(*merged, &verify_os)) {
        verify_os.flush();
        return CodegenResult{
            false, {}, "Merged LTO LLVM IR verification failed: " + verify_err};
    }

    std::string opt_err;
    if (!run_optimization_pipeline(*merged, *ts.tm, opts.opt_level, opt_err)) {
        return CodegenResult{false, {}, std::move(opt_err)};
    }

    std::string ir_str;
    llvm::raw_string_ostream ir_os(ir_str);
    merged->print(ir_os, nullptr);
    ir_os.flush();

    std::error_code ec;
    llvm::raw_fd_ostream dest(obj_path, ec, llvm::sys::fs::OF_None);
    if (ec) {
        return CodegenResult{
            false, {}, "Failed to open LTO object file '" + obj_path + "': " + ec.message()};
    }

    llvm::legacy::PassManager emit_pm;
    if (ts.tm->addPassesToEmitFile(emit_pm, dest, nullptr, llvm::CodeGenFileType::ObjectFile)) {
        return CodegenResult{
            false,
            {},
            "TargetMachine cannot emit an LTO object file for target '" + ts.triple + "'"};
    }

    emit_pm.run(*merged);
    dest.flush();
    if (dest.has_error()) {
        const std::string err_msg = dest.error().message();
        dest.clear_error();
        return CodegenResult{
            false, {}, "Failed writing LTO object file '" + obj_path + "': " + err_msg};
    }

    return CodegenResult{true, std::move(ir_str), {}};
}

namespace {

bool is_safe_link_token(std::string_view s) noexcept {
    if (s.empty() || s.size() > 256) return false;
    for (unsigned char c : s) {
        if (c <= 0x20 || c == 0x7f || c == ';' || c == '|' || c == '&' ||
            c == '$' || c == '`' || c == '"' || c == '\'' || c == '\n' || c == '\r') {
            return false;
        }
    }
    return true;
}

bool is_safe_pkg_name(std::string_view s) noexcept {
    if (s.empty() || s.size() > 128 || s[0] == '-') return false;
    for (unsigned char c : s) {
        const bool ok = (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') ||
                        (c >= '0' && c <= '9') || c == '_' || c == '-' || c == '.' || c == '+';
        if (!ok) return false;
    }
    return true;
}

bool run_pkg_config_libs(const std::vector<std::string>& pkgs,
                         std::vector<std::string>& out_flags,
                         std::string& err_out) {
    if (pkgs.empty()) return true;
    for (const auto& pkg : pkgs) {
        if (!is_safe_pkg_name(pkg)) {
            err_out = "Invalid pkg-config package name: '" + pkg + "'";
            return false;
        }
    }
    int pipefd[2] = {-1, -1};
    if (::pipe(pipefd) != 0) {
        err_out = "Failed creating pipe for pkg-config";
        return false;
    }
    const pid_t pid = ::fork();
    if (pid < 0) {
        ::close(pipefd[0]);
        ::close(pipefd[1]);
        err_out = "Failed to fork pkg-config";
        return false;
    }
    if (pid == 0) {
        ::close(pipefd[0]);
        ::dup2(pipefd[1], STDOUT_FILENO);
        ::dup2(pipefd[1], STDERR_FILENO);
        ::close(pipefd[1]);
        std::vector<char*> argv;
        argv.push_back(const_cast<char*>("pkg-config"));
        argv.push_back(const_cast<char*>("--libs"));
        for (const auto& p : pkgs) argv.push_back(const_cast<char*>(p.c_str()));
        argv.push_back(nullptr);
        ::execvp("pkg-config", argv.data());
        ::_exit(127);
    }
    ::close(pipefd[1]);
    std::string output;
    char buf[1024];
    for (;;) {
        const ssize_t n = ::read(pipefd[0], buf, sizeof(buf));
        if (n > 0) output.append(buf, static_cast<size_t>(n));
        else if (n == 0) break;
        else if (errno == EINTR) continue;
        else break;
    }
    ::close(pipefd[0]);
    int status = 0;
    while (::waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        err_out = "pkg-config --libs failed: " + output;
        return false;
    }
    // Split whitespace-separated flags cleanly
    size_t i = 0;
    while (i < output.size()) {
        while (i < output.size() && (output[i] == ' ' || output[i] == '\t' || output[i] == '\n' || output[i] == '\r')) ++i;
        if (i >= output.size()) break;
        size_t j = i;
        while (j < output.size() && output[j] != ' ' && output[j] != '\t' && output[j] != '\n' && output[j] != '\r') ++j;
        std::string tok = output.substr(i, j - i);
        if (!tok.empty()) out_flags.push_back(std::move(tok));
        i = j;
    }
    return true;
}

bool append_link_options_args(const LinkOptions& link_opts,
                              std::vector<std::string>& args,
                              std::string& err_out) {
    for (const auto& dir : link_opts.link_dirs) {
        if (!is_safe_link_token(dir) || dir[0] == '-') {
            err_out = "Invalid link search directory: '" + dir + "'";
            return false;
        }
        args.push_back("-L" + dir);
        args.push_back("-Wl,-rpath," + dir);
    }
    for (const auto& obj : link_opts.extra_objs) {
        if (!is_safe_link_token(obj) || obj[0] == '-') {
            err_out = "Invalid extra link object/archive: '" + obj + "'";
            return false;
        }
        args.push_back(obj);
    }
    for (const auto& lib : link_opts.link_libs) {
        if (!is_safe_link_token(lib)) {
            err_out = "Invalid link library: '" + lib + "'";
            return false;
        }
        if (lib.rfind("-l", 0) == 0 || lib.find('/') != std::string::npos) {
            args.push_back(lib);
        } else {
            args.push_back("-l" + lib);
        }
    }
    if (!link_opts.pkg_config.empty()) {
        std::vector<std::string> pc_flags;
        if (!run_pkg_config_libs(link_opts.pkg_config, pc_flags, err_out)) {
            return false;
        }
        for (const auto& f : pc_flags) {
            args.push_back(f);
            if (f.rfind("-L", 0) == 0 && f.size() > 2) {
                args.push_back("-Wl,-rpath," + f.substr(2));
            }
        }
    }
    return true;
}

bool load_jit_external_libs(const LinkOptions& link_opts, std::string& err_out) {
    if (link_opts.empty()) return true;
    std::vector<std::string> search_dirs = link_opts.link_dirs;
    std::vector<std::string> libs = link_opts.link_libs;
    if (!link_opts.pkg_config.empty()) {
        std::vector<std::string> pc_flags;
        if (!run_pkg_config_libs(link_opts.pkg_config, pc_flags, err_out)) {
            return false;
        }
        for (const auto& f : pc_flags) {
            if (f.rfind("-L", 0) == 0 && f.size() > 2) {
                search_dirs.push_back(f.substr(2));
            } else if (f.rfind("-l", 0) == 0 && f.size() > 2) {
                libs.push_back(f.substr(2));
            }
        }
    }
    // Load explicit shared libs in extra_objs first
    for (const auto& obj : link_opts.extra_objs) {
        if (obj.find(".so") != std::string::npos) {
            if (::dlopen(obj.c_str(), RTLD_NOW | RTLD_GLOBAL) == nullptr) {
                const char* dlerr = ::dlerror();
                err_out = "Failed dlopen('" + obj + "'): " + (dlerr ? dlerr : "unknown error");
                return false;
            }
        }
    }
    for (const auto& raw_lib : libs) {
        const std::string lib = (raw_lib.rfind("-l", 0) == 0) ? raw_lib.substr(2) : raw_lib;
        if (lib == "pthread" || lib == "c" || lib == "dl" || lib == "rt") continue;

        auto try_open = [](const std::string& path) -> bool {
            return ::dlopen(path.c_str(), RTLD_NOW | RTLD_GLOBAL) != nullptr;
        };

        bool loaded = false;
        if (lib.find('/') != std::string::npos) {
            loaded = try_open(lib);
        } else {
            for (const auto& d : search_dirs) {
                if (try_open(d + "/lib" + lib + ".so")) { loaded = true; break; }
            }
            if (!loaded) {
                if (try_open("lib" + lib + ".so")) loaded = true;
            }
            if (!loaded) {
                // Probe common versioned sonames (.so.1, .so.3, .so.0, .so.2)
                for (const char* suffix : {".so.1", ".so.3", ".so.0", ".so.2", ".so.5", ".so.6"}) {
                    if (try_open("lib" + lib + suffix)) { loaded = true; break; }
                }
            }
        }
        if (!loaded) {
            const char* dlerr = ::dlerror();
            err_out = "Failed loading external shared library '-l" + lib + "' for JIT: " +
                      (dlerr ? dlerr : "not found");
            return false;
        }
    }
    return true;
}

}  // namespace

LinkResult TelosLlvmBackend::link_executable(const std::string& obj_path,
                                             const std::string& exe_path,
                                             const LinkOptions& link_opts) {
    return link_objects_to_executable({obj_path}, exe_path, link_opts);
}

LinkResult TelosLlvmBackend::link_objects_to_executable(const std::vector<std::string>& obj_paths,
                                                        const std::string& exe_path,
                                                        const LinkOptions& link_opts) {
    if (obj_paths.empty()) {
        return LinkResult{false, "At least one object path is required"};
    }
    for (const auto& obj : obj_paths) {
        if (auto err = validate_link_path(obj, "Object path"); err.has_value()) {
            return LinkResult{false, std::move(*err)};
        }
    }
    if (auto err = validate_link_path(exe_path, "Executable path"); err.has_value()) {
        return LinkResult{false, std::move(*err)};
    }

    std::vector<std::string> args;
    args.reserve(obj_paths.size() + 12);
    args.push_back("cc");
    for (const auto& obj : obj_paths) {
        args.push_back(obj);
    }
    std::string link_err;
    if (!append_link_options_args(link_opts, args, link_err)) {
        return LinkResult{false, std::move(link_err)};
    }
    args.push_back("-pthread");
    args.push_back("-o");
    args.push_back(exe_path);
    return run_linker_tool("cc", args);
}

LinkResult TelosLlvmBackend::link_objects_to_shared_lib(const std::vector<std::string>& obj_paths,
                                                        const std::string& shared_lib_path,
                                                        const LinkOptions& link_opts) {
    if (obj_paths.empty()) {
        return LinkResult{false, "At least one object path is required"};
    }
    for (const auto& obj : obj_paths) {
        if (auto err = validate_link_path(obj, "Object path"); err.has_value()) {
            return LinkResult{false, std::move(*err)};
        }
    }
    if (auto err = validate_link_path(shared_lib_path, "Shared library path"); err.has_value()) {
        return LinkResult{false, std::move(*err)};
    }

    std::vector<std::string> args;
    args.reserve(obj_paths.size() + 14);
    args.push_back("cc");
    args.push_back("-shared");
    for (const auto& obj : obj_paths) {
        args.push_back(obj);
    }
    std::string link_err;
    if (!append_link_options_args(link_opts, args, link_err)) {
        return LinkResult{false, std::move(link_err)};
    }
    args.push_back("-pthread");
    args.push_back("-o");
    args.push_back(shared_lib_path);
    return run_linker_tool("cc", args);
}

LinkResult TelosLlvmBackend::link_objects_to_static_lib(const std::vector<std::string>& obj_paths,
                                                        const std::string& lib_path) {
    if (obj_paths.empty()) {
        return LinkResult{false, "At least one object path is required"};
    }
    for (const auto& obj : obj_paths) {
        if (auto err = validate_link_path(obj, "Object path"); err.has_value()) {
            return LinkResult{false, std::move(*err)};
        }
    }
    if (auto err = validate_link_path(lib_path, "Static library path"); err.has_value()) {
        return LinkResult{false, std::move(*err)};
    }

    // Remove stale archive if present so removed objects never linger inside lib_path
    std::error_code rm_ec;
    std::filesystem::remove(lib_path, rm_ec);
    std::error_code exists_ec;
    const bool still_exists = std::filesystem::exists(lib_path, exists_ec);
    if (exists_ec) {
        return LinkResult{
            false, "Failed checking static library path '" + lib_path + "': " + exists_ec.message()};
    }
    if (rm_ec && still_exists) {
        return LinkResult{
            false, "Failed to remove stale static library '" + lib_path + "': " + rm_ec.message()};
    }

    std::vector<std::string> args;
    args.reserve(obj_paths.size() + 3);
    args.push_back("ar");
    args.push_back("rcs");
    args.push_back(lib_path);
    for (const auto& obj : obj_paths) {
        args.push_back(obj);
    }
    return run_linker_tool("ar", args);
}

JitRunResult TelosLlvmBackend::run_jit(const VerifiedTelosModule& verified,
                                       std::string_view entry_fn,
                                       const CodegenOptions& opts) {
    init_llvm_targets_once();

    const FuncDecl* target_fn = nullptr;
    for (const auto& fn : verified.module().functions) {
        if (fn.name == entry_fn) {
            target_fn = &fn;
            if (fn.export_c || fn.name == "main") {
                break;
            }
        }
    }
    if (target_fn == nullptr) {
        return JitRunResult{
            false, 0, "JIT entry function '" + std::string(entry_fn) + "' not found in module"};
    }
    if (!target_fn->params.empty()) {
        return JitRunResult{
            false,
            0,
            "JIT entry function '" + std::string(entry_fn) + "' expects " +
                std::to_string(target_fn->params.size()) +
                " parameters (v0.1 run_jit supports zero-arg functions only)"};
    }
    switch (target_fn->ret_type.kind) {
        case TypeKind::Void:
        case TypeKind::Bool:
        case TypeKind::I32:
        case TypeKind::I64:
        case TypeKind::U8:
        case TypeKind::U32:
        case TypeKind::U64:
            break;
        default:
            return JitRunResult{
                false,
                0,
                "JIT entry function '" + std::string(entry_fn) + "' has unsupported return type '" +
                    std::string(type_to_string(target_fn->ret_type)) + "'"};
    }

    if (!opts.target_triple.empty()) {
        const llvm::Triple requested(opts.target_triple);
        const llvm::Triple host(llvm::sys::getDefaultTargetTriple());
        if (requested.getArch() != host.getArch()) {
            return JitRunResult{
                false,
                0,
                "Cannot JIT-execute non-host target architecture '" + opts.target_triple + "'"};
        }
    }

    if (!opts.jit_link_opts.empty()) {
        std::string dl_err;
        if (!load_jit_external_libs(opts.jit_link_opts, dl_err)) {
            return JitRunResult{false, 0, std::move(dl_err)};
        }
    }

    auto jit_expected = llvm::orc::LLJITBuilder().create();
    if (!jit_expected) {
        return JitRunResult{false, 0, "Failed to initialize ORC LLJIT: " +
                                          llvm::toString(jit_expected.takeError())};
    }
    auto jit = std::move(*jit_expected);

    auto gen_expected = llvm::orc::DynamicLibrarySearchGenerator::GetForCurrentProcess(
        jit->getDataLayout().getGlobalPrefix());
    if (!gen_expected) {
        return JitRunResult{false, 0, "Failed to attach host process symbols to ORC JIT: " +
                                          llvm::toString(gen_expected.takeError())};
    }
    jit->getMainJITDylib().addGenerator(std::move(*gen_expected));

    const std::string jit_triple = jit->getTargetTriple().str();
    TargetSetup ts = create_target_machine(opts, jit_triple);
    if (!ts.ok) {
        return JitRunResult{false, 0, std::move(ts.error)};
    }

    auto ts_ctx = std::make_unique<llvm::LLVMContext>();
    ModuleLowerer::LowerResult lowered;
    {
        ModuleLowerer lowerer(verified,
                              *ts_ctx,
                              jit_triple,
                              ts.cpu,
                              jit->getDataLayout(),
                              opts.emit_node_metadata,
                              target_fn->id);
        lowered = lowerer.run();
    }
    if (!lowered.ok) {
        return JitRunResult{false, 0, std::move(lowered.error)};
    }

    std::string opt_err;
    if (!run_optimization_pipeline(*lowered.module, *ts.tm, opts.opt_level, opt_err)) {
        return JitRunResult{false, 0, std::move(opt_err)};
    }

    const auto name_it = lowered.fn_id_to_llvm_name.find(target_fn->id);
    if (name_it == lowered.fn_id_to_llvm_name.end()) {
        return JitRunResult{false, 0, "Failed to resolve lowered LLVM symbol name for entry function"};
    }
    const std::string lookup_name = name_it->second;

    if (auto add_err = jit->addIRModule(
            llvm::orc::ThreadSafeModule(std::move(lowered.module), std::move(ts_ctx)))) {
        return JitRunResult{false, 0, "Failed to add IR module to ORC JIT: " +
                                          llvm::toString(std::move(add_err))};
    }

    auto sym_expected = jit->lookup(lookup_name);
    if (!sym_expected) {
        return JitRunResult{false, 0, "Failed to look up JIT symbol '" + lookup_name + "': " +
                                          llvm::toString(sym_expected.takeError())};
    }

    const llvm::orc::ExecutorAddr addr = *sym_expected;
    int64_t exit_val = 0;
    std::string invoke_err;
    if (!invoke_jit_entry_addr(addr, target_fn->ret_type.kind, exit_val, invoke_err)) {
        return JitRunResult{false, 0, std::move(invoke_err)};
    }

    std::fflush(stdout);
    return JitRunResult{true, exit_val, {}};
}

JitRunResult TelosLlvmBackend::run_workspace_jit(const VerifiedWorkspace& ws,
                                                 std::string_view entry_module,
                                                 std::string_view entry_fn,
                                                 const CodegenOptions& opts) {
    init_llvm_targets_once();

    const VerifiedTelosModule* entry_vm = ws.find_module(entry_module);
    if (entry_vm == nullptr) {
        return JitRunResult{false, 0,
                            "Workspace JIT entry module '" + std::string(entry_module) +
                                "' not found in verified workspace"};
    }

    const FuncDecl* target_fn = nullptr;
    for (const auto& fn : entry_vm->module().functions) {
        if (fn.name == entry_fn || fn.id == entry_fn) {
            target_fn = &fn;
            if (fn.export_c || fn.name == "main") {
                break;
            }
        }
    }
    if (target_fn == nullptr) {
        return JitRunResult{false, 0,
                            "Workspace JIT entry function '" + std::string(entry_fn) +
                                "' not found in module '" + std::string(entry_module) + "'"};
    }
    if (!target_fn->params.empty()) {
        return JitRunResult{false, 0,
                            "Workspace JIT entry function '" + std::string(entry_fn) +
                                "' expects " + std::to_string(target_fn->params.size()) +
                                " parameters (run_workspace_jit supports zero-arg functions only)"};
    }
    switch (target_fn->ret_type.kind) {
        case TypeKind::Void:
        case TypeKind::Bool:
        case TypeKind::I32:
        case TypeKind::I64:
        case TypeKind::U8:
        case TypeKind::U32:
        case TypeKind::U64:
            break;
        default:
            return JitRunResult{
                false,
                0,
                "Workspace JIT entry function '" + std::string(entry_fn) +
                    "' has unsupported return type '" +
                    std::string(type_to_string(target_fn->ret_type)) + "'"};
    }

    if (!opts.target_triple.empty()) {
        const llvm::Triple requested(opts.target_triple);
        const llvm::Triple host(llvm::sys::getDefaultTargetTriple());
        if (requested.getArch() != host.getArch()) {
            return JitRunResult{
                false,
                0,
                "Cannot JIT-execute non-host target architecture '" + opts.target_triple + "'"};
        }
    }

    if (!opts.jit_link_opts.empty()) {
        std::string dl_err;
        if (!load_jit_external_libs(opts.jit_link_opts, dl_err)) {
            return JitRunResult{false, 0, std::move(dl_err)};
        }
    }

    auto jit_expected = llvm::orc::LLJITBuilder().create();
    if (!jit_expected) {
        return JitRunResult{false, 0,
                            "Failed to initialize ORC LLJIT: " +
                                llvm::toString(jit_expected.takeError())};
    }
    auto jit = std::move(*jit_expected);

    auto gen_expected = llvm::orc::DynamicLibrarySearchGenerator::GetForCurrentProcess(
        jit->getDataLayout().getGlobalPrefix());
    if (!gen_expected) {
        return JitRunResult{false, 0,
                            "Failed to attach host process symbols to ORC JIT: " +
                                llvm::toString(gen_expected.takeError())};
    }
    jit->getMainJITDylib().addGenerator(std::move(*gen_expected));

    const std::string jit_triple = jit->getTargetTriple().str();
    TargetSetup ts = create_target_machine(opts, jit_triple);
    if (!ts.ok) {
        return JitRunResult{false, 0, std::move(ts.error)};
    }

    const auto all_hints = build_workspace_proof_hints(ws);
    std::string lookup_name;

    for (const auto& vm : ws.ordered_modules()) {
        const auto imp_it = ws.import_tables().find(vm.module().module_name);
        const ImportedSymbolTable* imports =
            (imp_it == ws.import_tables().end()) ? nullptr : &imp_it->second;
        const bool is_entry_mod = (&vm == entry_vm);
        const std::optional<std::string_view> force_ext =
            is_entry_mod ? std::optional<std::string_view>(target_fn->id) : std::nullopt;

        auto ts_ctx = std::make_unique<llvm::LLVMContext>();
        ModuleLowerer::LowerResult lowered;
        {
            ModuleLowerer lowerer(vm,
                                  *ts_ctx,
                                  jit_triple,
                                  ts.cpu,
                                  jit->getDataLayout(),
                                  opts.emit_node_metadata,
                                  force_ext,
                                  {},
                                  imports,
                                  &all_hints,
                                  /*multimodule_mode=*/true);
            lowered = lowerer.run();
        }
        if (!lowered.ok) {
            return JitRunResult{false, 0,
                                "Failed lowering workspace module '" + vm.module().module_name +
                                    "': " + lowered.error};
        }

        std::string opt_err;
        if (!run_optimization_pipeline(*lowered.module, *ts.tm, opts.opt_level, opt_err)) {
            return JitRunResult{false, 0, std::move(opt_err)};
        }

        if (is_entry_mod) {
            const auto name_it = lowered.fn_id_to_llvm_name.find(target_fn->id);
            if (name_it == lowered.fn_id_to_llvm_name.end()) {
                return JitRunResult{
                    false, 0,
                    "Failed to resolve lowered LLVM symbol name for workspace entry function"};
            }
            lookup_name = name_it->second;
        }

        if (auto add_err = jit->addIRModule(
                llvm::orc::ThreadSafeModule(std::move(lowered.module), std::move(ts_ctx)))) {
            return JitRunResult{false, 0,
                                "Failed to add workspace module '" + vm.module().module_name +
                                    "' to ORC JIT: " + llvm::toString(std::move(add_err))};
        }
    }

    auto sym_expected = jit->lookup(lookup_name);
    if (!sym_expected) {
        return JitRunResult{false, 0,
                            "Failed to look up workspace JIT symbol '" + lookup_name + "': " +
                                llvm::toString(sym_expected.takeError())};
    }

    int64_t exit_val = 0;
    std::string invoke_err;
    if (!invoke_jit_entry_addr(*sym_expected, target_fn->ret_type.kind, exit_val, invoke_err)) {
        return JitRunResult{false, 0, std::move(invoke_err)};
    }

    std::fflush(stdout);
    return JitRunResult{true, exit_val, {}};
}

std::string TelosLlvmBackend::emit_c_header(const VerifiedTelosModule& verified) {
    return codegen_detail::emit_c_header_for_module(verified.module());
}

std::string TelosLlvmBackend::emit_workspace_c_header(const VerifiedWorkspace& ws) {
    return codegen_detail::emit_c_header_for_workspace(ws);
}

namespace {

struct ThunkBatchResult {
    bool ok = false;
    std::vector<ConcreteValue> values;
    std::string error;
};

ThunkBatchResult execute_thunks_jit(const VerifiedTelosModule& verified,
                                    const std::vector<ThunkSpec>& thunks,
                                    const CodegenOptions& opts) {
    ThunkBatchResult out;
    if (thunks.empty()) {
        out.ok = true;
        return out;
    }

    init_llvm_targets_once();

    if (!opts.target_triple.empty()) {
        const llvm::Triple requested(opts.target_triple);
        const llvm::Triple host(llvm::sys::getDefaultTargetTriple());
        if (requested.getArch() != host.getArch()) {
            out.error = "Cannot JIT-execute non-host target architecture '" + opts.target_triple + "'";
            return out;
        }
    }

    std::unordered_map<std::string, const FuncDecl*> fn_by_id;
    fn_by_id.reserve(verified.module().functions.size());
    for (const auto& fn : verified.module().functions) {
        fn_by_id.emplace(fn.id, &fn);
    }

    auto jit_expected = llvm::orc::LLJITBuilder().create();
    if (!jit_expected) {
        out.error =
            "Failed to initialize ORC LLJIT: " + llvm::toString(jit_expected.takeError());
        return out;
    }
    auto jit = std::move(*jit_expected);

    auto gen_expected = llvm::orc::DynamicLibrarySearchGenerator::GetForCurrentProcess(
        jit->getDataLayout().getGlobalPrefix());
    if (!gen_expected) {
        out.error = "Failed to attach host process symbols to ORC JIT: " +
                    llvm::toString(gen_expected.takeError());
        return out;
    }
    jit->getMainJITDylib().addGenerator(std::move(*gen_expected));

    const std::string jit_triple = jit->getTargetTriple().str();
    TargetSetup ts = create_target_machine(opts, jit_triple);
    if (!ts.ok) {
        out.error = std::move(ts.error);
        return out;
    }

    auto ts_ctx = std::make_unique<llvm::LLVMContext>();
    ModuleLowerer::LowerResult lowered;
    {
        ModuleLowerer lowerer(verified,
                              *ts_ctx,
                              jit_triple,
                              ts.cpu,
                              jit->getDataLayout(),
                              opts.emit_node_metadata,
                              std::nullopt,
                              std::span<const ThunkSpec>(thunks));
        lowered = lowerer.run();
    }
    if (!lowered.ok) {
        out.error = std::move(lowered.error);
        return out;
    }

    std::string opt_err;
    if (!run_optimization_pipeline(*lowered.module, *ts.tm, opts.opt_level, opt_err)) {
        out.error = std::move(opt_err);
        return out;
    }

    if (auto add_err = jit->addIRModule(
            llvm::orc::ThreadSafeModule(std::move(lowered.module), std::move(ts_ctx)))) {
        out.error =
            "Failed to add IR module to ORC JIT: " + llvm::toString(std::move(add_err));
        return out;
    }

    out.values.reserve(thunks.size());
    for (const auto& thunk : thunks) {
        const auto fn_it = fn_by_id.find(thunk.target_fn_id);
        if (fn_it == fn_by_id.end()) {
            out.error = "Unknown target function '" + thunk.target_fn_id + "' during JIT thunk lookup";
            return out;
        }
        const FuncDecl& target_fn = *fn_it->second;

        auto sym_expected = jit->lookup(thunk.thunk_name);
        if (!sym_expected) {
            out.error = "Failed to look up JIT test thunk '" + thunk.thunk_name + "': " +
                        llvm::toString(sym_expected.takeError());
            return out;
        }

        const llvm::orc::ExecutorAddr addr = *sym_expected;
        ConcreteValue val;
        std::string invoke_err;
        if (!invoke_jit_thunk_addr(addr, target_fn.ret_type.kind, val, invoke_err)) {
            out.error = std::move(invoke_err);
            return out;
        }
        out.values.push_back(std::move(val));
    }

    std::fflush(stdout);
    out.ok = true;
    return out;
}

}  // namespace

TestSuiteRunResult TelosLlvmBackend::run_tests_jit(const VerifiedTelosModule& verified,
                                                   const CodegenOptions& opts) {
    TestSuiteRunResult res;
    const TelosModule& mod = verified.module();
    res.coverage = TelosTestEngine::audit_and_measure_coverage(mod, /*require_path_complete=*/false).coverage;

    if (mod.tests.empty()) {
        res.ok = true;
        return res;
    }

    std::unordered_map<std::string, const FuncDecl*> fn_by_id;
    fn_by_id.reserve(mod.functions.size());
    for (const auto& fn : mod.functions) {
        fn_by_id.emplace(fn.id, &fn);
    }

    std::vector<ThunkSpec> thunks;
    thunks.reserve(mod.tests.size());
    for (size_t i = 0; i < mod.tests.size(); ++i) {
        const auto& t = mod.tests[i];
        thunks.push_back(ThunkSpec{
            "__telos_test_thunk_" + std::to_string(i),
            t.target_fn_id,
            t.args,
        });
    }

    const ThunkBatchResult batch = execute_thunks_jit(verified, thunks, opts);
    if (!batch.ok) {
        res.ok = false;
        res.error = batch.error;
        return res;
    }

    res.results.reserve(mod.tests.size());
    for (size_t i = 0; i < mod.tests.size(); ++i) {
        const TestDecl& test = mod.tests[i];
        const ConcreteValue& actual = batch.values[i];

        TestCaseResult tc;
        tc.test_id = test.id;
        tc.target_fn_id = test.target_fn_id;
        tc.actual_str = format_concrete_value(actual);

        const auto fn_it = fn_by_id.find(test.target_fn_id);
        if (fn_it == fn_by_id.end()) {
            tc.passed = false;
            tc.error = "Unknown target function '" + test.target_fn_id + "'";
        } else {
            const FuncDecl& target_fn = *fn_it->second;
            if (target_fn.ret_type.kind == TypeKind::Void) {
                tc.expected_str = "void";
                tc.passed = !test.expected_ret.has_value();
                if (!tc.passed) {
                    tc.error = "Void function test unexpectedly specified expected_ret";
                }
            } else if (!test.expected_ret.has_value()) {
                tc.expected_str = "<missing>";
                tc.passed = false;
                tc.error = "Missing expected_ret for non-void function";
            } else {
                const auto expected = eval_test_literal_concrete(*test.expected_ret, target_fn.ret_type);
                if (!expected.has_value()) {
                    tc.expected_str = "<invalid>";
                    tc.passed = false;
                    tc.error = "Invalid expected_ret literal";
                } else {
                    tc.expected_str = format_concrete_value(*expected);
                    tc.passed = concrete_values_equal(actual, *expected);
                    if (!tc.passed) {
                        tc.error = "Expected " + tc.expected_str + ", got " + tc.actual_str;
                    }
                }
            }
        }

        if (tc.passed) {
            ++res.passed_tests;
        } else {
            ++res.failed_tests;
        }
        res.results.push_back(std::move(tc));
    }

    res.ok = (res.failed_tests == 0);
    return res;
}

TestSuiteRunResult TelosLlvmBackend::run_workspace_tests_jit(const VerifiedWorkspace& ws,
                                                             const CodegenOptions& opts) {
    TestSuiteRunResult res;

    // 1. Aggregate path coverage across all modules in topological order.
    for (const auto& vm : ws.ordered_modules()) {
        const auto imp_it = ws.import_tables().find(vm.module().module_name);
        const ImportedSymbolTable* imports =
            (imp_it == ws.import_tables().end()) ? nullptr : &imp_it->second;
        const PathCoverageReport mcov =
            TelosTestEngine::audit_and_measure_coverage(
                vm.module(), /*require_path_complete=*/false, 5000, imports)
                .coverage;
        res.coverage.total_feasible_paths += mcov.total_feasible_paths;
        res.coverage.covered_paths += mcov.covered_paths;
        res.coverage.truncated = res.coverage.truncated || mcov.truncated;
        res.coverage.paths.insert(
            res.coverage.paths.end(), mcov.paths.begin(), mcov.paths.end());
        res.coverage.uncovered_paths.insert(res.coverage.uncovered_paths.end(),
                                            mcov.uncovered_paths.begin(),
                                            mcov.uncovered_paths.end());
    }
    res.coverage.coverage_pct =
        (res.coverage.total_feasible_paths == 0)
            ? 100.0
            : (100.0 * static_cast<double>(res.coverage.covered_paths) /
               static_cast<double>(res.coverage.total_feasible_paths));

    struct WsTestRecord {
        const TestDecl* test = nullptr;
        std::string thunk_name;
        TelosType ret_type{TypeKind::Void};
        bool target_found = false;
    };

    const auto& ordered = ws.ordered_modules();
    std::vector<std::vector<ThunkSpec>> per_mod_thunks(ordered.size());
    std::vector<WsTestRecord> flat_tests;

    for (size_t m_idx = 0; m_idx < ordered.size(); ++m_idx) {
        const TelosModule& mod = ordered[m_idx].module();
        if (mod.tests.empty()) {
            continue;
        }
        const auto imp_it = ws.import_tables().find(mod.module_name);
        const ImportedSymbolTable* imports =
            (imp_it == ws.import_tables().end()) ? nullptr : &imp_it->second;

        std::unordered_map<std::string, const FuncDecl*> fn_by_id;
        fn_by_id.reserve(mod.functions.size());
        for (const auto& fn : mod.functions) {
            fn_by_id.emplace(fn.id, &fn);
        }

        per_mod_thunks[m_idx].reserve(mod.tests.size());
        for (size_t t_idx = 0; t_idx < mod.tests.size(); ++t_idx) {
            const TestDecl& t = mod.tests[t_idx];
            const std::string thunk_name =
                "__telos_ws_test_thunk_" + std::to_string(m_idx) + "_" + std::to_string(t_idx);

            WsTestRecord rec;
            rec.test = &t;
            rec.thunk_name = thunk_name;
            if (const auto fit = fn_by_id.find(t.target_fn_id); fit != fn_by_id.end()) {
                rec.ret_type = fit->second->ret_type;
                rec.target_found = true;
            } else if (imports != nullptr) {
                if (const ImportedFuncView* imp_fn = imports->find_func(t.target_fn_id);
                    imp_fn != nullptr) {
                    rec.ret_type = imp_fn->ret_type;
                    rec.target_found = true;
                }
            }
            if (!rec.target_found) {
                res.ok = false;
                res.error = "Unknown target function '" + t.target_fn_id + "' in module '" +
                            mod.module_name + "' for test '" + t.id + "'";
                return res;
            }

            per_mod_thunks[m_idx].push_back(ThunkSpec{thunk_name, t.target_fn_id, t.args});
            flat_tests.push_back(std::move(rec));
        }
    }

    if (flat_tests.empty()) {
        res.ok = true;
        return res;
    }

    init_llvm_targets_once();
    if (!opts.target_triple.empty()) {
        const llvm::Triple requested(opts.target_triple);
        const llvm::Triple host(llvm::sys::getDefaultTargetTriple());
        if (requested.getArch() != host.getArch()) {
            res.ok = false;
            res.error =
                "Cannot JIT-execute non-host target architecture '" + opts.target_triple + "'";
            return res;
        }
    }

    auto jit_expected = llvm::orc::LLJITBuilder().create();
    if (!jit_expected) {
        res.ok = false;
        res.error =
            "Failed to initialize ORC LLJIT: " + llvm::toString(jit_expected.takeError());
        return res;
    }
    auto jit = std::move(*jit_expected);

    auto gen_expected = llvm::orc::DynamicLibrarySearchGenerator::GetForCurrentProcess(
        jit->getDataLayout().getGlobalPrefix());
    if (!gen_expected) {
        res.ok = false;
        res.error = "Failed to attach host process symbols to ORC JIT: " +
                    llvm::toString(gen_expected.takeError());
        return res;
    }
    jit->getMainJITDylib().addGenerator(std::move(*gen_expected));

    const std::string jit_triple = jit->getTargetTriple().str();
    TargetSetup ts = create_target_machine(opts, jit_triple);
    if (!ts.ok) {
        res.ok = false;
        res.error = std::move(ts.error);
        return res;
    }

    const auto all_hints = build_workspace_proof_hints(ws);

    for (size_t m_idx = 0; m_idx < ordered.size(); ++m_idx) {
        const auto& vm = ordered[m_idx];
        const auto imp_it = ws.import_tables().find(vm.module().module_name);
        const ImportedSymbolTable* imports =
            (imp_it == ws.import_tables().end()) ? nullptr : &imp_it->second;

        auto ts_ctx = std::make_unique<llvm::LLVMContext>();
        ModuleLowerer::LowerResult lowered;
        {
            ModuleLowerer lowerer(vm,
                                  *ts_ctx,
                                  jit_triple,
                                  ts.cpu,
                                  jit->getDataLayout(),
                                  opts.emit_node_metadata,
                                  std::nullopt,
                                  std::span<const ThunkSpec>(per_mod_thunks[m_idx]),
                                  imports,
                                  &all_hints,
                                  /*multimodule_mode=*/true);
            lowered = lowerer.run();
        }
        if (!lowered.ok) {
            res.ok = false;
            res.error = "Failed lowering workspace module '" + vm.module().module_name +
                        "': " + lowered.error;
            return res;
        }

        std::string opt_err;
        if (!run_optimization_pipeline(*lowered.module, *ts.tm, opts.opt_level, opt_err)) {
            res.ok = false;
            res.error = std::move(opt_err);
            return res;
        }

        if (auto add_err = jit->addIRModule(
                llvm::orc::ThreadSafeModule(std::move(lowered.module), std::move(ts_ctx)))) {
            res.ok = false;
            res.error = "Failed to add workspace module '" + vm.module().module_name +
                        "' to ORC JIT: " + llvm::toString(std::move(add_err));
            return res;
        }
    }

    res.results.reserve(flat_tests.size());
    for (const auto& rec : flat_tests) {
        auto sym_expected = jit->lookup(rec.thunk_name);
        if (!sym_expected) {
            res.ok = false;
            res.error = "Failed to look up workspace JIT test thunk '" + rec.thunk_name + "': " +
                        llvm::toString(sym_expected.takeError());
            return res;
        }

        ConcreteValue actual;
        std::string invoke_err;
        if (!invoke_jit_thunk_addr(*sym_expected, rec.ret_type.kind, actual, invoke_err)) {
            res.ok = false;
            res.error = std::move(invoke_err);
            return res;
        }

        const TestDecl& test = *rec.test;
        TestCaseResult tc;
        tc.test_id = test.id;
        tc.target_fn_id = test.target_fn_id;
        tc.actual_str = format_concrete_value(actual);

        if (rec.ret_type.kind == TypeKind::Void) {
            tc.expected_str = "void";
            tc.passed = !test.expected_ret.has_value();
            if (!tc.passed) {
                tc.error = "Void function test unexpectedly specified expected_ret";
            }
        } else if (!test.expected_ret.has_value()) {
            tc.expected_str = "<missing>";
            tc.passed = false;
            tc.error = "Missing expected_ret for non-void function";
        } else {
            const auto expected = eval_test_literal_concrete(*test.expected_ret, rec.ret_type);
            if (!expected.has_value()) {
                tc.expected_str = "<invalid>";
                tc.passed = false;
                tc.error = "Invalid expected_ret literal";
            } else {
                tc.expected_str = format_concrete_value(*expected);
                tc.passed = concrete_values_equal(actual, *expected);
                if (!tc.passed) {
                    tc.error = "Expected " + tc.expected_str + ", got " + tc.actual_str;
                }
            }
        }

        if (tc.passed) {
            ++res.passed_tests;
        } else {
            ++res.failed_tests;
        }
        res.results.push_back(std::move(tc));
    }

    std::fflush(stdout);
    res.ok = (res.failed_tests == 0);
    return res;
}

TestSynthesisResult TelosLlvmBackend::synthesize_tests_jit(const VerifiedTelosModule& verified,
                                                           std::string_view fn_filter,
                                                           const CodegenOptions& opts) {
    TestSynthesisResult res;
    const TelosModule& mod = verified.module();
    res.before_coverage =
        TelosTestEngine::audit_and_measure_coverage(mod, /*require_path_complete=*/false).coverage;

    const std::vector<CandidateTestInput> candidates =
        TelosTestEngine::synthesize_missing_inputs(mod, fn_filter);
    if (candidates.empty()) {
        res.after_coverage = res.before_coverage;
        res.ok = true;
        return res;
    }

    std::vector<ThunkSpec> thunks;
    thunks.reserve(candidates.size());
    for (size_t i = 0; i < candidates.size(); ++i) {
        thunks.push_back(ThunkSpec{
            "__telos_test_thunk_" + std::to_string(i),
            candidates[i].target_fn_id,
            candidates[i].args,
        });
    }

    const ThunkBatchResult batch = execute_thunks_jit(verified, thunks, opts);
    if (!batch.ok) {
        res.ok = false;
        res.error = batch.error;
        return res;
    }

    res.synthesized_tests.reserve(candidates.size());
    for (size_t i = 0; i < candidates.size(); ++i) {
        const auto& cand = candidates[i];
        const ConcreteValue& observed = batch.values[i];

        std::optional<Expr> observed_expr;
        switch (observed.kind) {
            case TypeKind::Void:
                observed_expr = std::nullopt;
                break;
            case TypeKind::Bool:
                observed_expr = Expr::make_bool(observed.bool_val);
                break;
            case TypeKind::I32:
                observed_expr = Expr::make_i32(observed.i32_val);
                break;
            case TypeKind::I64:
                observed_expr = Expr::make_i64(observed.i64_val);
                break;
            case TypeKind::U8:
                observed_expr = Expr::make_i32(static_cast<int32_t>(observed.u8_val));
                break;
            case TypeKind::U32:
                observed_expr = Expr::make_u32(observed.u32_val);
                break;
            case TypeKind::U64:
                observed_expr = Expr::make_u64(observed.u64_val);
                break;
            case TypeKind::F32:
                observed_expr = Expr::make_f32(observed.f32_val);
                break;
            case TypeKind::F64:
                observed_expr = Expr::make_f64(observed.f64_val);
                break;
            case TypeKind::StrZ:
                if (observed.str_is_null) {
                    res.ok = false;
                    res.error = "JIT thunk returned null pointer for StrZ function '" +
                                cand.target_fn_id + "' while synthesizing test '" +
                                cand.suggested_id + "'";
                    return res;
                }
                observed_expr = Expr::make_str_z(observed.str_val);
                break;
            default:
                res.ok = false;
                res.error = "Unsupported return type while synthesizing test '" +
                            cand.suggested_id + "'";
                return res;
        }

        if (!TelosTestEngine::check_ensures_for_concrete_io(
                mod, cand.target_fn_id, cand.args, observed_expr)) {
            res.ok = false;
            res.error = "Synthesized test '" + cand.suggested_id +
                        "' observed JIT output that disagrees with ensures contract of '" +
                        cand.target_fn_id + "'";
            return res;
        }

        res.synthesized_tests.push_back(TestDecl{
            cand.suggested_id,
            cand.target_fn_id,
            cand.args,
            std::move(observed_expr),
            /*synthesized=*/true,
        });
    }

    TelosModule augmented = mod;
    for (const auto& st : res.synthesized_tests) {
        augmented.tests.push_back(st);
    }
    res.after_coverage =
        TelosTestEngine::audit_and_measure_coverage(augmented, /*require_path_complete=*/false)
            .coverage;
    res.ok = true;
    return res;
}

MutationAuditReport TelosLlvmBackend::audit_mutations_jit(const VerifiedTelosModule& verified,
                                                          const MutationAuditOptions& opts,
                                                          const CodegenOptions& cg_opts) {
    StaticMutationStageResult stage_a = TelosMutator::analyze_static(verified.module(), opts);
    MutationAuditReport report = std::move(stage_a.partial_report);
    const bool static_ok = report.ok;

    std::unordered_map<std::string, const FuncDecl*> fn_by_id;
    fn_by_id.reserve(verified.module().functions.size());
    for (const auto& fn : verified.module().functions) {
        fn_by_id.emplace(fn.id, &fn);
    }

    auto push_jit_error = [&](const std::string& json_path, const std::string& message,
                              const std::string& actual) {
        dendron::synth::RepairDiagnostic diag;
        diag.stage = dendron::synth::SynthStage::FormalProof;
        diag.error_code = dendron::ErrorCode::DomainValidationFailed;
        diag.code = "JitExecutionError";
        diag.json_path = json_path;
        diag.message = message;
        diag.expected = "successful JIT mutant execution";
        diag.actual = actual;
        report.diagnostics.push_back(std::move(diag));
    };

    std::vector<ThunkSpec> orig_thunks;
    std::vector<size_t> orig_thunk_rec_indices;
    std::vector<bool> rec_impure_skipped;
    bool jit_infra_error = false;

    for (const auto& candidate : stage_a.contract_survivors) {
        if (!candidate.verified_mutant.has_value()) {
            continue;
        }
        const VerifiedTelosModule& mutant_verified = *candidate.verified_mutant;

        const auto fn_it = fn_by_id.find(candidate.function_id);
        const FuncDecl* target_fn = (fn_it != fn_by_id.end()) ? fn_it->second : nullptr;

        // Guard impure (Io/Ffi/Thread/Lock) functions: never execute mutated bodies with host
        // I/O, FFI, thread-spawning, or lock side effects in-process via LLJIT.
        const bool is_impure =
            target_fn != nullptr &&
            ((target_fn->effects &
              (EffectBits::Io | EffectBits::Ffi | EffectBits::Thread | EffectBits::Lock)) != 0u);
        if (is_impure) {
            ++report.survived_ambiguities;
            SpecAmbiguityRecord rec;
            rec.mutant_id = candidate.mutant_id;
            rec.function_id = candidate.function_id;
            rec.json_path = candidate.json_path;
            rec.operator_name = candidate.operator_name;
            rec.original_sexpr = candidate.original_sexpr;
            rec.mutated_sexpr = candidate.mutated_sexpr;
            rec.distinguishing_args_json = candidate.distinguishing_args_json;
            report.spec_ambiguities.push_back(std::move(rec));
            rec_impure_skipped.push_back(true);
            continue;
        }

        // Collect all targeting tests and batch test thunks + optional witness thunk into ONE
        // single-pass LLJIT invocation per mutant (no redundant module-wide coverage audit).
        std::vector<const TestDecl*> target_tests;
        for (const auto& t : mutant_verified.module().tests) {
            if (t.target_fn_id == candidate.function_id) {
                target_tests.push_back(&t);
            }
        }

        std::vector<ThunkSpec> mut_thunks;
        mut_thunks.reserve(target_tests.size() + (candidate.has_distinguishing_witness ? 1u : 0u));
        for (size_t k = 0; k < target_tests.size(); ++k) {
            mut_thunks.push_back(ThunkSpec{
                "__telos_mut_test_" + std::to_string(k),
                candidate.function_id,
                target_tests[k]->args,
            });
        }
        if (candidate.has_distinguishing_witness) {
            mut_thunks.push_back(ThunkSpec{
                "__telos_mut_witness",
                candidate.function_id,
                candidate.distinguishing_args,
            });
        }

        ThunkBatchResult mut_batch;
        if (!mut_thunks.empty()) {
            mut_batch = execute_thunks_jit(mutant_verified, mut_thunks, cg_opts);
            if (!mut_batch.ok || mut_batch.values.size() != mut_thunks.size()) {
                jit_infra_error = true;
                push_jit_error(
                    candidate.json_path,
                    "Failed to execute JIT thunks on mutant '" + candidate.mutant_id +
                        "': " + mut_batch.error,
                    mut_batch.error);
                continue;
            }
        }

        // Check if any targeting test killed the mutant.
        std::string killing_test_id;
        for (size_t k = 0; k < target_tests.size(); ++k) {
            const TestDecl& test = *target_tests[k];
            const ConcreteValue& actual = mut_batch.values[k];
            bool passed = false;
            if (target_fn != nullptr) {
                if (target_fn->ret_type.kind == TypeKind::Void) {
                    passed = !test.expected_ret.has_value();
                } else if (test.expected_ret.has_value()) {
                    const auto expected =
                        eval_test_literal_concrete(*test.expected_ret, target_fn->ret_type);
                    if (expected.has_value()) {
                        passed = concrete_values_equal(actual, *expected);
                    }
                }
            }
            if (!passed) {
                killing_test_id = test.id;
                break;
            }
        }

        if (!killing_test_id.empty()) {
            ++report.killed_by_test;
            ContractWeaknessRecord cw;
            cw.mutant_id = candidate.mutant_id;
            cw.function_id = candidate.function_id;
            cw.json_path = candidate.json_path;
            cw.operator_name = candidate.operator_name;
            cw.original_sexpr = candidate.original_sexpr;
            cw.mutated_sexpr = candidate.mutated_sexpr;
            cw.killed_by_test_id = std::move(killing_test_id);
            report.contract_weaknesses.push_back(std::move(cw));
            continue;
        }

        // Survived both Z3 contracts and test suite -> SpecAmbiguity!
        ++report.survived_ambiguities;
        SpecAmbiguityRecord rec;
        rec.mutant_id = candidate.mutant_id;
        rec.function_id = candidate.function_id;
        rec.json_path = candidate.json_path;
        rec.operator_name = candidate.operator_name;
        rec.original_sexpr = candidate.original_sexpr;
        rec.mutated_sexpr = candidate.mutated_sexpr;
        rec.distinguishing_args_json = candidate.distinguishing_args_json;

        const size_t rec_idx = report.spec_ambiguities.size();
        if (candidate.has_distinguishing_witness) {
            rec.mutant_output = format_concrete_value(mut_batch.values[target_tests.size()]);
            orig_thunks.push_back(ThunkSpec{
                "__telos_mut_orig_witness_" + std::to_string(orig_thunks.size()),
                candidate.function_id,
                candidate.distinguishing_args,
            });
            orig_thunk_rec_indices.push_back(rec_idx);
        }

        report.spec_ambiguities.push_back(std::move(rec));
        rec_impure_skipped.push_back(false);
    }

    if (!orig_thunks.empty()) {
        const ThunkBatchResult orig_batch = execute_thunks_jit(verified, orig_thunks, cg_opts);
        if (!orig_batch.ok || orig_batch.values.size() != orig_thunk_rec_indices.size()) {
            jit_infra_error = true;
            push_jit_error(
                "$",
                "Failed to execute original witness JIT thunks during mutation audit: " +
                    orig_batch.error,
                orig_batch.error);
        } else {
            for (size_t i = 0; i < orig_thunk_rec_indices.size(); ++i) {
                report.spec_ambiguities[orig_thunk_rec_indices[i]].orig_output =
                    format_concrete_value(orig_batch.values[i]);
            }
        }
    }

    for (size_t i = 0; i < report.spec_ambiguities.size(); ++i) {
        const auto& rec = report.spec_ambiguities[i];
        const bool impure_skipped = (i < rec_impure_skipped.size()) && rec_impure_skipped[i];

        dendron::synth::RepairDiagnostic diag;
        diag.stage = dendron::synth::SynthStage::FormalProof;
        diag.error_code = dendron::ErrorCode::DomainValidationFailed;
        diag.code = "SpecAmbiguity";
        diag.json_path = rec.json_path;
        diag.message = "Mutant '" + rec.mutant_id + "' (" + rec.operator_name + ": " +
                       rec.original_sexpr + " -> " + rec.mutated_sexpr +
                       ") survived Z3 contracts";
        if (impure_skipped) {
            diag.message +=
                " (in-process JIT test/witness execution skipped for impure Io/Ffi/Thread/Lock function '" +
                rec.function_id + "')";
        } else {
            diag.message += " and test suite for function '" + rec.function_id + "'";
        }
        if (!rec.distinguishing_args_json.empty()) {
            diag.message += " on input " + rec.distinguishing_args_json;
            if (!rec.orig_output.empty() || !rec.mutant_output.empty()) {
                diag.message +=
                    " (orig=" + rec.orig_output + ", mutant=" + rec.mutant_output + ")";
            }
        }
        diag.expected = "contract or test kills mutant";
        diag.actual = rec.mutated_sexpr;
        diag.witness_json = rec.distinguishing_args_json;
        report.diagnostics.push_back(std::move(diag));
    }

    const size_t non_equiv = report.total_mutants - report.equivalent_mutants;
    report.mutation_score_pct =
        (non_equiv == 0)
            ? 100.0
            : (100.0 * static_cast<double>(report.killed_by_contract + report.killed_by_test) /
               static_cast<double>(non_equiv));
    report.ok =
        static_ok && !jit_infra_error && !(opts.fail_on_ambiguity && report.survived_ambiguities > 0);
    return report;
}

namespace {

bool is_jit_explain_scalar_param(TypeKind k) noexcept {
    switch (k) {
        case TypeKind::Bool:
        case TypeKind::I32:
        case TypeKind::I64:
        case TypeKind::U8:
        case TypeKind::U32:
        case TypeKind::U64:
        case TypeKind::F32:
        case TypeKind::F64:
            return true;
        default:
            return false;
    }
}

bool is_jit_explain_ret_type(TypeKind k) noexcept {
    return k == TypeKind::Void || k == TypeKind::StrZ || is_jit_explain_scalar_param(k);
}

bool is_jit_explain_callable_fn(const FuncDecl& fn) noexcept {
    if ((fn.effects & (EffectBits::Io | EffectBits::Ffi | EffectBits::Thread | EffectBits::Lock)) !=
        0u) {
        return false;
    }
    if (!is_jit_explain_ret_type(fn.ret_type.kind)) {
        return false;
    }
    for (const auto& p : fn.params) {
        if (!is_jit_explain_scalar_param(p.type.kind)) {
            return false;
        }
    }
    return true;
}

std::string sanitize_pin_ident(std::string_view s) {
    std::string out;
    out.reserve(s.size());
    for (char c : s) {
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
            (c >= '0' && c <= '9') || c == '_') {
            out.push_back(c);
        } else {
            out.push_back('_');
        }
    }
    return out;
}

std::string escape_sexpr_str(std::string_view s) {
    std::string out;
    out.reserve(s.size() + 2);
    out.push_back('"');
    for (char c : s) {
        if (c == '"' || c == '\\') {
            out.push_back('\\');
        }
        out.push_back(c);
    }
    out.push_back('"');
    return out;
}

std::optional<Expr> json_val_to_typed_expr(const nlohmann::json& jv, TypeKind kind) {
    switch (kind) {
        case TypeKind::Bool:
            if (jv.is_boolean()) {
                return Expr::make_bool(jv.get<bool>());
            }
            return std::nullopt;
        case TypeKind::I32:
            if (jv.is_number_integer()) {
                return Expr::make_i32(static_cast<int32_t>(jv.get<int64_t>()));
            }
            return std::nullopt;
        case TypeKind::I64:
            if (jv.is_number_integer()) {
                return Expr::make_i64(jv.get<int64_t>());
            }
            return std::nullopt;
        case TypeKind::U8:
            if (jv.is_number_integer()) {
                const int64_t v = jv.get<int64_t>();
                if (v >= 0 && v <= 255) {
                    return Expr::make_i32(static_cast<int32_t>(v));
                }
            }
            return std::nullopt;
        case TypeKind::U32:
            if (jv.is_number_unsigned() ||
                (jv.is_number_integer() && jv.get<int64_t>() >= 0)) {
                return Expr::make_u32(static_cast<uint32_t>(jv.get<uint64_t>()));
            }
            return std::nullopt;
        case TypeKind::U64:
            if (jv.is_number_unsigned() ||
                (jv.is_number_integer() && jv.get<int64_t>() >= 0)) {
                return Expr::make_u64(jv.get<uint64_t>());
            }
            return std::nullopt;
        case TypeKind::F32:
            if (jv.is_number()) {
                return Expr::make_f32(static_cast<float>(jv.get<double>()));
            }
            return std::nullopt;
        case TypeKind::F64:
            if (jv.is_number()) {
                return Expr::make_f64(jv.get<double>());
            }
            return std::nullopt;
        default:
            return std::nullopt;
    }
}

std::optional<Expr> output_str_to_typed_expr(const std::string& s, TypeKind kind) {
    if (s.empty()) {
        return std::nullopt;
    }
    switch (kind) {
        case TypeKind::Bool:
            if (s == "true") {
                return Expr::make_bool(true);
            }
            if (s == "false") {
                return Expr::make_bool(false);
            }
            return std::nullopt;
        case TypeKind::I32: {
            int32_t v = 0;
            const auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
            if (ec == std::errc{} && ptr == s.data() + s.size()) {
                return Expr::make_i32(v);
            }
            return std::nullopt;
        }
        case TypeKind::I64: {
            int64_t v = 0;
            const auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
            if (ec == std::errc{} && ptr == s.data() + s.size()) {
                return Expr::make_i64(v);
            }
            return std::nullopt;
        }
        case TypeKind::U8: {
            uint32_t v = 0;
            const auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
            if (ec == std::errc{} && ptr == s.data() + s.size() && v <= 255u) {
                return Expr::make_i32(static_cast<int32_t>(v));
            }
            return std::nullopt;
        }
        case TypeKind::U32: {
            uint32_t v = 0;
            const auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
            if (ec == std::errc{} && ptr == s.data() + s.size()) {
                return Expr::make_u32(v);
            }
            return std::nullopt;
        }
        case TypeKind::U64: {
            uint64_t v = 0;
            const auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
            if (ec == std::errc{} && ptr == s.data() + s.size()) {
                return Expr::make_u64(v);
            }
            return std::nullopt;
        }
        case TypeKind::F32: {
            float v = 0.0f;
            const auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
            if (ec == std::errc{} && ptr == s.data() + s.size()) {
                return Expr::make_f32(v);
            }
            return std::nullopt;
        }
        case TypeKind::F64: {
            double v = 0.0;
            const auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
            if (ec == std::errc{} && ptr == s.data() + s.size()) {
                return Expr::make_f64(v);
            }
            return std::nullopt;
        }
        case TypeKind::StrZ:
            if (s == "<null>") {
                return std::nullopt;
            }
            return Expr::make_str_z(s);
        default:
            return std::nullopt;
    }
}

SpecAmbiguityQuestion build_ambiguity_question(const SpecAmbiguityRecord& rec,
                                               const FuncDecl* fn) {
    SpecAmbiguityQuestion q;
    q.mutant_id = rec.mutant_id;
    q.json_path = rec.json_path;
    q.operator_name = rec.operator_name;
    q.original_sexpr = rec.original_sexpr;
    q.mutated_sexpr = rec.mutated_sexpr;
    q.distinguishing_args_json = rec.distinguishing_args_json;
    q.current_output = rec.orig_output;
    q.mutant_output = rec.mutant_output;

    std::string inputs_display;
    nlohmann::json parsed_args;
    bool parsed_args_ok = false;
    if (!rec.distinguishing_args_json.empty()) {
        try {
            parsed_args = nlohmann::json::parse(rec.distinguishing_args_json);
            if (parsed_args.is_object()) {
                parsed_args_ok = true;
                if (fn != nullptr) {
                    for (const auto& p : fn->params) {
                        if (parsed_args.contains(p.name)) {
                            if (!inputs_display.empty()) {
                                inputs_display += ", ";
                            }
                            inputs_display += p.name + " = " + parsed_args[p.name].dump();
                        }
                    }
                }
                if (inputs_display.empty()) {
                    for (const auto& [k, v] : parsed_args.items()) {
                        if (!inputs_display.empty()) {
                            inputs_display += ", ";
                        }
                        inputs_display += k + " = " + v.dump();
                    }
                }
            }
        } catch (...) {
            parsed_args_ok = false;
        }
    }

    if (!inputs_display.empty() && !rec.orig_output.empty() && !rec.mutant_output.empty()) {
        q.question_text = "On input " + inputs_display + ", current code returns " +
                          rec.orig_output + ", while a contract-valid mutant (" +
                          rec.original_sexpr + " -> " + rec.mutated_sexpr + ") returns " +
                          rec.mutant_output + ". Both satisfy your ensures. Should " +
                          inputs_display + " return " + rec.orig_output + "?";
    } else if (!inputs_display.empty()) {
        q.question_text = "On input " + inputs_display + ", a contract-valid mutant (" +
                          rec.original_sexpr + " -> " + rec.mutated_sexpr +
                          ") diverges while still satisfying your ensures. Should current behavior on " +
                          inputs_display + " be pinned?";
    } else {
        q.question_text = "A contract-valid mutant (" + rec.operator_name + ": " +
                          rec.original_sexpr + " -> " + rec.mutated_sexpr +
                          ") survived verification and tests. Should your ensures contract or test suite be tightened?";
    }

    // Build ready-to-paste, valid parseable (test ...) S-expr pinning current behavior.
    if (fn != nullptr && parsed_args_ok) {
        std::vector<Expr> arg_exprs;
        arg_exprs.reserve(fn->params.size());
        bool args_ok = true;
        for (const auto& p : fn->params) {
            if (!parsed_args.contains(p.name)) {
                args_ok = false;
                break;
            }
            auto ae = json_val_to_typed_expr(parsed_args[p.name], p.type.kind);
            if (!ae.has_value()) {
                args_ok = false;
                break;
            }
            arg_exprs.push_back(std::move(*ae));
        }

        const bool is_void = (fn->ret_type.kind == TypeKind::Void);
        std::optional<Expr> expect_expr;
        if (!is_void) {
            expect_expr = output_str_to_typed_expr(rec.orig_output, fn->ret_type.kind);
        }

        if (args_ok && (is_void || expect_expr.has_value())) {
            const std::string test_id =
                "test:pin_" + sanitize_pin_ident(fn->name) + "_" + sanitize_pin_ident(rec.mutant_id);
            std::string sexpr = "(test " + escape_sexpr_str(test_id) + " (target " +
                                escape_sexpr_str(fn->id) + ") (args";
            for (const auto& ae : arg_exprs) {
                sexpr.push_back(' ');
                sexpr += encode_expr_sexpr(ae);
            }
            sexpr.push_back(')');
            if (expect_expr.has_value()) {
                sexpr += " (expect " + encode_expr_sexpr(*expect_expr) + ")";
            }
            sexpr.push_back(')');
            q.suggested_test_sexpr = std::move(sexpr);
        }
    }

    return q;
}

void enrich_function_with_mutations(const VerifiedTelosModule& verified,
                                    const FuncDecl* target_fn,
                                    const ContractExplainOptions& opts,
                                    const CodegenOptions& cg_opts,
                                    FunctionContractExplanation& fexp) {
    if (fexp.strength == ContractStrength::Vacuous) {
        return;
    }
    MutationAuditOptions mopts;
    mopts.fn_filter = fexp.fn_id;
    mopts.max_mutants_per_fn = opts.max_mutants_per_fn;
    mopts.smt_timeout_ms = opts.smt_timeout_ms;
    mopts.fail_on_ambiguity = false;

    const MutationAuditReport mrep = TelosLlvmBackend::audit_mutations_jit(verified, mopts, cg_opts);
    fexp.mutations_audited = true;
    fexp.total_mutants = mrep.total_mutants;
    fexp.killed_by_contract = mrep.killed_by_contract;
    fexp.killed_by_test = mrep.killed_by_test;
    fexp.ambiguity_questions.reserve(mrep.spec_ambiguities.size());
    for (const auto& rec : mrep.spec_ambiguities) {
        fexp.ambiguity_questions.push_back(build_ambiguity_question(rec, target_fn));
    }

    if (fexp.strength != ContractStrength::Unconstrained &&
        fexp.strength != ContractStrength::Vacuous &&
        fexp.strength != ContractStrength::Tautological) {
        if (fexp.ambiguity_questions.empty()) {
            fexp.strength = ContractStrength::Strong;
            fexp.strength_reason =
                "Verified postconditions with 0 spec ambiguities (" +
                std::to_string(fexp.total_mutants) + " mutants audited)";
        } else {
            fexp.strength = ContractStrength::Partial;
            fexp.strength_reason =
                std::to_string(fexp.ambiguity_questions.size()) +
                " contract-valid mutant(s) survived verification and tests (SpecAmbiguity)";
        }
    }
}

}  // namespace

ContractExplanationReport TelosLlvmBackend::explain_module_contracts_jit(
    const VerifiedTelosModule& verified,
    const ContractExplainOptions& opts,
    const CodegenOptions& cg_opts) {
    ContractExplanationReport report = explain_module_contracts_static(verified, opts);
    if (!report.ok) {
        return report;
    }

    const TelosModule& mod = verified.module();
    std::unordered_map<std::string, const FuncDecl*> fn_by_id;
    fn_by_id.reserve(mod.functions.size());
    for (const auto& fn : mod.functions) {
        fn_by_id.emplace(fn.id, &fn);
    }

    // 1. Batch-evaluate all JIT-callable valid witness examples in one LLJIT session.
    struct WitnessSlot {
        size_t fn_idx = 0;
        size_t ex_idx = 0;
    };
    std::vector<ThunkSpec> thunks;
    std::vector<WitnessSlot> slots;
    for (size_t fi = 0; fi < report.functions.size(); ++fi) {
        const auto& fexp = report.functions[fi];
        const auto fit = fn_by_id.find(fexp.fn_id);
        if (fit == fn_by_id.end()) {
            continue;
        }
        const FuncDecl& fn = *fit->second;
        if (!is_jit_explain_callable_fn(fn)) {
            continue;
        }
        for (size_t ei = 0; ei < fexp.valid_examples.size(); ++ei) {
            const auto& ex = fexp.valid_examples[ei];
            if (ex.arg_exprs.size() != fn.params.size()) {
                continue;
            }
            thunks.push_back(ThunkSpec{
                "__telos_explain_thunk_" + std::to_string(thunks.size()),
                fn.id,
                ex.arg_exprs,
            });
            slots.push_back(WitnessSlot{fi, ei});
        }
    }

    if (!thunks.empty()) {
        const ThunkBatchResult batch = execute_thunks_jit(verified, thunks, cg_opts);
        if (batch.ok && batch.values.size() == slots.size()) {
            for (size_t k = 0; k < slots.size(); ++k) {
                auto& ex = report.functions[slots[k].fn_idx].valid_examples[slots[k].ex_idx];
                ex.evaluated_jit = true;
                ex.observed_output = format_concrete_value(batch.values[k]);
            }
        }
    }

    // 2. Optional mutation audit for SpecAmbiguity Q&A cards and Strong vs Partial grading.
    if (opts.with_mutations) {
        for (auto& fexp : report.functions) {
            const auto fit = fn_by_id.find(fexp.fn_id);
            const FuncDecl* target_fn = (fit != fn_by_id.end()) ? fit->second : nullptr;
            enrich_function_with_mutations(verified, target_fn, opts, cg_opts, fexp);
        }
    }

    return report;
}

ContractExplanationReport TelosLlvmBackend::explain_workspace_contracts_jit(
    const VerifiedWorkspace& ws,
    std::string_view module_filter,
    const ContractExplainOptions& opts,
    const CodegenOptions& cg_opts) {
    ContractExplanationReport report;
    report.workspace_or_module =
        module_filter.empty() ? std::string("workspace") : std::string(module_filter);

    if (!module_filter.empty() && ws.find_module(module_filter) == nullptr) {
        report.ok = false;
        report.error = "Unknown module '" + std::string(module_filter) + "' in workspace";
        return report;
    }

    const auto& ordered = ws.ordered_modules();
    struct FnOwner {
        size_t mod_idx = 0;
        const FuncDecl* fn = nullptr;
    };
    std::vector<FnOwner> fn_owners;

    for (size_t m_idx = 0; m_idx < ordered.size(); ++m_idx) {
        const auto& vm = ordered[m_idx];
        if (!module_filter.empty() && vm.module().module_name != module_filter) {
            continue;
        }
        const ImportedSymbolTable* imp_ptr = nullptr;
        if (const auto imp_it = ws.import_tables().find(vm.module().module_name);
            imp_it != ws.import_tables().end()) {
            imp_ptr = &imp_it->second;
        }
        ContractExplanationReport mrep = explain_module_contracts_static(vm, opts, imp_ptr);
        if (!mrep.ok) {
            report.ok = false;
            report.error = mrep.error;
            return report;
        }

        std::unordered_map<std::string, const FuncDecl*> fn_by_id;
        fn_by_id.reserve(vm.module().functions.size());
        for (const auto& fn : vm.module().functions) {
            fn_by_id.emplace(fn.id, &fn);
        }

        for (auto& fexp : mrep.functions) {
            const auto fit = fn_by_id.find(fexp.fn_id);
            const FuncDecl* fn_ptr = (fit != fn_by_id.end()) ? fit->second : nullptr;
            fn_owners.push_back(FnOwner{m_idx, fn_ptr});
            report.functions.push_back(std::move(fexp));
        }
    }

    // Batch-evaluate all JIT-callable valid witness examples across the whole workspace in ONE LLJIT session.
    struct WsWitnessSlot {
        size_t fn_idx = 0;
        size_t ex_idx = 0;
        std::string thunk_name;
        TypeKind ret_kind = TypeKind::Void;
    };
    std::vector<std::vector<ThunkSpec>> per_mod_thunks(ordered.size());
    std::vector<WsWitnessSlot> ws_slots;

    for (size_t fi = 0; fi < report.functions.size(); ++fi) {
        const FnOwner& owner = fn_owners[fi];
        if (owner.fn == nullptr || !is_jit_explain_callable_fn(*owner.fn)) {
            continue;
        }
        const auto& fexp = report.functions[fi];
        for (size_t ei = 0; ei < fexp.valid_examples.size(); ++ei) {
            const auto& ex = fexp.valid_examples[ei];
            if (ex.arg_exprs.size() != owner.fn->params.size()) {
                continue;
            }
            const std::string thunk_name =
                "__telos_ws_explain_thunk_" + std::to_string(ws_slots.size());
            per_mod_thunks[owner.mod_idx].push_back(ThunkSpec{
                thunk_name,
                owner.fn->id,
                ex.arg_exprs,
            });
            ws_slots.push_back(WsWitnessSlot{fi, ei, thunk_name, owner.fn->ret_type.kind});
        }
    }

    if (!ws_slots.empty()) {
        init_llvm_targets_once();
        bool arch_ok = true;
        if (!cg_opts.target_triple.empty()) {
            const llvm::Triple requested(cg_opts.target_triple);
            const llvm::Triple host(llvm::sys::getDefaultTargetTriple());
            if (requested.getArch() != host.getArch()) {
                arch_ok = false;
            }
        }
        if (arch_ok) {
            auto jit_expected = llvm::orc::LLJITBuilder().create();
            if (jit_expected) {
                auto jit = std::move(*jit_expected);
                auto gen_expected =
                    llvm::orc::DynamicLibrarySearchGenerator::GetForCurrentProcess(
                        jit->getDataLayout().getGlobalPrefix());
                if (gen_expected) {
                    jit->getMainJITDylib().addGenerator(std::move(*gen_expected));
                    const std::string jit_triple = jit->getTargetTriple().str();
                    TargetSetup ts = create_target_machine(cg_opts, jit_triple);
                    if (ts.ok) {
                        const auto all_hints = build_workspace_proof_hints(ws);
                        bool load_ok = true;
                        for (size_t m_idx = 0; m_idx < ordered.size(); ++m_idx) {
                            const auto& vm = ordered[m_idx];
                            const auto imp_it = ws.import_tables().find(vm.module().module_name);
                            const ImportedSymbolTable* imports =
                                (imp_it == ws.import_tables().end()) ? nullptr : &imp_it->second;

                            auto ts_ctx = std::make_unique<llvm::LLVMContext>();
                            ModuleLowerer::LowerResult lowered;
                            {
                                ModuleLowerer lowerer(
                                    vm,
                                    *ts_ctx,
                                    jit_triple,
                                    ts.cpu,
                                    jit->getDataLayout(),
                                    cg_opts.emit_node_metadata,
                                    std::nullopt,
                                    std::span<const ThunkSpec>(per_mod_thunks[m_idx]),
                                    imports,
                                    &all_hints,
                                    /*multimodule_mode=*/true);
                                lowered = lowerer.run();
                            }
                            std::string opt_err;
                            if (!lowered.ok ||
                                !run_optimization_pipeline(
                                    *lowered.module, *ts.tm, cg_opts.opt_level, opt_err)) {
                                load_ok = false;
                                break;
                            }
                            if (auto add_err = jit->addIRModule(llvm::orc::ThreadSafeModule(
                                    std::move(lowered.module), std::move(ts_ctx)))) {
                                llvm::consumeError(std::move(add_err));
                                load_ok = false;
                                break;
                            }
                        }
                        if (load_ok) {
                            for (const auto& slot : ws_slots) {
                                auto sym_expected = jit->lookup(slot.thunk_name);
                                if (!sym_expected) {
                                    llvm::consumeError(sym_expected.takeError());
                                    continue;
                                }
                                ConcreteValue actual;
                                std::string invoke_err;
                                if (invoke_jit_thunk_addr(
                                        *sym_expected, slot.ret_kind, actual, invoke_err)) {
                                    auto& ex =
                                        report.functions[slot.fn_idx].valid_examples[slot.ex_idx];
                                    ex.evaluated_jit = true;
                                    ex.observed_output = format_concrete_value(actual);
                                }
                            }
                            std::fflush(stdout);
                        }
                    }
                } else {
                    llvm::consumeError(gen_expected.takeError());
                }
            } else {
                llvm::consumeError(jit_expected.takeError());
            }
        }
    }

    if (opts.with_mutations) {
        for (size_t fi = 0; fi < report.functions.size(); ++fi) {
            const auto& vm = ordered[fn_owners[fi].mod_idx];
            if (!vm.module().imports.empty()) {
                continue;
            }
            enrich_function_with_mutations(
                vm, fn_owners[fi].fn, opts, cg_opts, report.functions[fi]);
        }
    }

    report.ok = true;
    return report;
}

}  // namespace telos
