#include "telos/codec.hpp"
#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/synth_profile.hpp"
#include "telos/verifier.hpp"

#include "dendron/synth.hpp"

#include <cerrno>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <limits>
#include <span>
#include <string>
#include <string_view>
#include <sys/types.h>
#include <sys/wait.h>
#include <type_traits>
#include <unistd.h>
#include <vector>

namespace {

int g_passed = 0;
int g_failed = 0;

void check(bool cond, std::string_view expr, const char* file, int line) {
    if (cond) {
        ++g_passed;
    } else {
        ++g_failed;
        std::cerr << "[FAIL] " << file << ":" << line << ": " << expr << "\n";
    }
}

#define CHECK(expr) check(static_cast<bool>(expr), #expr, __FILE__, __LINE__)

// Type-enforced barrier compile-time checks: TelosLlvmBackend ONLY accepts VerifiedTelosModule, never raw TelosModule.
template <typename T, typename = void>
struct CanCallEmitIr : std::false_type {};

template <typename T>
struct CanCallEmitIr<
    T,
    std::void_t<decltype(telos::TelosLlvmBackend::emit_ir(std::declval<const T&>()))>>
    : std::true_type {};

static_assert(CanCallEmitIr<telos::VerifiedTelosModule>::value);
static_assert(!CanCallEmitIr<telos::TelosModule>::value);

template <typename T, typename = void>
struct CanCallEmitWorkspaceHeader : std::false_type {};

template <typename T>
struct CanCallEmitWorkspaceHeader<
    T,
    std::void_t<decltype(telos::TelosLlvmBackend::emit_workspace_c_header(
        std::declval<const T&>()))>>
    : std::true_type {};

static_assert(CanCallEmitWorkspaceHeader<telos::VerifiedWorkspace>::value);
static_assert(!CanCallEmitWorkspaceHeader<telos::TelosModule>::value);

struct TempDirGuard {
    std::filesystem::path dir;
    explicit TempDirGuard(std::string prefix) {
        dir = std::filesystem::path("/tmp") / (prefix + "_" + std::to_string(static_cast<long>(getpid())));
        std::error_code ec;
        std::filesystem::remove_all(dir, ec);
        std::filesystem::create_directories(dir, ec);
    }
    ~TempDirGuard() {
        std::error_code ec;
        std::filesystem::remove_all(dir, ec);
    }
    TempDirGuard(const TempDirGuard&) = delete;
    TempDirGuard& operator=(const TempDirGuard&) = delete;
};

struct ProcResult {
    bool spawned = false;
    int exit_code = -1;
    std::string stdout_data;
    std::string stderr_data;
};

void read_all_fd(int fd, std::string& out) {
    char buf[4096];
    for (;;) {
        const ssize_t n = read(fd, buf, sizeof(buf));
        if (n > 0) {
            out.append(buf, static_cast<size_t>(n));
        } else if (n == 0) {
            break;
        } else if (errno == EINTR) {
            continue;
        } else {
            break;
        }
    }
}

ProcResult spawn_process(const std::vector<std::string>& args, bool use_path) {
    ProcResult res;
    if (args.empty()) {
        return res;
    }

    int out_pipe[2] = {-1, -1};
    int err_pipe[2] = {-1, -1};
    if (pipe(out_pipe) != 0) {
        return res;
    }
    if (pipe(err_pipe) != 0) {
        close(out_pipe[0]);
        close(out_pipe[1]);
        return res;
    }

    const pid_t pid = fork();
    if (pid < 0) {
        close(out_pipe[0]);
        close(out_pipe[1]);
        close(err_pipe[0]);
        close(err_pipe[1]);
        return res;
    }

    if (pid == 0) {
        close(out_pipe[0]);
        close(err_pipe[0]);
        dup2(out_pipe[1], STDOUT_FILENO);
        dup2(err_pipe[1], STDERR_FILENO);
        close(out_pipe[1]);
        close(err_pipe[1]);

        std::vector<char*> argv;
        argv.reserve(args.size() + 1);
        for (const auto& a : args) {
            argv.push_back(const_cast<char*>(a.c_str()));
        }
        argv.push_back(nullptr);

        if (use_path) {
            execvp(argv[0], argv.data());
        } else {
            execv(argv[0], argv.data());
        }
        _exit(127);
    }

    res.spawned = true;
    close(out_pipe[1]);
    close(err_pipe[1]);

    read_all_fd(out_pipe[0], res.stdout_data);
    read_all_fd(err_pipe[0], res.stderr_data);

    close(out_pipe[0]);
    close(err_pipe[0]);

    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            break;
        }
    }
    if (WIFEXITED(status)) {
        res.exit_code = WEXITSTATUS(status);
    } else if (WIFSIGNALED(status)) {
        res.exit_code = 128 + WTERMSIG(status);
    }
    return res;
}

bool write_text_file(const std::filesystem::path& path, std::string_view text) {
    std::ofstream ofs(path, std::ios::binary | std::ios::trunc);
    if (!ofs) {
        return false;
    }
    ofs.write(text.data(), static_cast<std::streamsize>(text.size()));
    return static_cast<bool>(ofs);
}

std::vector<uint8_t> read_binary_file(const std::filesystem::path& path) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) {
        return {};
    }
    return std::vector<uint8_t>(std::istreambuf_iterator<char>(ifs),
                                std::istreambuf_iterator<char>());
}

// ============================================================================
// Test 1: Emit LLVM 18 IR & Verify Module
// ============================================================================

void test_emit_ir_and_verify_module() {
    using namespace telos;

    const TelosModule hw = make_hello_world_module();
    const auto ver = TelosVerifier::verify(hw);
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    // -O0 with node metadata
    {
        const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
            *ver.verified,
            CodegenOptions{.opt_level = OptLevel::O0, .emit_node_metadata = true});
        CHECK(ir_o0.ok);
        CHECK(ir_o0.error.empty());
        CHECK(ir_o0.llvm_ir.find("declare") != std::string::npos);
        CHECK(ir_o0.llvm_ir.find("@puts") != std::string::npos);
        CHECK(ir_o0.llvm_ir.find("define") != std::string::npos);
        CHECK(ir_o0.llvm_ir.find("@main") != std::string::npos);
        CHECK(ir_o0.llvm_ir.find("!telos.node_id") != std::string::npos);
    }

    // -O0 without node metadata
    {
        const CodegenResult ir_nomd = TelosLlvmBackend::emit_ir(
            *ver.verified,
            CodegenOptions{.opt_level = OptLevel::O0, .emit_node_metadata = false});
        CHECK(ir_nomd.ok);
        CHECK(ir_nomd.llvm_ir.find("!telos.node_id") == std::string::npos);
    }

    // -O2
    {
        const CodegenResult ir_o2 = TelosLlvmBackend::emit_ir(
            *ver.verified,
            CodegenOptions{.opt_level = OptLevel::O2, .emit_node_metadata = true});
        CHECK(ir_o2.ok);
        CHECK(ir_o2.error.empty());
        CHECK(ir_o2.llvm_ir.find("declare") != std::string::npos);
        CHECK(ir_o2.llvm_ir.find("@puts") != std::string::npos);
        CHECK(ir_o2.llvm_ir.find("define") != std::string::npos);
        CHECK(ir_o2.llvm_ir.find("@main") != std::string::npos);
    }

    // Invalid target triple fails closed cleanly
    {
        const CodegenResult bad = TelosLlvmBackend::emit_ir(
            *ver.verified,
            CodegenOptions{.target_triple = "invalid-arch-none-elf"});
        CHECK(!bad.ok);
        CHECK(!bad.error.empty());
    }

    // Cross-target triple (AArch64) IR emission works cleanly
    {
        const CodegenResult aarch64 = TelosLlvmBackend::emit_ir(
            *ver.verified,
            CodegenOptions{.target_triple = "aarch64-unknown-linux-gnu", .opt_level = OptLevel::O2});
        CHECK(aarch64.ok);
        CHECK(aarch64.llvm_ir.find("aarch64-unknown-linux-gnu") != std::string::npos);
    }

    // String deduplication + unreachable statements after Return pass verifyModule cleanly
    {
        TelosModule dedup = make_hello_world_module();
        dedup.functions[0].body.insert(
            dedup.functions[0].body.begin(),
            Stmt::ExprStmt{Expr::make_call("extern:puts", {Expr::make_str_z("Hello, World!")})});
        // Trailing unreachable statement after Return
        dedup.functions[0].body.push_back(
            Stmt::ExprStmt{Expr::make_call("extern:puts", {Expr::make_str_z("never_emitted")})});

        const auto dver = TelosVerifier::verify(dedup);
        CHECK(dver.ok && dver.verified.has_value());
        if (dver.verified.has_value()) {
            const CodegenResult ir = TelosLlvmBackend::emit_ir(
                *dver.verified, CodegenOptions{.opt_level = OptLevel::O0});
            CHECK(ir.ok);
            CHECK(ir.llvm_ir.find("@.str =") != std::string::npos);
            CHECK(ir.llvm_ir.find("@.str.1 =") == std::string::npos);
            CHECK(ir.llvm_ir.find("never_emitted") == std::string::npos);
        }
    }
}

// ============================================================================
// Test 2: ORC JIT Hello World & Branching / Arithmetic / Short-Circuit Math
// ============================================================================

void test_orc_jit_hello_world_and_math() {
    using namespace telos;

    // 2a. Hello World stdout capture via POSIX pipe() + dup2()
    {
        const TelosModule hw = make_hello_world_module();
        const auto ver = TelosVerifier::verify(hw);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            std::fflush(stdout);
            int cap_pipe[2] = {-1, -1};
            CHECK(pipe(cap_pipe) == 0);
            const int saved_stdout = dup(STDOUT_FILENO);
            CHECK(saved_stdout >= 0);

            std::string captured;
            JitRunResult jres;
            if (saved_stdout >= 0 && cap_pipe[0] >= 0 && cap_pipe[1] >= 0) {
                dup2(cap_pipe[1], STDOUT_FILENO);
                close(cap_pipe[1]);

                jres = TelosLlvmBackend::run_jit(
                    *ver.verified, "main", CodegenOptions{.opt_level = OptLevel::O2});

                std::fflush(stdout);
                dup2(saved_stdout, STDOUT_FILENO);
                close(saved_stdout);

                read_all_fd(cap_pipe[0], captured);
                close(cap_pipe[0]);
            }

            CHECK(jres.ok);
            CHECK(jres.error.empty());
            CHECK(jres.exit_value == 0);
            CHECK(captured == "Hello, World!\n");
            CHECK(captured.size() == 14);
        }
    }

    // 2b. Branching, arithmetic, unary, short-circuit &&/||, let/assign, shadowing, i32 & i64 & bool & void
    {
        TelosModule mod;
        mod.ir_version = 1;
        mod.module_name = "jit_math";

        // Helper: safe_guard(x: i32) -> i32
        // Tests short-circuit && and || guarding division by zero!
        {
            FuncDecl fn;
            fn.id = "fn:safe_guard";
            fn.name = "safe_guard";
            fn.export_c = false;
            fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
            fn.ret_type = TelosType{TypeKind::I32};

            fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, std::nullopt});

            // if ((x != 0) && (10 / x > 1)) { acc = 100; } else { acc = 5; }
            Stmt::If if_and;
            if_and.cond = Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Neq, Expr::make_var("x"), Expr::make_i32(0)),
                Expr::make_binary(
                    BinaryOp::Gt,
                    Expr::make_binary(BinaryOp::Div, Expr::make_i32(10), Expr::make_var("x")),
                    Expr::make_i32(1)));
            if_and.then_body.push_back(Stmt::Assign{"acc", Expr::make_i32(100)});
            if_and.else_body.push_back(Stmt::Assign{"acc", Expr::make_i32(5)});
            fn.body.push_back(std::move(if_and));

            // if ((x == 0) || (10 / x == 2)) { let acc = acc + 10; return acc; } else { return -acc; }
            Stmt::If if_or;
            if_or.cond = Expr::make_binary(
                BinaryOp::Or,
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("x"), Expr::make_i32(0)),
                Expr::make_binary(
                    BinaryOp::Eq,
                    Expr::make_binary(BinaryOp::Div, Expr::make_i32(10), Expr::make_var("x")),
                    Expr::make_i32(2)));
            if_or.then_body.push_back(Stmt::Let{
                "acc",
                TelosType{TypeKind::I32},
                Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i32(10)),
            });
            if_or.then_body.push_back(Stmt::Return{Expr::make_var("acc")});
            if_or.else_body.push_back(
                Stmt::Return{Expr::make_unary(UnaryOp::Neg, Expr::make_var("acc"))});
            fn.body.push_back(std::move(if_or));

            mod.functions.push_back(std::move(fn));
        }

        // compute_i32() -> i32:
        // safe_guard(0) = 5 + 10 = 15 (short-circuits both && and || without div-by-zero!)
        // safe_guard(5) = 100 + 10 = 110 (10/5 == 2 > 1, then 10/5 == 2)
        // safe_guard(3) = -100 (10/3 == 3 > 1, then 10/3 != 2 -> -100)
        // Result: (15 + 110) + (-100) = 25; then (25 * 2) - 8 = 42
        {
            FuncDecl fn;
            fn.id = "fn:compute_i32";
            fn.name = "compute_i32";
            fn.export_c = true;
            fn.ret_type = TelosType{TypeKind::I32};

            fn.body.push_back(Stmt::Let{
                "a", TelosType{TypeKind::I32}, Expr::make_call("fn:safe_guard", {Expr::make_i32(0)})});
            fn.body.push_back(Stmt::Let{
                "b", TelosType{TypeKind::I32}, Expr::make_call("fn:safe_guard", {Expr::make_i32(5)})});
            fn.body.push_back(Stmt::Let{
                "c", TelosType{TypeKind::I32}, Expr::make_call("fn:safe_guard", {Expr::make_i32(3)})});
            fn.body.push_back(Stmt::Let{
                "sum",
                TelosType{TypeKind::I32},
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b")),
                    Expr::make_var("c")),
            });
            fn.body.push_back(Stmt::Return{Expr::make_binary(
                BinaryOp::Sub,
                Expr::make_binary(BinaryOp::Mul, Expr::make_var("sum"), Expr::make_i32(2)),
                Expr::make_i32(8))});
            mod.functions.push_back(std::move(fn));
        }

        // compute_i64() -> i64: returns 5000000000 - 1000000000 = 4000000000 (tests 64-bit values)
        {
            FuncDecl fn;
            fn.id = "fn:compute_i64";
            fn.name = "compute_i64";
            fn.export_c = true;
            fn.ret_type = TelosType{TypeKind::I64};

            fn.body.push_back(Stmt::Let{"big", TelosType{TypeKind::I64}, Expr::make_i64(5000000000LL)});
            fn.body.push_back(Stmt::Assign{
                "big",
                Expr::make_binary(BinaryOp::Sub, Expr::make_var("big"), Expr::make_i64(1000000000LL)),
            });
            fn.body.push_back(Stmt::Return{Expr::make_var("big")});
            mod.functions.push_back(std::move(fn));
        }

        // compute_bool() -> bool: returns !(3 >= 4) == true
        {
            FuncDecl fn;
            fn.id = "fn:compute_bool";
            fn.name = "compute_bool";
            fn.export_c = true;
            fn.ret_type = TelosType{TypeKind::Bool};
            fn.body.push_back(Stmt::Return{Expr::make_unary(
                UnaryOp::Not,
                Expr::make_binary(BinaryOp::Gte, Expr::make_i32(3), Expr::make_i32(4)))});
            mod.functions.push_back(std::move(fn));
        }

        // telos_not(b: bool) -> bool + zero-arg JIT wrappers verifying both true and false
        {
            FuncDecl not_fn;
            not_fn.id = "fn:telos_not";
            not_fn.name = "telos_not";
            not_fn.export_c = true;
            not_fn.params = {ParamDecl{"b", TelosType{TypeKind::Bool}}};
            not_fn.ret_type = TelosType{TypeKind::Bool};
            not_fn.body.push_back(Stmt::Return{Expr::make_unary(UnaryOp::Not, Expr::make_var("b"))});
            mod.functions.push_back(std::move(not_fn));

            FuncDecl not_true;
            not_true.id = "fn:jit_not_true";
            not_true.name = "jit_not_true";
            not_true.export_c = true;
            not_true.ret_type = TelosType{TypeKind::Bool};
            not_true.body.push_back(
                Stmt::Return{Expr::make_call("fn:telos_not", {Expr::make_bool(true)})});
            mod.functions.push_back(std::move(not_true));

            FuncDecl not_false;
            not_false.id = "fn:jit_not_false";
            not_false.name = "jit_not_false";
            not_false.export_c = true;
            not_false.ret_type = TelosType{TypeKind::Bool};
            not_false.body.push_back(
                Stmt::Return{Expr::make_call("fn:telos_not", {Expr::make_bool(false)})});
            mod.functions.push_back(std::move(not_false));
        }

        // noop_void() -> void (tests implicit void return when body has no explicit Return)
        {
            FuncDecl fn;
            fn.id = "fn:noop_void";
            fn.name = "noop_void";
            fn.export_c = true;
            fn.ret_type = TelosType{TypeKind::Void};
            fn.body.push_back(Stmt::Let{"tmp", TelosType{TypeKind::I32}, Expr::make_i32(1)});
            mod.functions.push_back(std::move(fn));
        }

        const auto ver = TelosVerifier::verify(mod);
        CHECK(ver.ok);
        CHECK(ver.verified.has_value());
        if (!ver.verified.has_value()) {
            return;
        }

        const auto r32 = TelosLlvmBackend::run_jit(*ver.verified, "compute_i32");
        CHECK(r32.ok);
        CHECK(r32.exit_value == 42);

        const auto r32_o0 = TelosLlvmBackend::run_jit(
            *ver.verified, "compute_i32", CodegenOptions{.opt_level = OptLevel::O0});
        CHECK(r32_o0.ok);
        CHECK(r32_o0.exit_value == 42);

        const auto r64 = TelosLlvmBackend::run_jit(*ver.verified, "compute_i64");
        CHECK(r64.ok);
        CHECK(r64.exit_value == 4000000000LL);

        const auto rbool = TelosLlvmBackend::run_jit(*ver.verified, "compute_bool");
        CHECK(rbool.ok);
        CHECK(rbool.exit_value == 1);

        const auto rnot_t = TelosLlvmBackend::run_jit(*ver.verified, "jit_not_true");
        CHECK(rnot_t.ok);
        CHECK(rnot_t.exit_value == 0);

        const auto rnot_f = TelosLlvmBackend::run_jit(*ver.verified, "jit_not_false");
        CHECK(rnot_f.ok);
        CHECK(rnot_f.exit_value == 1);

        const auto rvoid = TelosLlvmBackend::run_jit(*ver.verified, "noop_void");
        CHECK(rvoid.ok);
        CHECK(rvoid.exit_value == 0);

        // Fail closed on unknown function name
        const auto r_unknown = TelosLlvmBackend::run_jit(*ver.verified, "does_not_exist");
        CHECK(!r_unknown.ok);
        CHECK(!r_unknown.error.empty());

        // Fail closed on non-zero-arg function
        const auto r_with_args = TelosLlvmBackend::run_jit(*ver.verified, "safe_guard");
        CHECK(!r_with_args.ok);
        CHECK(!r_with_args.error.empty());
    }
}

// ============================================================================
// Test 3: AOT Object Build & C ABI Header Integration
// ============================================================================

void test_aot_build_and_c_abi_header() {
    using namespace telos;

    TempDirGuard tmp("telos_c_abi_test");

    // 3a. Verify emit_c_header excludes `main` and non-exported internal functions
    {
        TelosModule mod = make_hello_world_module();
        FuncDecl add_fn;
        add_fn.id = "fn:telos_add";
        add_fn.name = "telos_add";
        add_fn.export_c = true;
        add_fn.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        add_fn.ret_type = TelosType{TypeKind::I32};
        add_fn.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b"))});
        mod.functions.push_back(std::move(add_fn));

        const auto ver = TelosVerifier::verify(mod);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
            CHECK(hdr.find("#pragma once") != std::string::npos);
            CHECK(hdr.find("extern \"C\"") != std::string::npos);
            CHECK(hdr.find("int32_t telos_add(int32_t a, int32_t b);") != std::string::npos);
            CHECK(hdr.find("main(") == std::string::npos);
        }
    }

    // 3b. Compile AOT library module to telos_add.o + telos_add.h, link with C harness, execute!
    {
        TelosModule lib;
        lib.ir_version = 1;
        lib.module_name = "telos_math_lib";

        FuncDecl add_fn;
        add_fn.id = "fn:telos_add";
        add_fn.name = "telos_add";
        add_fn.export_c = true;
        add_fn.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        add_fn.ret_type = TelosType{TypeKind::I32};
        add_fn.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b"))});
        lib.functions.push_back(std::move(add_fn));

        FuncDecl pos_fn;
        pos_fn.id = "fn:telos_is_positive";
        pos_fn.name = "telos_is_positive";
        pos_fn.export_c = true;
        pos_fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        pos_fn.ret_type = TelosType{TypeKind::Bool};
        pos_fn.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0))});
        lib.functions.push_back(std::move(pos_fn));

        FuncDecl greet_fn;
        greet_fn.id = "fn:telos_greeting";
        greet_fn.name = "telos_greeting";
        greet_fn.export_c = true;
        greet_fn.ret_type = TelosType{TypeKind::StrZ};
        greet_fn.body.push_back(Stmt::Return{Expr::make_str_z("telos-ok")});
        lib.functions.push_back(std::move(greet_fn));

        FuncDecl u8_fn;
        u8_fn.id = "fn:telos_id_u8";
        u8_fn.name = "telos_id_u8";
        u8_fn.export_c = true;
        u8_fn.params = {ParamDecl{"b", TelosType{TypeKind::U8}}};
        u8_fn.ret_type = TelosType{TypeKind::U8};
        u8_fn.body.push_back(Stmt::Return{Expr::make_var("b")});
        lib.functions.push_back(std::move(u8_fn));

        FuncDecl not_fn;
        not_fn.id = "fn:telos_not";
        not_fn.name = "telos_not";
        not_fn.export_c = true;
        not_fn.params = {ParamDecl{"b", TelosType{TypeKind::Bool}}};
        not_fn.ret_type = TelosType{TypeKind::Bool};
        not_fn.body.push_back(Stmt::Return{Expr::make_unary(UnaryOp::Not, Expr::make_var("b"))});
        lib.functions.push_back(std::move(not_fn));

        const auto ver = TelosVerifier::verify(lib);
        CHECK(ver.ok && ver.verified.has_value());
        if (!ver.verified.has_value()) {
            return;
        }

        // Verify C ABI zeroext attributes on bool and u8 params & returns
        const CodegenResult ir_abi = TelosLlvmBackend::emit_ir(
            *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
        CHECK(ir_abi.ok);
        CHECK(ir_abi.llvm_ir.find("define zeroext i1 @telos_not(i1 zeroext") != std::string::npos);
        CHECK(ir_abi.llvm_ir.find("define zeroext i8 @telos_id_u8(i8 zeroext") != std::string::npos);

        const auto obj_path = tmp.dir / "telos_add.o";
        const auto hdr_path = tmp.dir / "telos_add.h";
        const auto c_path = tmp.dir / "harness.c";
        const auto exe_path = tmp.dir / "harness";

        const CodegenResult obj_res = TelosLlvmBackend::emit_object(
            *ver.verified, obj_path.string(), CodegenOptions{.opt_level = OptLevel::O2});
        CHECK(obj_res.ok);
        CHECK(std::filesystem::exists(obj_path));

        const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
        CHECK(hdr.find("#pragma once") != std::string::npos);
        CHECK(hdr.find("extern \"C\"") != std::string::npos);
        CHECK(hdr.find("int32_t telos_add(int32_t a, int32_t b);") != std::string::npos);
        CHECK(hdr.find("bool telos_is_positive(int32_t x);") != std::string::npos);
        CHECK(hdr.find("const char* telos_greeting(void);") != std::string::npos);
        CHECK(hdr.find("uint8_t telos_id_u8(uint8_t b);") != std::string::npos);
        CHECK(hdr.find("bool telos_not(bool b);") != std::string::npos);
        CHECK(write_text_file(hdr_path, hdr));

        const char* harness_src =
            "#include \"telos_add.h\"\n"
            "#include <string.h>\n"
            "int main(void) {\n"
            "    if (!telos_is_positive(5) || telos_is_positive(-1)) return 1;\n"
            "    if (strcmp(telos_greeting(), \"telos-ok\") != 0) return 2;\n"
            "    if (telos_id_u8(200) != 200) return 3;\n"
            "    if (telos_not(true) != false) return 4;\n"
            "    if (telos_not(false) != true) return 5;\n"
            "    return (int)telos_add(19, 23);\n"
            "}\n";
        CHECK(write_text_file(c_path, harness_src));

        const ProcResult cc_res = spawn_process(
            {"cc", "-Wall", "-Wextra", "-Werror", c_path.string(), obj_path.string(), "-o", exe_path.string()},
            true);
        if (cc_res.exit_code != 0) {
            std::cerr << "cc stderr: " << cc_res.stderr_data << "\n";
        }
        CHECK(cc_res.spawned);
        CHECK(cc_res.exit_code == 0);

        const ProcResult run_res = spawn_process({exe_path.string()}, false);
        CHECK(run_res.spawned);
        CHECK(run_res.exit_code == 42);

        // Fail closed on linking missing object file
        const LinkResult bad_link = TelosLlvmBackend::link_executable(
            (tmp.dir / "nonexistent.o").string(), (tmp.dir / "nonexistent_exe").string());
        CHECK(!bad_link.ok);
        CHECK(!bad_link.error.empty());

        // Fail closed on linker flag / response-file injection and embedded NUL paths
        // without invoking `cc` (note: `cc --version` would otherwise succeed with exit 0!)
        {
            const std::string out_dummy = (tmp.dir / "injected_out").string();

            const LinkResult flag_obj = TelosLlvmBackend::link_executable("--version", out_dummy);
            CHECK(!flag_obj.ok);
            CHECK(!flag_obj.error.empty());
            CHECK(!std::filesystem::exists(out_dummy));

            const LinkResult resp_obj = TelosLlvmBackend::link_executable("@respfile", out_dummy);
            CHECK(!resp_obj.ok);
            CHECK(!resp_obj.error.empty());

            const LinkResult flag_exe = TelosLlvmBackend::link_executable(obj_path.string(), "-o");
            CHECK(!flag_exe.ok);
            CHECK(!flag_exe.error.empty());

            const LinkResult resp_exe =
                TelosLlvmBackend::link_executable(obj_path.string(), "@respfile");
            CHECK(!resp_exe.ok);
            CHECK(!resp_exe.error.empty());

            std::string nul_obj = obj_path.string();
            nul_obj.push_back('\0');
            nul_obj.append(".extra");
            const LinkResult nul_obj_res = TelosLlvmBackend::link_executable(nul_obj, out_dummy);
            CHECK(!nul_obj_res.ok);
            CHECK(!nul_obj_res.error.empty());

            std::string nul_exe = out_dummy;
            nul_exe.push_back('\0');
            nul_exe.append(".extra");
            const LinkResult nul_exe_res =
                TelosLlvmBackend::link_executable(obj_path.string(), nul_exe);
            CHECK(!nul_exe_res.ok);
            CHECK(!nul_exe_res.error.empty());

            const LinkResult empty_obj = TelosLlvmBackend::link_executable("", out_dummy);
            CHECK(!empty_obj.ok);
            const LinkResult empty_exe = TelosLlvmBackend::link_executable(obj_path.string(), "");
            CHECK(!empty_exe.ok);
        }
    }

    // 3c. Internal helper named "foo" preceding export_c function named "foo" MUST NOT steal @foo!
    {
        TelosModule collision_mod;
        collision_mod.ir_version = 1;
        collision_mod.module_name = "foo_collision";

        // Internal helper declared FIRST with name "foo"
        FuncDecl internal_foo;
        internal_foo.id = "fn:internal_foo";
        internal_foo.name = "foo";
        internal_foo.export_c = false;
        internal_foo.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        internal_foo.ret_type = TelosType{TypeKind::I32};
        internal_foo.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Mul, Expr::make_var("x"), Expr::make_i32(2))});
        collision_mod.functions.push_back(std::move(internal_foo));

        // Exported C ABI function declared SECOND, also named "foo", calling internal helper by ID
        FuncDecl export_foo;
        export_foo.id = "fn:export_foo";
        export_foo.name = "foo";
        export_foo.export_c = true;
        export_foo.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        export_foo.ret_type = TelosType{TypeKind::I32};
        export_foo.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add,
            Expr::make_call("fn:internal_foo", {Expr::make_var("x")}),
            Expr::make_i32(2))});
        collision_mod.functions.push_back(std::move(export_foo));

        const auto ver = TelosVerifier::verify(collision_mod);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const CodegenResult ir = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
            CHECK(ir.ok);
            CHECK(ir.llvm_ir.find("define i32 @foo(") != std::string::npos);
            CHECK(ir.llvm_ir.find("define internal i32 @\"__telos_internal_fn:internal_foo\"") !=
                  std::string::npos);

            const auto obj_path = tmp.dir / "foo_collision.o";
            const auto hdr_path = tmp.dir / "foo_collision.h";
            const auto c_path = tmp.dir / "foo_harness.c";
            const auto exe_path = tmp.dir / "foo_harness";

            CHECK(TelosLlvmBackend::emit_object(
                      *ver.verified, obj_path.string(), CodegenOptions{.opt_level = OptLevel::O2})
                      .ok);
            const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
            CHECK(hdr.find("int32_t foo(int32_t x);") != std::string::npos);
            CHECK(write_text_file(hdr_path, hdr));
            CHECK(write_text_file(
                c_path,
                "#include \"foo_collision.h\"\n"
                "int main(void) { return (int)foo(20); }\n"));

            const ProcResult cc_res = spawn_process(
                {"cc", "-Wall", "-Wextra", "-Werror", c_path.string(), obj_path.string(), "-o", exe_path.string()},
                true);
            if (cc_res.exit_code != 0) {
                std::cerr << "foo_collision cc stderr: " << cc_res.stderr_data << "\n";
            }
            CHECK(cc_res.spawned && cc_res.exit_code == 0);

            const ProcResult run_res = spawn_process({exe_path.string()}, false);
            CHECK(run_res.spawned && run_res.exit_code == 42);
        }
    }
}

// ============================================================================
// Test 4: MANDATORY MILESTONE 1 GATING STEP — 3-Layer Clang-18 vs. Telos Parity
// ============================================================================

void test_clang_vs_telos_parity() {
    using namespace telos;
    using namespace dendron::synth;

    TempDirGuard tmp("telos_parity_gate");

    const auto clang_cpp = tmp.dir / "hello_clang.cpp";
    const auto clang_o = tmp.dir / "hello_clang.o";
    const auto clang_exe = tmp.dir / "hello_clang";

    const auto telos_o = tmp.dir / "hello_telos.o";
    const auto telos_exe = tmp.dir / "hello_telos";

    // --- Baseline (clang-18) ---
    const char* baseline_cpp =
        "extern \"C\" int puts(const char*);\n"
        "int main() { puts(\"Hello, World!\"); return 0; }\n";
    CHECK(write_text_file(clang_cpp, baseline_cpp));

    const ProcResult clang_compile = spawn_process(
        {
            "clang-18",
            "-O2",
            "-fPIC",
            "-fno-exceptions",
            "-fno-rtti",
            "-fno-asynchronous-unwind-tables",
            "-c",
            clang_cpp.string(),
            "-o",
            clang_o.string(),
        },
        true);
    if (clang_compile.exit_code != 0) {
        std::cerr << "clang-18 stderr: " << clang_compile.stderr_data << "\n";
    }
    CHECK(clang_compile.spawned);
    CHECK(clang_compile.exit_code == 0);

    const LinkResult clang_link =
        TelosLlvmBackend::link_executable(clang_o.string(), clang_exe.string());
    if (!clang_link.ok) {
        std::cerr << "clang link error: " << clang_link.error << "\n";
    }
    CHECK(clang_link.ok);

    // --- Candidate (Telos pure graph, ZERO C/C++ source) ---
    const std::string canonical_sexpr = encode_sexpr(make_hello_world_module());
    const auto decoded = decode_sexpr(canonical_sexpr);
    CHECK(decoded.ok);
    if (!decoded.ok) {
        return;
    }

    const auto ver = TelosVerifier::verify(decoded.value);
    CHECK(ver.ok && ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const CodegenResult telos_obj = TelosLlvmBackend::emit_object(
        *ver.verified,
        telos_o.string(),
        CodegenOptions{.opt_level = OptLevel::O2});
    if (!telos_obj.ok) {
        std::cerr << "telos emit_object error: " << telos_obj.error << "\n";
    }
    CHECK(telos_obj.ok);

    const LinkResult telos_link =
        TelosLlvmBackend::link_executable(telos_o.string(), telos_exe.string());
    if (!telos_link.ok) {
        std::cerr << "telos link error: " << telos_link.error << "\n";
    }
    CHECK(telos_link.ok);

    // --- Layer 1: Runtime Parity ---
    const ProcResult run_clang = spawn_process({clang_exe.string()}, false);
    const ProcResult run_telos = spawn_process({telos_exe.string()}, false);

    CHECK(run_clang.spawned && run_telos.spawned);
    CHECK(run_clang.exit_code == 0);
    CHECK(run_telos.exit_code == 0);
    CHECK(run_clang.stderr_data.empty());
    CHECK(run_telos.stderr_data.empty());
    CHECK(run_clang.stdout_data == "Hello, World!\n");
    CHECK(run_telos.stdout_data == "Hello, World!\n");
    CHECK(run_telos.stdout_data == run_clang.stdout_data);
    CHECK(run_telos.stdout_data.size() == 14);

    // --- Layer 2: Bit-for-Bit .text and .rodata.str1.1 Parity ---
    const auto clang_text_path = tmp.dir / "clang.text";
    const auto telos_text_path = tmp.dir / "telos.text";
    const auto clang_rodata_path = tmp.dir / "clang.rodata";
    const auto telos_rodata_path = tmp.dir / "telos.rodata";

    CHECK(spawn_process({"objcopy", "-O", "binary", "--only-section=.text",
                         clang_o.string(), clang_text_path.string()}, true).exit_code == 0);
    CHECK(spawn_process({"objcopy", "-O", "binary", "--only-section=.text",
                         telos_o.string(), telos_text_path.string()}, true).exit_code == 0);
    CHECK(spawn_process({"objcopy", "-O", "binary", "--only-section=.rodata.str1.1",
                         clang_o.string(), clang_rodata_path.string()}, true).exit_code == 0);
    CHECK(spawn_process({"objcopy", "-O", "binary", "--only-section=.rodata.str1.1",
                         telos_o.string(), telos_rodata_path.string()}, true).exit_code == 0);

    const std::vector<uint8_t> text_clang = read_binary_file(clang_text_path);
    const std::vector<uint8_t> text_telos = read_binary_file(telos_text_path);
    const std::vector<uint8_t> rodata_clang = read_binary_file(clang_rodata_path);
    const std::vector<uint8_t> rodata_telos = read_binary_file(telos_rodata_path);

    const std::string sha256_text_clang = sha256_hex(std::span<const uint8_t>(text_clang));
    const std::string sha256_text_telos = sha256_hex(std::span<const uint8_t>(text_telos));
    const std::string sha256_rodata_clang = sha256_hex(std::span<const uint8_t>(rodata_clang));
    const std::string sha256_rodata_telos = sha256_hex(std::span<const uint8_t>(rodata_telos));

    std::cout << "[PARITY GATE] .text   clang-18 (" << text_clang.size()
              << " bytes) sha256=" << sha256_text_clang << "\n";
    std::cout << "[PARITY GATE] .text   telos    (" << text_telos.size()
              << " bytes) sha256=" << sha256_text_telos << "\n";
    std::cout << "[PARITY GATE] .rodata clang-18 (" << rodata_clang.size()
              << " bytes) sha256=" << sha256_rodata_clang << "\n";
    std::cout << "[PARITY GATE] .rodata telos    (" << rodata_telos.size()
              << " bytes) sha256=" << sha256_rodata_telos << "\n";

    CHECK(!text_clang.empty());
    CHECK(text_telos == text_clang);
    CHECK(sha256_text_telos == sha256_text_clang);

    CHECK(!rodata_clang.empty());
    CHECK(rodata_telos == rodata_clang);
    CHECK(sha256_rodata_telos == sha256_rodata_clang);

    // --- Layer 3: Zero-Human-Review Proof Advantage ---
    CHECK(ver.verified->report().uninit_warnings == 0);
    CHECK(ver.verified->report().dead_branches == 0);
    CHECK(ver.verified->report().unreferenced_internal_symbols == 0);
    CHECK(ver.verified->certificate().validated == true);
    CHECK(ver.verified->certificate().z3_status == ProofCheckStatus::Proven);

    SynthesisRegistry registry;
    register_telos_synth_profile(registry);
    SynthesisPipeline pipeline(registry);
    HmacSha256Sealer sealer("telos-parity-key", "telos-parity-secret-key-0123456789");
    CHECK(sealer.valid());

    SynthesisRequest req;
    req.profile_name = std::string(kTelosSynthProfileName);
    req.payload_json = canonical_sexpr;
    req.author_id = "agent:telos-parity-gate";

    const SynthesisResult synth_res = pipeline.verify_and_package(req, sealer, 1700000000100LL);
    CHECK(synth_res.ok == true);
    CHECK(synth_res.keyed_seal == true);
}

// ============================================================================
// Test 5: Proof-Powered LLVM IR Attributes (nsw, noalias/nonnull, readonly,
//         inbounds GEP, memory(none)/willreturn/nounwind, -O3 & custom --cpu)
// ============================================================================

void test_proof_powered_ir_attributes() {
    using namespace telos;

    TempDirGuard tmp("telos_proof_attrs_test");

    // 5a. Verified Pure overflow-proved function + mut_ref/ref borrows + slice loop
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "proof_attrs_mod";

        StructDecl point_sd;
        point_sd.name = "Point";
        point_sd.fields = {
            FieldDecl{"x", TelosType{TypeKind::I32}},
            FieldDecl{"y", TelosType{TypeKind::I32}},
        };
        mod.structs.push_back(std::move(point_sd));

        // 1. add_safe(a: i32, b: i32) -> i32 (Pure, overflow-proved via requires)
        {
            FuncDecl fn;
            fn.id = "fn:add_safe";
            fn.name = "add_safe";
            fn.export_c = true;
            fn.effects = EffectBits::Pure;
            fn.params = {
                ParamDecl{"a", TelosType{TypeKind::I32}},
                ParamDecl{"b", TelosType{TypeKind::I32}},
            };
            fn.ret_type = TelosType{TypeKind::I32};
            fn.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("a"), Expr::make_i32(-1000)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("a"), Expr::make_i32(1000))));
            fn.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("b"), Expr::make_i32(-1000)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("b"), Expr::make_i32(1000))));
            fn.body.push_back(Stmt::Return{
                Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b"))});
            mod.functions.push_back(std::move(fn));
        }

        // 2. translate_point(p: mut_ref<Point>, dx: i32) -> void
        {
            FuncDecl fn;
            fn.id = "fn:translate_point";
            fn.name = "translate_point";
            fn.export_c = true;
            fn.effects = EffectBits::WriteMem;
            fn.params = {
                ParamDecl{"p", TelosType::make_mut_ref(TelosType::make_struct("Point"))},
                ParamDecl{"dx", TelosType{TypeKind::I32}},
            };
            fn.ret_type = TelosType{TypeKind::Void};
            fn.body.push_back(Stmt::make_field_set(
                "p",
                "x",
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("p"), "x"),
                    Expr::make_var("dx"))));
            mod.functions.push_back(std::move(fn));
        }

        // 3. read_point_x(p: ref<Point>) -> i32
        {
            FuncDecl fn;
            fn.id = "fn:read_point_x";
            fn.name = "read_point_x";
            fn.export_c = true;
            fn.effects = EffectBits::Pure;
            fn.params = {
                ParamDecl{"p", TelosType::make_ref(TelosType::make_struct("Point"))},
            };
            fn.ret_type = TelosType{TypeKind::I32};
            fn.body.push_back(
                Stmt::Return{Expr::make_field_get(Expr::make_var("p"), "x")});
            mod.functions.push_back(std::move(fn));
        }

        // 4. count_pos(s: slice<i32>) -> i64 (bounds-proved loop with inbounds GEP)
        {
            FuncDecl fn;
            fn.id = "fn:count_pos";
            fn.name = "count_pos";
            fn.export_c = true;
            fn.effects = EffectBits::Pure;
            fn.params = {
                ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})},
            };
            fn.ret_type = TelosType{TypeKind::I64};
            fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
            fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I64}, Expr::make_i64(0)});

            std::vector<Expr> invs;
            invs.push_back(Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
                Expr::make_binary(
                    BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")))));
            invs.push_back(Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("acc")),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("acc"), Expr::make_var("i"))));

            std::vector<Stmt> body;
            body.push_back(Stmt::Let{
                "v",
                TelosType{TypeKind::I32},
                Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i")),
            });
            Stmt::If if_pos;
            if_pos.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("v"), Expr::make_i32(0));
            if_pos.then_body.push_back(Stmt::Assign{
                "acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i64(1))});
            body.push_back(std::move(if_pos));
            body.push_back(Stmt::Assign{
                "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

            fn.body.push_back(Stmt::make_while(
                Expr::make_binary(
                    BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
                std::move(invs),
                Expr::make_binary(
                    BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i")),
                std::move(body)));
            fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
            mod.functions.push_back(std::move(fn));
        }

        const auto ver = TelosVerifier::verify(mod);
        if (!ver.ok) {
            for (const auto& d : ver.diagnostics) {
                std::cerr << "proof_attrs verify diag: " << d.code << " @ " << d.json_path
                          << ": " << d.message << "\n";
            }
        }
        CHECK(ver.ok && ver.verified.has_value());
        if (!ver.verified.has_value()) {
            return;
        }
        CHECK(ver.report.slice_bounds_proved >= 1);

        // Emit -O0 IR to inspect exact proof-derived IR attributes before optimization
        const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
            *ver.verified, CodegenOptions{.opt_level = OptLevel::O0, .emit_node_metadata = false});
        if (!ir_o0.ok) {
            std::cerr << "proof_attrs emit_ir -O0 error: " << ir_o0.error << "\n";
        }
        CHECK(ir_o0.ok);

        const std::string& ir = ir_o0.llvm_ir;

        // 1. add_safe: overflow-proved -> `add nsw i32` + Pure terminating -> memory(none), willreturn, nounwind
        const auto add_pos = ir.find("define i32 @add_safe(");
        CHECK(add_pos != std::string::npos);
        if (add_pos != std::string::npos) {
            const auto add_end = ir.find("\n}\n", add_pos);
            const std::string add_body = ir.substr(add_pos, add_end - add_pos);
            CHECK(add_body.find("add nsw i32") != std::string::npos);
            // Extract attribute group #N on define line
            const auto line_end = ir.find('\n', add_pos);
            const std::string def_line = ir.substr(add_pos, line_end - add_pos);
            const auto hash_pos = def_line.find('#');
            CHECK(hash_pos != std::string::npos);
            if (hash_pos != std::string::npos) {
                const auto sp_pos = def_line.find(' ', hash_pos);
                const std::string attr_ref =
                    def_line.substr(hash_pos, sp_pos == std::string::npos ? std::string::npos : sp_pos - hash_pos);
                const auto attr_def_pos = ir.find("attributes " + attr_ref + " =");
                CHECK(attr_def_pos != std::string::npos);
                if (attr_def_pos != std::string::npos) {
                    const auto attr_line_end = ir.find('\n', attr_def_pos);
                    const std::string attr_line = ir.substr(attr_def_pos, attr_line_end - attr_def_pos);
                    CHECK(attr_line.find("nounwind") != std::string::npos);
                    CHECK(attr_line.find("willreturn") != std::string::npos);
                    CHECK(attr_line.find("memory(none)") != std::string::npos ||
                          attr_line.find("readnone") != std::string::npos);
                }
            }
        }

        // 2. translate_point: mut_ref<Point> has noalias + nonnull, and unproved add does NOT emit nsw!
        const auto tr_pos = ir.find("define void @translate_point(");
        CHECK(tr_pos != std::string::npos);
        if (tr_pos != std::string::npos) {
            const auto line_end = ir.find('\n', tr_pos);
            const std::string def_line = ir.substr(tr_pos, line_end - tr_pos);
            CHECK(def_line.find("noalias") != std::string::npos);
            CHECK(def_line.find("nonnull") != std::string::npos);
            const auto tr_end = ir.find("\n}\n", tr_pos);
            const std::string tr_body = ir.substr(tr_pos, tr_end - tr_pos);
            CHECK(tr_body.find("add i32") != std::string::npos);
            CHECK(tr_body.find("add nsw i32") == std::string::npos);
        }

        // 3. read_point_x: ref<Point> has readonly + nonnull
        const auto rd_pos = ir.find("define i32 @read_point_x(");
        CHECK(rd_pos != std::string::npos);
        if (rd_pos != std::string::npos) {
            const auto line_end = ir.find('\n', rd_pos);
            const std::string def_line = ir.substr(rd_pos, line_end - rd_pos);
            CHECK(def_line.find("readonly") != std::string::npos);
            CHECK(def_line.find("nonnull") != std::string::npos);
        }

        // 4. count_pos: getelementptr inbounds + zero trap/panic calls!
        const auto sl_pos = ir.find("define i64 @count_pos(");
        CHECK(sl_pos != std::string::npos);
        if (sl_pos != std::string::npos) {
            const auto sl_end = ir.find("\n}\n", sl_pos);
            const std::string sl_body = ir.substr(sl_pos, sl_end - sl_pos);
            CHECK(sl_body.find("getelementptr inbounds") != std::string::npos);
            CHECK(sl_body.find("llvm.trap") == std::string::npos);
            CHECK(sl_body.find("abort") == std::string::npos);
        }

        // 5. OptLevel::O3 + custom --cpu emits valid IR and object file
        const auto o3_obj = tmp.dir / "proof_attrs_o3.o";
        const CodegenResult o3_res = TelosLlvmBackend::emit_object(
            *ver.verified,
            o3_obj.string(),
            CodegenOptions{.cpu = "x86-64-v2", .opt_level = OptLevel::O3});
        if (!o3_res.ok) {
            std::cerr << "O3 emit_object error: " << o3_res.error << "\n";
        }
        CHECK(o3_res.ok);
        CHECK(std::filesystem::exists(o3_obj));
        CHECK(o3_res.llvm_ir.find("\"target-cpu\"=\"x86-64-v2\"") != std::string::npos);
    }

    // 5b. Unproved function (strict_overflow_checks = false) MUST NOT emit nsw!
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "unproved_wrap_mod";

        FuncDecl fn;
        fn.id = "fn:add_wrap";
        fn.name = "add_wrap";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b"))});
        mod.functions.push_back(std::move(fn));

        TelosVerifyOptions vopts;
        vopts.strict_overflow_checks = false;
        const auto ver = TelosVerifier::verify(mod, vopts);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const CodegenResult ir = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
            CHECK(ir.ok);
            CHECK(ir.llvm_ir.find("add i32") != std::string::npos);
            CHECK(ir.llvm_ir.find("add nsw i32") == std::string::npos);
        }
    }

    // 5c. Transitive unproved while loop MUST suppress `willreturn` on caller!
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "transitive_while_mod";

        // Helper with a while loop (unproved when verify_contracts = false)
        {
            FuncDecl loop_fn;
            loop_fn.id = "fn:unproved_loop";
            loop_fn.name = "unproved_loop";
            loop_fn.export_c = true;
            loop_fn.effects = EffectBits::Pure;
            loop_fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
            loop_fn.ret_type = TelosType{TypeKind::I32};
            loop_fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
            loop_fn.body.push_back(Stmt::make_while(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
                {},
                std::nullopt,
                {Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1))}}));
            loop_fn.body.push_back(Stmt::Return{Expr::make_var("i")});
            mod.functions.push_back(std::move(loop_fn));
        }

        // Loop-free Pure wrapper calling fn:unproved_loop
        {
            FuncDecl wrap_fn;
            wrap_fn.id = "fn:call_unproved_loop";
            wrap_fn.name = "call_unproved_loop";
            wrap_fn.export_c = true;
            wrap_fn.effects = EffectBits::Pure;
            wrap_fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
            wrap_fn.ret_type = TelosType{TypeKind::I32};
            wrap_fn.body.push_back(
                Stmt::Return{Expr::make_call("fn:unproved_loop", {Expr::make_var("n")})});
            mod.functions.push_back(std::move(wrap_fn));
        }

        // Independent loop-free Pure function (should STILL get willreturn!)
        {
            FuncDecl leaf_fn;
            leaf_fn.id = "fn:pure_leaf";
            leaf_fn.name = "pure_leaf";
            leaf_fn.export_c = true;
            leaf_fn.effects = EffectBits::Pure;
            leaf_fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
            leaf_fn.ret_type = TelosType{TypeKind::I32};
            leaf_fn.body.push_back(Stmt::Return{Expr::make_var("x")});
            mod.functions.push_back(std::move(leaf_fn));
        }

        TelosVerifyOptions vopts;
        vopts.verify_contracts = false;
        const auto ver = TelosVerifier::verify(mod, vopts);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const CodegenResult ir = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.opt_level = OptLevel::O0, .emit_node_metadata = false});
            CHECK(ir.ok);

            auto fn_attr_line = [&](const std::string& def_prefix) -> std::string {
                const auto pos = ir.llvm_ir.find(def_prefix);
                if (pos == std::string::npos) return {};
                const auto line_end = ir.llvm_ir.find('\n', pos);
                const std::string def_line = ir.llvm_ir.substr(pos, line_end - pos);
                const auto hash_pos = def_line.find('#');
                if (hash_pos == std::string::npos) return {};
                const auto sp_pos = def_line.find(' ', hash_pos);
                const std::string attr_ref = def_line.substr(
                    hash_pos, sp_pos == std::string::npos ? std::string::npos : sp_pos - hash_pos);
                const auto apos = ir.llvm_ir.find("attributes " + attr_ref + " =");
                if (apos == std::string::npos) return {};
                const auto aend = ir.llvm_ir.find('\n', apos);
                return ir.llvm_ir.substr(apos, aend - apos);
            };

            const std::string loop_attrs = fn_attr_line("define i32 @unproved_loop(");
            const std::string wrap_attrs = fn_attr_line("define i32 @call_unproved_loop(");
            const std::string leaf_attrs = fn_attr_line("define i32 @pure_leaf(");

            CHECK(!loop_attrs.empty());
            CHECK(loop_attrs.find("willreturn") == std::string::npos);
            CHECK(!wrap_attrs.empty());
            CHECK(wrap_attrs.find("willreturn") == std::string::npos);
            CHECK(!leaf_attrs.empty());
            CHECK(leaf_attrs.find("willreturn") != std::string::npos);
            CHECK(leaf_attrs.find("memory(none)") != std::string::npos ||
                  leaf_attrs.find("readnone") != std::string::npos);
        }
    }
}

// ============================================================================
// Test 6: Full C ABI Header Emission for v0.3 Types (Zero-Warning C11)
// ============================================================================

void test_c_abi_header_v3_types() {
    using namespace telos;

    TempDirGuard tmp("telos_c_hdr_v3_test");

    TelosModule mod;
    mod.ir_version = 3;
    mod.module_name = "v3_hdr_mod";

    // Declare Rect BEFORE Point to verify topological ordering in emitted header!
    StructDecl rect_sd;
    rect_sd.name = "Rect";
    rect_sd.fields = {
        FieldDecl{"origin", TelosType::make_struct("Point")},
        FieldDecl{"size", TelosType::make_struct("Point")},
    };
    mod.structs.push_back(std::move(rect_sd));

    StructDecl point_sd;
    point_sd.name = "Point";
    point_sd.fields = {
        FieldDecl{"x", TelosType{TypeKind::I32}},
        FieldDecl{"y", TelosType{TypeKind::I32}},
    };
    mod.structs.push_back(std::move(point_sd));

    // Payload enum
    EnumDecl status_ed;
    status_ed.name = "Status";
    status_ed.variants = {
        VariantDecl{"Ok", std::nullopt},
        VariantDecl{"Fail", TelosType{TypeKind::I32}},
    };
    mod.enums.push_back(std::move(status_ed));

    // Unit-only enum (must NOT emit an empty C union!)
    EnumDecl color_ed;
    color_ed.name = "Color";
    color_ed.variants = {
        VariantDecl{"Red", std::nullopt},
        VariantDecl{"Green", std::nullopt},
        VariantDecl{"Blue", std::nullopt},
    };
    mod.enums.push_back(std::move(color_ed));

    // Exported function exercising Struct, Enum, Result, Slice, Ref, MutRef, Own, Handle
    {
        FuncDecl fn;
        fn.id = "fn:api_demo";
        fn.name = "api_demo";
        fn.export_c = true;
        fn.effects = EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"r", TelosType::make_ref(TelosType::make_struct("Rect"))},
            ParamDecl{"p", TelosType::make_mut_ref(TelosType::make_struct("Point"))},
            ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})},
            ParamDecl{"c", TelosType::make_enum("Color")},
            ParamDecl{"st", TelosType::make_enum("Status")},
            ParamDecl{"owned", TelosType::make_own(TelosType::make_struct("Point"))},
            ParamDecl{"fh", TelosType::make_handle("File")},
        };
        fn.ret_type = TelosType::make_result(TelosType{TypeKind::I32}, TelosType{TypeKind::I32});
        fn.body.push_back(Stmt::make_field_set(
            "p", "x", Expr::make_field_get(Expr::make_var("owned"), "x")));
        fn.body.push_back(Stmt::Return{Expr::make_ok(
            TelosType{TypeKind::I32},
            TelosType{TypeKind::I32},
            Expr::make_field_get(Expr::make_field_get(Expr::make_var("r"), "origin"), "x"))});
        mod.functions.push_back(std::move(fn));
    }

    const auto ver = TelosVerifier::verify(mod);
    if (!ver.ok) {
        for (const auto& d : ver.diagnostics) {
            std::cerr << "c_hdr_v3 verify diag: " << d.code << " @ " << d.json_path
                      << ": " << d.message << "\n";
        }
    }
    CHECK(ver.ok && ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
    CHECK(hdr.find("#include <stdbool.h>") != std::string::npos);
    CHECK(hdr.find("#include <stdint.h>") != std::string::npos);
    CHECK(hdr.find("#include <stddef.h>") != std::string::npos);
    CHECK(hdr.find("typedef void* File;") != std::string::npos);
    CHECK(hdr.find("} Point;") != std::string::npos);
    CHECK(hdr.find("} Rect;") != std::string::npos);
    // Point MUST be defined before Rect!
    CHECK(hdr.find("} Point;") < hdr.find("} Rect;"));
    CHECK(hdr.find("enum Status_Tag") != std::string::npos);
    CHECK(hdr.find("Status_Ok = 0") != std::string::npos);
    CHECK(hdr.find("Status_Fail = 1") != std::string::npos);
    CHECK(hdr.find("} Status;") != std::string::npos);
    CHECK(hdr.find("enum Color_Tag") != std::string::npos);
    CHECK(hdr.find("} Color;") != std::string::npos);
    CHECK(hdr.find("telos_result_i32_i32") != std::string::npos);
    CHECK(hdr.find("telos_slice_i32") != std::string::npos);
    CHECK(hdr.find("const int32_t* data;") != std::string::npos);
    CHECK(hdr.find("#ifndef TELOS_RESTRICT") != std::string::npos);
    CHECK(hdr.find("const Rect* r") != std::string::npos);
    CHECK(hdr.find("Point* TELOS_RESTRICT p") != std::string::npos);
    CHECK(hdr.find("Point owned") != std::string::npos);
    CHECK(hdr.find("File fh") != std::string::npos);

    // Compile under BOTH cc and clang-18 with -std=c11 -Wall -Wextra -Werror!
    const auto hdr_path = tmp.dir / "v3_hdr.h";
    const auto c_path = tmp.dir / "check_hdr.c";
    const auto obj_cc = tmp.dir / "check_cc.o";
    const auto obj_clang = tmp.dir / "check_clang.o";

    CHECK(write_text_file(hdr_path, hdr));
    CHECK(write_text_file(
        c_path,
        "#include \"v3_hdr.h\"\n"
        "int check_types(void) {\n"
        "    Point p = {1, 2};\n"
        "    Rect r = {p, {3, 4}};\n"
        "    Color c = {Color_Green};\n"
        "    Status st = {Status_Fail, {.Fail = 9}};\n"
        "    int32_t arr[2] = {10, 20};\n"
        "    telos_slice_i32 sl = {arr, 2};\n"
        "    telos_result_i32_i32 res = {0, {.ok = 42}};\n"
        "    File f = NULL;\n"
        "    (void)r; (void)c; (void)st; (void)sl; (void)f;\n"
        "    return (int)res.payload.ok;\n"
        "}\n"));

    const ProcResult cc_chk = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-c", c_path.string(), "-o", obj_cc.string()},
        true);
    if (cc_chk.exit_code != 0) {
        std::cerr << "v3_hdr cc stderr:\n" << cc_chk.stderr_data << "\nHeader:\n" << hdr << "\n";
    }
    CHECK(cc_chk.spawned && cc_chk.exit_code == 0);

    const ProcResult clang_chk = spawn_process(
        {"clang-18", "-std=c11", "-Wall", "-Wextra", "-Werror", "-c", c_path.string(), "-o", obj_clang.string()},
        true);
    if (clang_chk.exit_code != 0) {
        std::cerr << "v3_hdr clang-18 stderr:\n" << clang_chk.stderr_data << "\nHeader:\n" << hdr << "\n";
    }
    CHECK(clang_chk.spawned && clang_chk.exit_code == 0);

    // 6b. Self-referential EnumDecl (`enum Tree { Leaf(i32), Branch(slice<Tree>) }`)
    //     and mutually recursive Struct/Enum through Slice MUST emit valid C11 without crashing!
    {
        TelosModule rmod;
        rmod.ir_version = 3;
        rmod.module_name = "recursive_enum_hdr_mod";

        EnumDecl tree_ed;
        tree_ed.name = "Tree";
        tree_ed.variants = {
            VariantDecl{"Leaf", TelosType{TypeKind::I32}},
            VariantDecl{"Branch", TelosType::make_slice(TelosType::make_enum("Tree"))},
        };
        rmod.enums.push_back(std::move(tree_ed));

        // Mutual recursion: struct MutA { bs: slice<MutB> } <-> enum MutB { Wrap(MutA) }
        StructDecl mut_a;
        mut_a.name = "MutA";
        mut_a.fields = {FieldDecl{"bs", TelosType::make_slice(TelosType::make_enum("MutB"))}};
        rmod.structs.push_back(std::move(mut_a));

        EnumDecl mut_b;
        mut_b.name = "MutB";
        mut_b.variants = {VariantDecl{"Wrap", TelosType::make_struct("MutA")}};
        rmod.enums.push_back(std::move(mut_b));

        // Mutual recursion reverse: enum MutE { Kids(slice<MutS>) } <-> struct MutS { e: MutE }
        EnumDecl mut_e;
        mut_e.name = "MutE";
        mut_e.variants = {
            VariantDecl{"Empty", std::nullopt},
            VariantDecl{"Kids", TelosType::make_slice(TelosType::make_struct("MutS"))},
        };
        rmod.enums.push_back(std::move(mut_e));

        StructDecl mut_s;
        mut_s.name = "MutS";
        mut_s.fields = {FieldDecl{"e", TelosType::make_enum("MutE")}};
        rmod.structs.push_back(std::move(mut_s));

        FuncDecl fn;
        fn.id = "fn:tree_root_val";
        fn.name = "tree_root_val";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {
            ParamDecl{"t", TelosType::make_enum("Tree")},
            ParamDecl{"a", TelosType::make_struct("MutA")},
            ParamDecl{"e", TelosType::make_enum("MutE")},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        std::vector<MatchArm> arms;
        arms.push_back(MatchArm{"Leaf", std::string("v"), {Stmt::Return{Expr::make_var("v")}}});
        arms.push_back(MatchArm{"Branch", std::string("kids"), {Stmt::Return{Expr::make_i32(0)}}});
        fn.body.push_back(Stmt::make_match(Expr::make_var("t"), std::move(arms)));
        rmod.functions.push_back(std::move(fn));

        const auto rver = TelosVerifier::verify(rmod);
        if (!rver.ok) {
            for (const auto& d : rver.diagnostics) {
                std::cerr << "recursive_enum verify diag: " << d.code << " @ " << d.json_path
                          << ": " << d.message << "\n";
            }
        }
        CHECK(rver.ok && rver.verified.has_value());
        if (rver.verified.has_value()) {
            const CodegenResult rir = TelosLlvmBackend::emit_ir(
                *rver.verified, CodegenOptions{.opt_level = OptLevel::O2});
            CHECK(rir.ok);

            const std::string rhdr = TelosLlvmBackend::emit_c_header(*rver.verified);
            CHECK(rhdr.find("typedef struct Tree Tree;") != std::string::npos);
            CHECK(rhdr.find("telos_slice_E4_Tree") != std::string::npos);
            CHECK(rhdr.find("struct Tree {") != std::string::npos);

            const auto rhdr_path = tmp.dir / "rec_tree.h";
            const auto rc_path = tmp.dir / "check_rec_tree.c";
            const auto robj_cc = tmp.dir / "check_rec_cc.o";
            const auto robj_clang = tmp.dir / "check_rec_clang.o";
            CHECK(write_text_file(rhdr_path, rhdr));
            CHECK(write_text_file(
                rc_path,
                "#include \"rec_tree.h\"\n"
                "int check_rec(void) {\n"
                "    Tree leaf = {Tree_Leaf, {.Leaf = 7}};\n"
                "    telos_slice_E4_Tree kids = {&leaf, 1};\n"
                "    Tree branch = {Tree_Branch, {.Branch = kids}};\n"
                "    MutA a = {{NULL, 0}};\n"
                "    MutB b = {MutB_Wrap, {.Wrap = a}};\n"
                "    MutE e = {MutE_Empty, {.Kids = {NULL, 0}}};\n"
                "    MutS s = {e};\n"
                "    (void)branch; (void)b; (void)s;\n"
                "    return (int)leaf.payload.Leaf;\n"
                "}\n"));

            const ProcResult rcc = spawn_process(
                {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-c",
                 rc_path.string(), "-o", robj_cc.string()},
                true);
            if (rcc.exit_code != 0) {
                std::cerr << "rec_tree cc stderr:\n" << rcc.stderr_data << "\nHeader:\n" << rhdr << "\n";
            }
            CHECK(rcc.spawned && rcc.exit_code == 0);

            const ProcResult rclang = spawn_process(
                {"clang-18", "-std=c11", "-Wall", "-Wextra", "-Werror", "-c",
                 rc_path.string(), "-o", robj_clang.string()},
                true);
            if (rclang.exit_code != 0) {
                std::cerr << "rec_tree clang-18 stderr:\n" << rclang.stderr_data << "\nHeader:\n" << rhdr << "\n";
            }
            CHECK(rclang.spawned && rclang.exit_code == 0);
        }
    }
}

// ============================================================================
// Test 7: Native AOT v0.3 C-Harness Parity vs. clang-18 -O2
//         (Slice<i32>, Struct, MutRef, Ref, Result<i32,i32>, Enum+Match,
//          >16-byte sret/byval Struct, local Borrow/BorrowMut/Deref/DerefAssign,
//          and -O3 object emission)
// ============================================================================

void test_native_aot_v3_c_harness_parity() {
    using namespace telos;

    TempDirGuard tmp("telos_v3_native_parity");

    TelosModule mod;
    mod.ir_version = 3;
    mod.module_name = "v3_native_lib";

    // Struct Point { i32 x; i32 y; } (8 bytes -> x86-64 i64 coercion)
    {
        StructDecl sd;
        sd.name = "Point";
        sd.fields = {
            FieldDecl{"x", TelosType{TypeKind::I32}},
            FieldDecl{"y", TelosType{TypeKind::I32}},
        };
        mod.structs.push_back(std::move(sd));
    }

    // Struct BigTriplet { i64 a; i64 b; i64 c; } (24 bytes -> x86-64 sret / byval!)
    {
        StructDecl sd;
        sd.name = "BigTriplet";
        sd.fields = {
            FieldDecl{"a", TelosType{TypeKind::I64}},
            FieldDecl{"b", TelosType{TypeKind::I64}},
            FieldDecl{"c", TelosType{TypeKind::I64}},
        };
        mod.structs.push_back(std::move(sd));
    }

    // Enum Shape { Unit, Circle(i32), Box(Point) } (12 bytes -> x86-64 {i64, i32} coercion!)
    {
        EnumDecl ed;
        ed.name = "Shape";
        ed.variants = {
            VariantDecl{"Unit", std::nullopt},
            VariantDecl{"Circle", TelosType{TypeKind::I32}},
            VariantDecl{"Box", TelosType::make_struct("Point")},
        };
        mod.enums.push_back(std::move(ed));
    }

    // Unit-only Enum Tag3 { A, B, C } (4 bytes -> x86-64 i32 coercion!)
    {
        EnumDecl ed;
        ed.name = "Tag3";
        ed.variants = {
            VariantDecl{"A", std::nullopt},
            VariantDecl{"B", std::nullopt},
            VariantDecl{"C", std::nullopt},
        };
        mod.enums.push_back(std::move(ed));
    }

    // 1. sum_slice(s: slice<i32>) -> i64
    //    Uses i64 accumulator & i64 index; proved bounds-safe!
    {
        FuncDecl fn;
        fn.id = "fn:sum_slice";
        fn.name = "sum_slice";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType{TypeKind::I64};

        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});

        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(
                BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")))));

        std::vector<Stmt> body;
        body.push_back(Stmt::Assign{
            "acc",
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_var("acc"),
                Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i"))),
        });
        body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i")),
            std::move(body)));
        // Widen to i64? Or return i32! Let's return i32 from sum_slice_i32 and also test i64 slice!
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));
    }

    // 2. sum_slice_i64(s: slice<i64>) -> i64
    {
        FuncDecl fn;
        fn.id = "fn:sum_slice_i64";
        fn.name = "sum_slice_i64";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I64})}};
        fn.ret_type = TelosType{TypeKind::I64};

        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I64}, Expr::make_i64(0)});

        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(
                BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")))));

        std::vector<Stmt> body;
        body.push_back(Stmt::Assign{
            "acc",
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_var("acc"),
                Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i"))),
        });
        body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i")),
            std::move(body)));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));
    }

    // 3. make_point(x: i32, y: i32) -> Point
    {
        FuncDecl fn;
        fn.id = "fn:make_point";
        fn.name = "make_point";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {
            ParamDecl{"x", TelosType{TypeKind::I32}},
            ParamDecl{"y", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType::make_struct("Point");
        fn.body.push_back(Stmt::Return{
            Expr::make_struct_init("Point", {Expr::make_var("x"), Expr::make_var("y")})});
        mod.functions.push_back(std::move(fn));
    }

    // 4. translate_point(p: mut_ref<Point>, dx: i32, dy: i32) -> void
    {
        FuncDecl fn;
        fn.id = "fn:translate_point";
        fn.name = "translate_point";
        fn.export_c = true;
        fn.effects = EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"p", TelosType::make_mut_ref(TelosType::make_struct("Point"))},
            ParamDecl{"dx", TelosType{TypeKind::I32}},
            ParamDecl{"dy", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::make_field_set(
            "p",
            "x",
            Expr::make_binary(
                BinaryOp::Add, Expr::make_field_get(Expr::make_var("p"), "x"), Expr::make_var("dx"))));
        fn.body.push_back(Stmt::make_field_set(
            "p",
            "y",
            Expr::make_binary(
                BinaryOp::Add, Expr::make_field_get(Expr::make_var("p"), "y"), Expr::make_var("dy"))));
        mod.functions.push_back(std::move(fn));
    }

    // 5. read_point_sum(p: ref<Point>) -> i32
    {
        FuncDecl fn;
        fn.id = "fn:read_point_sum";
        fn.name = "read_point_sum";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {ParamDecl{"p", TelosType::make_ref(TelosType::make_struct("Point"))}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add,
            Expr::make_field_get(Expr::make_var("p"), "x"),
            Expr::make_field_get(Expr::make_var("p"), "y"))});
        mod.functions.push_back(std::move(fn));
    }

    // 6. safe_div_result(a: i32, b: i32) -> result<i32, i32>
    {
        FuncDecl fn;
        fn.id = "fn:safe_div_result";
        fn.name = "safe_div_result";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType::make_result(TelosType{TypeKind::I32}, TelosType{TypeKind::I32});
        Stmt::If if_zero;
        if_zero.cond = Expr::make_binary(
            BinaryOp::Or,
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("b"), Expr::make_i32(0)),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::Eq, Expr::make_var("a"), Expr::make_i32(std::numeric_limits<int32_t>::min())),
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("b"), Expr::make_i32(-1))));
        if_zero.then_body.push_back(Stmt::Return{
            Expr::make_err(TelosType{TypeKind::I32}, TelosType{TypeKind::I32}, Expr::make_i32(-1))});
        if_zero.else_body.push_back(Stmt::Return{Expr::make_ok(
            TelosType{TypeKind::I32},
            TelosType{TypeKind::I32},
            Expr::make_binary(BinaryOp::Div, Expr::make_var("a"), Expr::make_var("b")))});
        fn.body.push_back(std::move(if_zero));
        mod.functions.push_back(std::move(fn));
    }

    // 7. unwrap_div_result(r: result<i32, i32>) -> i32 (tests Result Match + by-value arg)
    {
        FuncDecl fn;
        fn.id = "fn:unwrap_div_result";
        fn.name = "unwrap_div_result";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {
            ParamDecl{"r", TelosType::make_result(TelosType{TypeKind::I32}, TelosType{TypeKind::I32})},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        std::vector<MatchArm> arms;
        arms.push_back(MatchArm{"Ok", std::string("v"), {Stmt::Return{Expr::make_var("v")}}});
        arms.push_back(MatchArm{
            "Err",
            std::string("e"),
            {Stmt::Return{Expr::make_binary(BinaryOp::Mul, Expr::make_var("e"), Expr::make_i32(100))}},
        });
        fn.body.push_back(Stmt::make_match(Expr::make_var("r"), std::move(arms)));
        mod.functions.push_back(std::move(fn));
    }

    // 8. make_shape_box(x: i32, y: i32) -> Shape (12-byte Enum returned by value!)
    {
        FuncDecl fn;
        fn.id = "fn:make_shape_box";
        fn.name = "make_shape_box";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {
            ParamDecl{"x", TelosType{TypeKind::I32}},
            ParamDecl{"y", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType::make_enum("Shape");
        fn.body.push_back(Stmt::Return{Expr::make_enum_init(
            "Shape",
            "Box",
            Expr::make_struct_init("Point", {Expr::make_var("x"), Expr::make_var("y")}))});
        mod.functions.push_back(std::move(fn));
    }

    // 9. shape_metric(sh: Shape) -> i32 (12-byte Enum passed by value + exhaustive Match!)
    {
        FuncDecl fn;
        fn.id = "fn:shape_metric";
        fn.name = "shape_metric";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {ParamDecl{"sh", TelosType::make_enum("Shape")}};
        fn.ret_type = TelosType{TypeKind::I32};
        std::vector<MatchArm> arms;
        arms.push_back(MatchArm{"Unit", std::nullopt, {Stmt::Return{Expr::make_i32(1)}}});
        arms.push_back(MatchArm{
            "Circle",
            std::string("r"),
            {Stmt::Return{Expr::make_binary(BinaryOp::Mul, Expr::make_var("r"), Expr::make_i32(2))}},
        });
        arms.push_back(MatchArm{
            "Box",
            std::string("pt"),
            {Stmt::Return{Expr::make_binary(
                BinaryOp::Mul,
                Expr::make_field_get(Expr::make_var("pt"), "x"),
                Expr::make_field_get(Expr::make_var("pt"), "y"))}},
        });
        fn.body.push_back(Stmt::make_match(Expr::make_var("sh"), std::move(arms)));
        mod.functions.push_back(std::move(fn));
    }

    // 10. make_big(a: i64, b: i64, c: i64) -> BigTriplet (24-byte sret!)
    {
        FuncDecl fn;
        fn.id = "fn:make_big";
        fn.name = "make_big";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::I64}},
            ParamDecl{"b", TelosType{TypeKind::I64}},
            ParamDecl{"c", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType::make_struct("BigTriplet");
        fn.body.push_back(Stmt::Return{Expr::make_struct_init(
            "BigTriplet", {Expr::make_var("a"), Expr::make_var("b"), Expr::make_var("c")})});
        mod.functions.push_back(std::move(fn));
    }

    // 11. sum_big(b: BigTriplet) -> i64 (24-byte byval!)
    {
        FuncDecl fn;
        fn.id = "fn:sum_big";
        fn.name = "sum_big";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {ParamDecl{"b", TelosType::make_struct("BigTriplet")}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add,
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_field_get(Expr::make_var("b"), "a"),
                Expr::make_field_get(Expr::make_var("b"), "b")),
            Expr::make_field_get(Expr::make_var("b"), "c"))});
        mod.functions.push_back(std::move(fn));
    }

    // 11b. Telos-to-Telos sret/byval round-trip: make_and_sum_big(a, b, c) -> i64
    {
        FuncDecl fn;
        fn.id = "fn:make_and_sum_big";
        fn.name = "make_and_sum_big";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::I64}},
            ParamDecl{"b", TelosType{TypeKind::I64}},
            ParamDecl{"c", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Let{
            "t",
            TelosType::make_struct("BigTriplet"),
            Expr::make_call("fn:make_big",
                            {Expr::make_var("a"), Expr::make_var("b"), Expr::make_var("c")}),
        });
        fn.body.push_back(
            Stmt::Return{Expr::make_call("fn:sum_big", {Expr::make_var("t")})});
        mod.functions.push_back(std::move(fn));
    }

    // 11c. Result<i64, i32> (16-byte tagged union with 8-byte alignment padding)
    {
        FuncDecl fn;
        fn.id = "fn:make_res64";
        fn.name = "make_res64";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {ParamDecl{"v", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
        Stmt::If if_neg;
        if_neg.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("v"), Expr::make_i64(0));
        if_neg.then_body.push_back(Stmt::Return{
            Expr::make_err(TelosType{TypeKind::I64}, TelosType{TypeKind::I32}, Expr::make_i32(-9))});
        if_neg.else_body.push_back(Stmt::Return{
            Expr::make_ok(TelosType{TypeKind::I64}, TelosType{TypeKind::I32}, Expr::make_var("v"))});
        fn.body.push_back(std::move(if_neg));
        mod.functions.push_back(std::move(fn));
    }

    {
        FuncDecl fn;
        fn.id = "fn:read_res64";
        fn.name = "read_res64";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {
            ParamDecl{"r", TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32})},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        std::vector<MatchArm> arms;
        arms.push_back(MatchArm{"Ok", std::string("v"), {Stmt::Return{Expr::make_var("v")}}});
        arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i64(-99)}}});
        fn.body.push_back(Stmt::make_match(Expr::make_var("r"), std::move(arms)));
        mod.functions.push_back(std::move(fn));
    }

    // 11d. Unit-only enum Match + SliceIndex with i32 index
    {
        FuncDecl fn;
        fn.id = "fn:tag3_code";
        fn.name = "tag3_code";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {ParamDecl{"t", TelosType::make_enum("Tag3")}};
        fn.ret_type = TelosType{TypeKind::I32};
        std::vector<MatchArm> arms;
        arms.push_back(MatchArm{"A", std::nullopt, {Stmt::Return{Expr::make_i32(10)}}});
        arms.push_back(MatchArm{"B", std::nullopt, {Stmt::Return{Expr::make_i32(20)}}});
        arms.push_back(MatchArm{"C", std::nullopt, {Stmt::Return{Expr::make_i32(30)}}});
        fn.body.push_back(Stmt::make_match(Expr::make_var("t"), std::move(arms)));
        mod.functions.push_back(std::move(fn));
    }

    {
        FuncDecl fn;
        fn.id = "fn:slice_at_i32";
        fn.name = "slice_at_i32";
        fn.export_c = true;
        fn.effects = EffectBits::Pure;
        fn.params = {
            ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})},
            ParamDecl{"idx", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("idx"), Expr::make_i32(0)),
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_i64(0), Expr::make_slice_len(Expr::make_var("s")))));
        // Prove bounds via if guard (i32 index -> sext to i64 in LLVM)
        Stmt::If if_ok;
        if_ok.cond = Expr::make_binary(BinaryOp::Eq, Expr::make_var("idx"), Expr::make_i32(0));
        if_ok.then_body.push_back(
            Stmt::Return{Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("idx"))});
        if_ok.else_body.push_back(Stmt::Return{Expr::make_i32(-1)});
        fn.body.push_back(std::move(if_ok));
        mod.functions.push_back(std::move(fn));
    }

    // 12. Internal helper inc_mut(r: mut_ref<i32>) + exported bump_and_read(x: i32) -> i32
    //     Tests BorrowMut, DerefAssign, Borrow, Deref!
    {
        FuncDecl inc;
        inc.id = "fn:inc_mut";
        inc.name = "inc_mut";
        inc.export_c = false;
        inc.effects = EffectBits::WriteMem;
        inc.params = {ParamDecl{"r", TelosType::make_mut_ref(TelosType{TypeKind::I32})}};
        inc.ret_type = TelosType{TypeKind::Void};
        inc.body.push_back(Stmt::make_deref_assign(
            "r",
            Expr::make_binary(BinaryOp::Add, Expr::make_deref(Expr::make_var("r")), Expr::make_i32(1))));
        mod.functions.push_back(std::move(inc));

        FuncDecl fn;
        fn.id = "fn:bump_and_read";
        fn.name = "bump_and_read";
        fn.export_c = true;
        fn.effects = EffectBits::WriteMem;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"local", TelosType{TypeKind::I32}, Expr::make_var("x")});
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("fn:inc_mut", {Expr::make_borrow_mut("local")})});
        fn.body.push_back(Stmt::Return{Expr::make_deref(Expr::make_borrow("local"))});
        mod.functions.push_back(std::move(fn));
    }

    TelosVerifyOptions vopts;
    vopts.strict_overflow_checks = false;
    const auto ver = TelosVerifier::verify(mod, vopts);
    if (!ver.ok) {
        for (const auto& d : ver.diagnostics) {
            std::cerr << "v3_native verify diag: " << d.code << " @ " << d.json_path
                      << ": " << d.message << "\n";
        }
    }
    CHECK(ver.ok && ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }
    CHECK(ver.report.slice_bounds_proved >= 2);
    CHECK(ver.report.loops_proved >= 2);

    const auto hdr_path = tmp.dir / "v3_lib.h";
    const auto telos_o2_path = tmp.dir / "v3_lib_o2.o";
    const auto telos_o3_path = tmp.dir / "v3_lib_o3.o";
    const auto harness_c = tmp.dir / "harness.c";
    const auto ref_c = tmp.dir / "ref_impl.c";
    const auto telos_o2_exe = tmp.dir / "telos_o2_bin";
    const auto telos_o3_exe = tmp.dir / "telos_o3_bin";
    const auto clang_ref_exe = tmp.dir / "clang_ref_bin";

    const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
    CHECK(write_text_file(hdr_path, hdr));

    const CodegenResult o2_res = TelosLlvmBackend::emit_object(
        *ver.verified, telos_o2_path.string(), CodegenOptions{.opt_level = OptLevel::O2});
    if (!o2_res.ok) {
        std::cerr << "v3_native O2 error: " << o2_res.error << "\n";
    }
    CHECK(o2_res.ok);

    const CodegenResult o3_res = TelosLlvmBackend::emit_object(
        *ver.verified, telos_o3_path.string(), CodegenOptions{.opt_level = OptLevel::O3});
    if (!o3_res.ok) {
        std::cerr << "v3_native O3 error: " << o3_res.error << "\n";
    }
    CHECK(o3_res.ok);

    const char* harness_src =
        "#include \"v3_lib.h\"\n"
        "#include <inttypes.h>\n"
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "    int32_t empty_arr[1] = {0};\n"
        "    telos_slice_i32 s_empty = {empty_arr, 0};\n"
        "    int32_t nums[5] = {10, 20, 30, 40, 50};\n"
        "    telos_slice_i32 s_nums = {nums, 5};\n"
        "    int64_t nums64[3] = {1000000000LL, 2000000000LL, 3000000000LL};\n"
        "    telos_slice_i64 s_nums64 = {nums64, 3};\n"
        "    printf(\"slice_empty=%\" PRId32 \"\\n\", sum_slice(s_empty));\n"
        "    printf(\"slice_5=%\" PRId32 \"\\n\", sum_slice(s_nums));\n"
        "    printf(\"slice64=%\" PRId64 \"\\n\", sum_slice_i64(s_nums64));\n"
        "    Point pt = make_point(3, 4);\n"
        "    printf(\"pt0=%\" PRId32 \",%\" PRId32 \"\\n\", pt.x, pt.y);\n"
        "    translate_point(&pt, 7, -2);\n"
        "    printf(\"pt1=%\" PRId32 \",%\" PRId32 \" sum=%\" PRId32 \"\\n\", pt.x, pt.y, read_point_sum(&pt));\n"
        "    telos_result_i32_i32 r_ok = safe_div_result(20, 4);\n"
        "    telos_result_i32_i32 r_err = safe_div_result(20, 0);\n"
        "    printf(\"div_ok=%\" PRId32 \":%\" PRId32 \" unwrap=%\" PRId32 \"\\n\", r_ok.tag, r_ok.payload.ok, unwrap_div_result(r_ok));\n"
        "    printf(\"div_err=%\" PRId32 \":%\" PRId32 \" unwrap=%\" PRId32 \"\\n\", r_err.tag, r_err.payload.err, unwrap_div_result(r_err));\n"
        "    Shape sh_u = {Shape_Unit, {.Circle = 0}};\n"
        "    Shape sh_c = {Shape_Circle, {.Circle = 7}};\n"
        "    Shape sh_b = make_shape_box(3, 4);\n"
        "    printf(\"shapes=%\" PRId32 \",%\" PRId32 \",%\" PRId32 \"\\n\", shape_metric(sh_u), shape_metric(sh_c), shape_metric(sh_b));\n"
        "    BigTriplet big = make_big(100, 200, 300);\n"
        "    printf(\"big=%\" PRId64 \",%\" PRId64 \",%\" PRId64 \" sum=%\" PRId64 \" rt=%\" PRId64 \"\\n\", big.a, big.b, big.c, sum_big(big), make_and_sum_big(11, 22, 33));\n"
        "    telos_result_i64_i32 r64_ok = make_res64(9000000000LL);\n"
        "    telos_result_i64_i32 r64_err = make_res64(-5LL);\n"
        "    printf(\"r64=%\" PRId32 \":%\" PRId64 \":%\" PRId64 \" %\" PRId32 \":%\" PRId32 \":%\" PRId64 \"\\n\", r64_ok.tag, r64_ok.payload.ok, read_res64(r64_ok), r64_err.tag, r64_err.payload.err, read_res64(r64_err));\n"
        "    Tag3 ta = {Tag3_A}, tb = {Tag3_B}, tc = {Tag3_C};\n"
        "    printf(\"tag3=%\" PRId32 \",%\" PRId32 \",%\" PRId32 \" at0=%\" PRId32 \"\\n\", tag3_code(ta), tag3_code(tb), tag3_code(tc), slice_at_i32(s_nums, 0));\n"
        "    printf(\"bump=%\" PRId32 \"\\n\", bump_and_read(41));\n"
        "    return 0;\n"
        "}\n";
    CHECK(write_text_file(harness_c, harness_src));

    const char* ref_src =
        "#include \"v3_lib.h\"\n"
        "#include <limits.h>\n"
        "int32_t sum_slice(telos_slice_i32 s) {\n"
        "    int32_t acc = 0;\n"
        "    for (int64_t i = 0; i < s.len; ++i) acc += s.data[i];\n"
        "    return acc;\n"
        "}\n"
        "int64_t sum_slice_i64(telos_slice_i64 s) {\n"
        "    int64_t acc = 0;\n"
        "    for (int64_t i = 0; i < s.len; ++i) acc += s.data[i];\n"
        "    return acc;\n"
        "}\n"
        "Point make_point(int32_t x, int32_t y) { Point p = {x, y}; return p; }\n"
        "void translate_point(Point* p, int32_t dx, int32_t dy) { p->x += dx; p->y += dy; }\n"
        "int32_t read_point_sum(const Point* p) { return p->x + p->y; }\n"
        "telos_result_i32_i32 safe_div_result(int32_t a, int32_t b) {\n"
        "    telos_result_i32_i32 r;\n"
        "    if (b == 0 || (a == INT32_MIN && b == -1)) { r.tag = 1; r.payload.err = -1; }\n"
        "    else { r.tag = 0; r.payload.ok = a / b; }\n"
        "    return r;\n"
        "}\n"
        "int32_t unwrap_div_result(telos_result_i32_i32 r) {\n"
        "    return r.tag == 0 ? r.payload.ok : r.payload.err * 100;\n"
        "}\n"
        "Shape make_shape_box(int32_t x, int32_t y) {\n"
        "    Shape s; s.tag = Shape_Box; s.payload.Box.x = x; s.payload.Box.y = y; return s;\n"
        "}\n"
        "int32_t shape_metric(Shape sh) {\n"
        "    if (sh.tag == Shape_Unit) return 1;\n"
        "    if (sh.tag == Shape_Circle) return sh.payload.Circle * 2;\n"
        "    return sh.payload.Box.x * sh.payload.Box.y;\n"
        "}\n"
        "BigTriplet make_big(int64_t a, int64_t b, int64_t c) {\n"
        "    BigTriplet t = {a, b, c}; return t;\n"
        "}\n"
        "int64_t sum_big(BigTriplet b) { return b.a + b.b + b.c; }\n"
        "int64_t make_and_sum_big(int64_t a, int64_t b, int64_t c) { return sum_big(make_big(a, b, c)); }\n"
        "telos_result_i64_i32 make_res64(int64_t v) {\n"
        "    telos_result_i64_i32 r;\n"
        "    if (v < 0) { r.tag = 1; r.payload.err = -9; }\n"
        "    else { r.tag = 0; r.payload.ok = v; }\n"
        "    return r;\n"
        "}\n"
        "int64_t read_res64(telos_result_i64_i32 r) { return r.tag == 0 ? r.payload.ok : -99; }\n"
        "int32_t tag3_code(Tag3 t) { return t.tag == Tag3_A ? 10 : (t.tag == Tag3_B ? 20 : 30); }\n"
        "int32_t slice_at_i32(telos_slice_i32 s, int32_t idx) { return idx == 0 ? s.data[idx] : -1; }\n"
        "int32_t bump_and_read(int32_t x) { return x + 1; }\n";
    CHECK(write_text_file(ref_c, ref_src));

    // Link Telos -O2 object with C harness via cc -std=c11 -Wall -Wextra -Werror
    const ProcResult cc_o2 = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror",
         harness_c.string(), telos_o2_path.string(), "-o", telos_o2_exe.string()},
        true);
    if (cc_o2.exit_code != 0) {
        std::cerr << "cc_o2 stderr:\n" << cc_o2.stderr_data << "\nHeader:\n" << hdr << "\n";
    }
    CHECK(cc_o2.spawned && cc_o2.exit_code == 0);

    // Link Telos -O3 object with C harness via cc
    const ProcResult cc_o3 = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror",
         harness_c.string(), telos_o3_path.string(), "-o", telos_o3_exe.string()},
        true);
    if (cc_o3.exit_code != 0) {
        std::cerr << "cc_o3 stderr:\n" << cc_o3.stderr_data << "\n";
    }
    CHECK(cc_o3.spawned && cc_o3.exit_code == 0);

    // Compile pure-C reference with clang-18 -O2
    const ProcResult clang_ref = spawn_process(
        {"clang-18", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
         harness_c.string(), ref_c.string(), "-o", clang_ref_exe.string()},
        true);
    if (clang_ref.exit_code != 0) {
        std::cerr << "clang_ref stderr:\n" << clang_ref.stderr_data << "\n";
    }
    CHECK(clang_ref.spawned && clang_ref.exit_code == 0);

    // Run all three native binaries and assert 100% identical stdout!
    const ProcResult run_o2 = spawn_process({telos_o2_exe.string()}, false);
    const ProcResult run_o3 = spawn_process({telos_o3_exe.string()}, false);
    const ProcResult run_ref = spawn_process({clang_ref_exe.string()}, false);

    CHECK(run_o2.spawned && run_o2.exit_code == 0);
    CHECK(run_o3.spawned && run_o3.exit_code == 0);
    CHECK(run_ref.spawned && run_ref.exit_code == 0);

    const std::string expected_stdout =
        "slice_empty=0\n"
        "slice_5=150\n"
        "slice64=6000000000\n"
        "pt0=3,4\n"
        "pt1=10,2 sum=12\n"
        "div_ok=0:5 unwrap=5\n"
        "div_err=1:-1 unwrap=-100\n"
        "shapes=1,14,12\n"
        "big=100,200,300 sum=600 rt=66\n"
        "r64=0:9000000000:9000000000 1:-9:-99\n"
        "tag3=10,20,30 at0=10\n"
        "bump=42\n";

    if (run_o2.stdout_data != expected_stdout) {
        std::cerr << "Telos O2 stdout mismatch:\nGot:\n" << run_o2.stdout_data
                  << "\nExpected:\n" << expected_stdout << "\n";
    }
    CHECK(run_ref.stdout_data == expected_stdout);
    CHECK(run_o2.stdout_data == run_ref.stdout_data);
    CHECK(run_o3.stdout_data == run_ref.stdout_data);
}

// ============================================================================
// Test 8: Stage 2 Regression Suite — Injective Mangling, i8 Bool Memory ABI,
//         Odd-Sized & >16B Tagged Unions, Match Fallthrough, GPR Exhaustion,
//         Fail-Closed Non-x86-64 Aggregate C ABI, Pure Memory Attrs & C++20 Header
// ============================================================================

void test_stage2_abi_and_header_regressions() {
    using namespace telos;

    TempDirGuard tmp("telos_stage2_reg");

    // 8a. C11 + C++20 header compatibility:
    //     - `enum Shape { Point(Point) }` (variant shadows type name -> elaborated `struct Point`)
    //     - `Handle<Point>` colliding with `struct Point` -> `telos_handle_Point`
    //     - `MutRef<Point>` -> `Point* TELOS_RESTRICT`
    //     - Reserved C++ keyword param name (`class`, `new`)
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "cpp20_hdr_mod";

        StructDecl pt;
        pt.name = "Point";
        pt.fields = {
            FieldDecl{"x", TelosType{TypeKind::I32}},
            FieldDecl{"y", TelosType{TypeKind::I32}},
        };
        mod.structs.push_back(std::move(pt));

        EnumDecl sh;
        sh.name = "Shape";
        sh.variants = {
            VariantDecl{"Point", TelosType::make_struct("Point")},
            VariantDecl{"None", std::nullopt},
        };
        mod.enums.push_back(std::move(sh));

        FuncDecl fn;
        fn.id = "fn:cpp20_api";
        fn.name = "cpp20_api";
        fn.export_c = true;
        fn.effects = EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"class", TelosType::make_mut_ref(TelosType::make_struct("Point"))},
            ParamDecl{"sh", TelosType::make_enum("Shape")},
            ParamDecl{"h", TelosType::make_handle("Point")},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::make_field_set("class", "x", Expr::make_i32(1)));
        fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mod.functions.push_back(std::move(fn));

        const auto ver = TelosVerifier::verify(mod);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
            CHECK(hdr.find("typedef void* telos_handle_Point;") != std::string::npos);
            CHECK(hdr.find("struct Point Point;") != std::string::npos);
            CHECK(hdr.find("Point* TELOS_RESTRICT class_") != std::string::npos);

            const auto hdr_path = tmp.dir / "cpp20_api.h";
            const auto c_path = tmp.dir / "check_c11.c";
            const auto cpp_path = tmp.dir / "check_cpp20.cpp";
            const auto c_obj = tmp.dir / "check_c11.o";
            const auto cpp_obj = tmp.dir / "check_cpp20.o";
            CHECK(write_text_file(hdr_path, hdr));
            const char* body =
                "#include \"cpp20_api.h\"\n"
                "int use_api(void) {\n"
                "    Point p = {1, 2};\n"
                "    Shape s;\n"
                "    s.tag = Shape_Point;\n"
                "    s.payload.Point = p;\n"
                "    telos_handle_Point h = NULL;\n"
                "    (void)s; (void)h;\n"
                "    return (int)p.x;\n"
                "}\n";
            CHECK(write_text_file(c_path, body));
            CHECK(write_text_file(cpp_path, body));

            const ProcResult cc_res = spawn_process(
                {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-c",
                 c_path.string(), "-o", c_obj.string()},
                true);
            if (cc_res.exit_code != 0) {
                std::cerr << "cpp20_api cc stderr:\n" << cc_res.stderr_data << "\nHeader:\n" << hdr << "\n";
            }
            CHECK(cc_res.spawned && cc_res.exit_code == 0);

            const ProcResult cxx_res = spawn_process(
                {"c++", "-std=c++20", "-Wall", "-Wextra", "-Werror", "-c",
                 cpp_path.string(), "-o", cpp_obj.string()},
                true);
            if (cxx_res.exit_code != 0) {
                std::cerr << "cpp20_api c++ stderr:\n" << cxx_res.stderr_data << "\nHeader:\n" << hdr << "\n";
            }
            CHECK(cxx_res.spawned && cxx_res.exit_code == 0);

            // Fail-closed check: non-x86-64-SysV target with aggregate export_c MUST fail!
            const CodegenResult bad_aarch64 = TelosLlvmBackend::emit_ir(
                *ver.verified,
                CodegenOptions{.target_triple = "aarch64-unknown-linux-gnu", .opt_level = OptLevel::O2});
            CHECK(!bad_aarch64.ok);
            CHECK(bad_aarch64.error.find("x86-64 System V") != std::string::npos);
        }
    }

    // 8b. Comprehensive native C ABI parity:
    //     - Injective mangling collisions: Result<A_B, C> vs Result<A, B_C>, Slice<Struct("i32")> vs Slice<i32>
    //     - Bool & u8 inside structs, enums, results, slices, Ref<bool>, MutRef<bool> (DerefAssign)
    //     - Odd-sized structs (3-byte, 5-byte, 9-byte) + >16B Result<Big24, i32> (sret/byval)
    //     - Stmt::Match fallthrough to merge_bb
    //     - x86-64 System V GPR exhaustion: sret + 4 i64 args + Slice<i32> (spills byval) + trailing i64
    //     - IR attribute checks: Pure+SRet (no memory(none)/memory(read)), Pure+Ref (memory(read)),
    //       loops_proved_fn_ids + proved-loop Pure caller gets willreturn
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "stage2_native_abi";

        // Collision structs: A_B (16B) & C (4B) vs A (4B) & B_C (4B), plus struct literally named `i32`
        mod.structs.push_back(StructDecl{"A_B", {{"p", TelosType{TypeKind::I64}}, {"q", TelosType{TypeKind::I64}}}});
        mod.structs.push_back(StructDecl{"C", {{"c", TelosType{TypeKind::I32}}}});
        mod.structs.push_back(StructDecl{"A", {{"a", TelosType{TypeKind::I32}}}});
        mod.structs.push_back(StructDecl{"B_C", {{"bc", TelosType{TypeKind::I32}}}});
        mod.structs.push_back(StructDecl{"i32", {{"v", TelosType{TypeKind::I64}}}});

        // BoolPack { bool f0; u8 b1; bool f2; i32 n; } (8 bytes, bool stored as i8!)
        mod.structs.push_back(StructDecl{"BoolPack", {
            {"f0", TelosType{TypeKind::Bool}},
            {"b1", TelosType{TypeKind::U8}},
            {"f2", TelosType{TypeKind::Bool}},
            {"n", TelosType{TypeKind::I32}},
        }});

        // Odd-sized structs: Tiny3 (3B), Odd5 (5B), Odd9 (9B), Big24 (24B)
        mod.structs.push_back(StructDecl{"Tiny3", {
            {"a", TelosType{TypeKind::U8}},
            {"b", TelosType{TypeKind::U8}},
            {"c", TelosType{TypeKind::Bool}},
        }});
        mod.structs.push_back(StructDecl{"Odd5", {
            {"a", TelosType{TypeKind::U8}},
            {"b", TelosType{TypeKind::U8}},
            {"c", TelosType{TypeKind::U8}},
            {"d", TelosType{TypeKind::U8}},
            {"e", TelosType{TypeKind::Bool}},
        }});
        mod.structs.push_back(StructDecl{"Odd9", {
            {"a", TelosType{TypeKind::U8}},
            {"b", TelosType{TypeKind::U8}},
            {"c", TelosType{TypeKind::U8}},
            {"d", TelosType{TypeKind::U8}},
            {"e", TelosType{TypeKind::U8}},
            {"f", TelosType{TypeKind::U8}},
            {"g", TelosType{TypeKind::U8}},
            {"h", TelosType{TypeKind::U8}},
            {"flag", TelosType{TypeKind::Bool}},
        }});
        mod.structs.push_back(StructDecl{"Big24", {
            {"x", TelosType{TypeKind::I64}},
            {"y", TelosType{TypeKind::I64}},
            {"z", TelosType{TypeKind::I64}},
        }});

        // Enum BoolFlag { Flag(bool), Code(u8) }
        mod.enums.push_back(EnumDecl{"BoolFlag", {
            VariantDecl{"Flag", TelosType{TypeKind::Bool}},
            VariantDecl{"Code", TelosType{TypeKind::U8}},
        }});

        // 1. Collision functions: make_res_ab_c, make_res_a_bc, sum_struct_i32_slice, sum_prim_i32_slice
        {
            FuncDecl fn;
            fn.id = "fn:make_res_ab_c";
            fn.name = "make_res_ab_c";
            fn.export_c = true;
            fn.params = {ParamDecl{"p", TelosType{TypeKind::I64}}, ParamDecl{"q", TelosType{TypeKind::I64}}};
            fn.ret_type = TelosType::make_result(TelosType::make_struct("A_B"), TelosType::make_struct("C"));
            fn.body.push_back(Stmt::Return{Expr::make_ok(
                TelosType::make_struct("A_B"),
                TelosType::make_struct("C"),
                Expr::make_struct_init("A_B", {Expr::make_var("p"), Expr::make_var("q")}))});
            mod.functions.push_back(std::move(fn));
        }
        {
            FuncDecl fn;
            fn.id = "fn:make_res_a_bc";
            fn.name = "make_res_a_bc";
            fn.export_c = true;
            fn.params = {ParamDecl{"a", TelosType{TypeKind::I32}}};
            fn.ret_type = TelosType::make_result(TelosType::make_struct("A"), TelosType::make_struct("B_C"));
            fn.body.push_back(Stmt::Return{Expr::make_ok(
                TelosType::make_struct("A"),
                TelosType::make_struct("B_C"),
                Expr::make_struct_init("A", {Expr::make_var("a")}))});
            mod.functions.push_back(std::move(fn));
        }
        {
            FuncDecl fn;
            fn.id = "fn:first_struct_i32";
            fn.name = "first_struct_i32";
            fn.export_c = true;
            fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType::make_struct("i32"))}};
            fn.ret_type = TelosType{TypeKind::I64};
            Stmt::If if_ne;
            if_ne.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(0));
            if_ne.then_body.push_back(Stmt::Return{
                Expr::make_field_get(Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0)), "v")});
            if_ne.else_body.push_back(Stmt::Return{Expr::make_i64(-1)});
            fn.body.push_back(std::move(if_ne));
            mod.functions.push_back(std::move(fn));
        }
        {
            FuncDecl fn;
            fn.id = "fn:first_prim_i32";
            fn.name = "first_prim_i32";
            fn.export_c = true;
            fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
            fn.ret_type = TelosType{TypeKind::I32};
            Stmt::If if_ne;
            if_ne.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(0));
            if_ne.then_body.push_back(Stmt::Return{
                Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0))});
            if_ne.else_body.push_back(Stmt::Return{Expr::make_i32(-1)});
            fn.body.push_back(std::move(if_ne));
            mod.functions.push_back(std::move(fn));
        }

        // 2. Bool in struct, slice<bool>, Ref<bool>, MutRef<bool> (DerefAssign), Result<bool, u8>, Enum BoolFlag
        {
            FuncDecl fn;
            fn.id = "fn:make_bool_pack";
            fn.name = "make_bool_pack";
            fn.export_c = true;
            fn.params = {
                ParamDecl{"f0", TelosType{TypeKind::Bool}},
                ParamDecl{"b1", TelosType{TypeKind::U8}},
                ParamDecl{"f2", TelosType{TypeKind::Bool}},
                ParamDecl{"n", TelosType{TypeKind::I32}},
            };
            fn.ret_type = TelosType::make_struct("BoolPack");
            fn.body.push_back(Stmt::Return{Expr::make_struct_init(
                "BoolPack",
                {Expr::make_var("f0"), Expr::make_var("b1"), Expr::make_var("f2"), Expr::make_var("n")})});
            mod.functions.push_back(std::move(fn));
        }
        {
            FuncDecl fn;
            fn.id = "fn:count_true_slice";
            fn.name = "count_true_slice";
            fn.export_c = true;
            fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::Bool})}};
            fn.ret_type = TelosType{TypeKind::I64};
            fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
            fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I64}, Expr::make_i64(0)});
            std::vector<Expr> invs = {
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
                    Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")))),
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("acc")),
                    Expr::make_binary(BinaryOp::Lte, Expr::make_var("acc"), Expr::make_var("i"))),
            };
            std::vector<Stmt> lbody;
            Stmt::If if_t;
            if_t.cond = Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i"));
            if_t.then_body.push_back(Stmt::Assign{
                "acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i64(1))});
            lbody.push_back(std::move(if_t));
            lbody.push_back(Stmt::Assign{
                "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});
            fn.body.push_back(Stmt::make_while(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
                std::move(invs),
                Expr::make_binary(BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i")),
                std::move(lbody)));
            fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
            mod.functions.push_back(std::move(fn));
        }
        // Pure caller calling proved-loop count_true_slice (tests per-fn loops_proved_fn_ids willreturn!)
        {
            FuncDecl fn;
            fn.id = "fn:wrap_count_true";
            fn.name = "wrap_count_true";
            fn.export_c = true;
            fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::Bool})}};
            fn.ret_type = TelosType{TypeKind::I64};
            fn.body.push_back(Stmt::Return{Expr::make_call("fn:count_true_slice", {Expr::make_var("s")})});
            mod.functions.push_back(std::move(fn));
        }
        {
            FuncDecl fn;
            fn.id = "fn:flip_bool_ref";
            fn.name = "flip_bool_ref";
            fn.export_c = true;
            fn.effects = EffectBits::WriteMem;
            fn.params = {
                ParamDecl{"dst", TelosType::make_mut_ref(TelosType{TypeKind::Bool})},
                ParamDecl{"src", TelosType::make_ref(TelosType{TypeKind::Bool})},
            };
            fn.ret_type = TelosType{TypeKind::Void};
            fn.body.push_back(Stmt::make_deref_assign(
                "dst", Expr::make_unary(UnaryOp::Not, Expr::make_deref(Expr::make_var("src")))));
            mod.functions.push_back(std::move(fn));
        }
        // Match fallthrough to merge_bb on Enum BoolFlag (arms assign local `out` and fall through!)
        {
            FuncDecl fn;
            fn.id = "fn:match_fallthrough_flag";
            fn.name = "match_fallthrough_flag";
            fn.export_c = true;
            fn.params = {ParamDecl{"bf", TelosType::make_enum("BoolFlag")}};
            fn.ret_type = TelosType{TypeKind::I32};
            fn.body.push_back(Stmt::Let{"out", TelosType{TypeKind::I32}, Expr::make_i32(0)});
            Stmt::If if_flag;
            if_flag.cond = Expr::make_var("b");
            if_flag.then_body.push_back(Stmt::Assign{"out", Expr::make_i32(101)});
            if_flag.else_body.push_back(Stmt::Assign{"out", Expr::make_i32(100)});
            std::vector<MatchArm> arms;
            arms.push_back(MatchArm{"Flag", std::string("b"), {std::move(if_flag)}});
            arms.push_back(MatchArm{"Code", std::string("u"), {
                Stmt::If{
                    Expr::make_binary(BinaryOp::Eq, Expr::make_var("u"), Expr::make_var("u")),
                    {Stmt::Assign{"out", Expr::make_i32(200)}},
                    {Stmt::Assign{"out", Expr::make_i32(0)}},
                },
            }});
            // Keep branch feasible (no dead branch!): compare u against another param or just assign directly
            arms[1].body.clear();
            arms[1].body.push_back(Stmt::Assign{"out", Expr::make_i32(202)});
            fn.body.push_back(Stmt::make_match(Expr::make_var("bf"), std::move(arms)));
            fn.body.push_back(Stmt::Return{Expr::make_binary(
                BinaryOp::Add, Expr::make_var("out"), Expr::make_i32(5))});
            mod.functions.push_back(std::move(fn));
        }
        // Result<bool, u8>
        {
            FuncDecl fn;
            fn.id = "fn:make_bool_res";
            fn.name = "make_bool_res";
            fn.export_c = true;
            fn.params = {ParamDecl{"ok", TelosType{TypeKind::Bool}}, ParamDecl{"val", TelosType{TypeKind::Bool}}};
            fn.ret_type = TelosType::make_result(TelosType{TypeKind::Bool}, TelosType{TypeKind::U8});
            Stmt::If if_ok;
            if_ok.cond = Expr::make_var("ok");
            if_ok.then_body.push_back(Stmt::Return{
                Expr::make_ok(TelosType{TypeKind::Bool}, TelosType{TypeKind::U8}, Expr::make_var("val"))});
            if_ok.else_body.push_back(Stmt::Return{
                Expr::make_err(TelosType{TypeKind::Bool}, TelosType{TypeKind::U8}, Expr::make_var("err_u8"))});
            // Provide u8 param for err value
            fn.params.push_back(ParamDecl{"err_u8", TelosType{TypeKind::U8}});
            fn.body.push_back(std::move(if_ok));
            mod.functions.push_back(std::move(fn));
        }

        // 3. Odd-sized structs (3B, 5B, 9B) + >16B Result<Big24, i32> (SRet + ByVal!)
        {
            FuncDecl fn;
            fn.id = "fn:roundtrip_tiny3";
            fn.name = "roundtrip_tiny3";
            fn.export_c = true;
            fn.params = {ParamDecl{"t", TelosType::make_struct("Tiny3")}};
            fn.ret_type = TelosType::make_struct("Tiny3");
            fn.body.push_back(Stmt::Return{Expr::make_struct_init(
                "Tiny3",
                {Expr::make_field_get(Expr::make_var("t"), "b"),
                 Expr::make_field_get(Expr::make_var("t"), "a"),
                 Expr::make_unary(UnaryOp::Not, Expr::make_field_get(Expr::make_var("t"), "c"))})});
            mod.functions.push_back(std::move(fn));
        }
        {
            FuncDecl fn;
            fn.id = "fn:roundtrip_odd5";
            fn.name = "roundtrip_odd5";
            fn.export_c = true;
            fn.params = {ParamDecl{"o", TelosType::make_struct("Odd5")}};
            fn.ret_type = TelosType::make_struct("Odd5");
            fn.body.push_back(Stmt::Return{Expr::make_struct_init(
                "Odd5",
                {Expr::make_field_get(Expr::make_var("o"), "d"),
                 Expr::make_field_get(Expr::make_var("o"), "c"),
                 Expr::make_field_get(Expr::make_var("o"), "b"),
                 Expr::make_field_get(Expr::make_var("o"), "a"),
                 Expr::make_unary(UnaryOp::Not, Expr::make_field_get(Expr::make_var("o"), "e"))})});
            mod.functions.push_back(std::move(fn));
        }
        {
            FuncDecl fn;
            fn.id = "fn:roundtrip_odd9";
            fn.name = "roundtrip_odd9";
            fn.export_c = true;
            fn.params = {ParamDecl{"o", TelosType::make_struct("Odd9")}};
            fn.ret_type = TelosType::make_struct("Odd9");
            fn.body.push_back(Stmt::Return{Expr::make_struct_init(
                "Odd9",
                {Expr::make_field_get(Expr::make_var("o"), "h"),
                 Expr::make_field_get(Expr::make_var("o"), "g"),
                 Expr::make_field_get(Expr::make_var("o"), "f"),
                 Expr::make_field_get(Expr::make_var("o"), "e"),
                 Expr::make_field_get(Expr::make_var("o"), "d"),
                 Expr::make_field_get(Expr::make_var("o"), "c"),
                 Expr::make_field_get(Expr::make_var("o"), "b"),
                 Expr::make_field_get(Expr::make_var("o"), "a"),
                 Expr::make_unary(UnaryOp::Not, Expr::make_field_get(Expr::make_var("o"), "flag"))})});
            mod.functions.push_back(std::move(fn));
        }
        {
            FuncDecl fn;
            fn.id = "fn:make_big_res";
            fn.name = "make_big_res";
            fn.export_c = true;
            fn.params = {
                ParamDecl{"ok", TelosType{TypeKind::Bool}},
                ParamDecl{"x", TelosType{TypeKind::I64}},
                ParamDecl{"y", TelosType{TypeKind::I64}},
                ParamDecl{"z", TelosType{TypeKind::I64}},
            };
            fn.ret_type = TelosType::make_result(TelosType::make_struct("Big24"), TelosType{TypeKind::I32});
            Stmt::If if_ok;
            if_ok.cond = Expr::make_var("ok");
            if_ok.then_body.push_back(Stmt::Return{Expr::make_ok(
                TelosType::make_struct("Big24"),
                TelosType{TypeKind::I32},
                Expr::make_struct_init("Big24", {Expr::make_var("x"), Expr::make_var("y"), Expr::make_var("z")}))});
            if_ok.else_body.push_back(Stmt::Return{Expr::make_err(
                TelosType::make_struct("Big24"), TelosType{TypeKind::I32}, Expr::make_i32(-7))});
            fn.body.push_back(std::move(if_ok));
            mod.functions.push_back(std::move(fn));
        }
        {
            FuncDecl fn;
            fn.id = "fn:read_big_res";
            fn.name = "read_big_res";
            fn.export_c = true;
            fn.params = {
                ParamDecl{"r", TelosType::make_result(TelosType::make_struct("Big24"), TelosType{TypeKind::I32})},
            };
            fn.ret_type = TelosType{TypeKind::I64};
            std::vector<MatchArm> arms;
            arms.push_back(MatchArm{"Ok", std::string("b"), {Stmt::Return{Expr::make_binary(
                BinaryOp::Add,
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("b"), "x"),
                    Expr::make_field_get(Expr::make_var("b"), "y")),
                Expr::make_field_get(Expr::make_var("b"), "z"))}}});
            arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i64(-77)}}});
            fn.body.push_back(Stmt::make_match(Expr::make_var("r"), std::move(arms)));
            mod.functions.push_back(std::move(fn));
        }

        // 4. x86-64 System V GPR exhaustion:
        //    sret (Big24 -> %rdi, 5 GPRs left) + a, b, c, d (4 GPRs -> 1 GPR left!)
        //    + Slice<i32> s (needs 2 GPRs -> spills to byval on stack!)
        //    + trailing i64 tail (takes remaining %r9!)
        {
            FuncDecl fn;
            fn.id = "fn:gpr_spill_sret";
            fn.name = "gpr_spill_sret";
            fn.export_c = true;
            fn.params = {
                ParamDecl{"a", TelosType{TypeKind::I64}},
                ParamDecl{"b", TelosType{TypeKind::I64}},
                ParamDecl{"c", TelosType{TypeKind::I64}},
                ParamDecl{"d", TelosType{TypeKind::I64}},
                ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})},
                ParamDecl{"tail", TelosType{TypeKind::I64}},
            };
            fn.ret_type = TelosType::make_struct("Big24");
            fn.body.push_back(Stmt::Return{Expr::make_struct_init(
                "Big24",
                {Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b")),
                 Expr::make_binary(
                     BinaryOp::Add,
                     Expr::make_binary(BinaryOp::Add, Expr::make_var("c"), Expr::make_var("d")),
                     Expr::make_slice_len(Expr::make_var("s"))),
                 Expr::make_var("tail")})});
            mod.functions.push_back(std::move(fn));
        }

        TelosVerifyOptions vopts;
        vopts.strict_overflow_checks = false;
        const auto ver = TelosVerifier::verify(mod, vopts);
        if (!ver.ok) {
            for (const auto& d : ver.diagnostics) {
                std::cerr << "stage2_native verify diag: " << d.code << " @ " << d.json_path
                          << ": " << d.message << "\n";
            }
        }
        CHECK(ver.ok && ver.verified.has_value());
        if (!ver.verified.has_value()) {
            return;
        }
        CHECK(!ver.report.loops_proved_fn_ids.empty());

        // Inspect -O0 IR for i8 bool memory storage & Pure SRet/Ref/proved-loop attributes
        const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
            *ver.verified, CodegenOptions{.opt_level = OptLevel::O0, .emit_node_metadata = false});
        CHECK(ir_o0.ok);
        CHECK(ir_o0.llvm_ir.find("%struct.BoolPack = type { i8, i8, i8, i32 }") != std::string::npos);
        CHECK(ir_o0.llvm_ir.find("%struct.Tiny3 = type { i8, i8, i8 }") != std::string::npos);

        auto get_attrs_for = [&](const std::string& def_prefix) -> std::string {
            const auto pos = ir_o0.llvm_ir.find(def_prefix);
            if (pos == std::string::npos) return {};
            const auto line_end = ir_o0.llvm_ir.find('\n', pos);
            const std::string def_line = ir_o0.llvm_ir.substr(pos, line_end - pos);
            const auto hash_pos = def_line.find('#');
            if (hash_pos == std::string::npos) return {};
            const auto sp_pos = def_line.find(' ', hash_pos);
            const std::string attr_ref = def_line.substr(
                hash_pos, sp_pos == std::string::npos ? std::string::npos : sp_pos - hash_pos);
            const auto apos = ir_o0.llvm_ir.find("attributes " + attr_ref + " =");
            if (apos == std::string::npos) return {};
            const auto aend = ir_o0.llvm_ir.find('\n', apos);
            return ir_o0.llvm_ir.substr(apos, aend - apos);
        };

        // Pure + SRet: willreturn + nounwind, NEITHER memory(none) NOR memory(read)
        const std::string sret_attrs = get_attrs_for("define void @gpr_spill_sret(");
        CHECK(!sret_attrs.empty());
        CHECK(sret_attrs.find("willreturn") != std::string::npos);
        CHECK(sret_attrs.find("memory(none)") == std::string::npos);
        CHECK(sret_attrs.find("memory(read)") == std::string::npos);

        // Pure + Slice/ByVal (proved loop caller): willreturn + memory(read), NOT memory(none)
        const std::string wrap_attrs = get_attrs_for("define i64 @wrap_count_true(");
        CHECK(!wrap_attrs.empty());
        CHECK(wrap_attrs.find("willreturn") != std::string::npos);
        CHECK(wrap_attrs.find("memory(read)") != std::string::npos);
        CHECK(wrap_attrs.find("memory(none)") == std::string::npos);

        // Compile to .o + .h, link with C11 harness via cc, compare against clang-18 -O2 reference!
        const auto hdr_path = tmp.dir / "stage2_abi.h";
        const auto obj_path = tmp.dir / "stage2_abi.o";
        const auto harness_c = tmp.dir / "stage2_harness.c";
        const auto ref_c = tmp.dir / "stage2_ref.c";
        const auto telos_exe = tmp.dir / "stage2_telos";
        const auto clang_exe = tmp.dir / "stage2_clang";

        const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
        CHECK(hdr.find("telos_result_S3_A_B_S1_C") != std::string::npos);
        CHECK(hdr.find("telos_result_S1_A_S3_B_C") != std::string::npos);
        CHECK(hdr.find("telos_slice_S3_i32") != std::string::npos);
        CHECK(hdr.find("telos_slice_i32") != std::string::npos);
        CHECK(write_text_file(hdr_path, hdr));

        const CodegenResult obj_res = TelosLlvmBackend::emit_object(
            *ver.verified, obj_path.string(), CodegenOptions{.opt_level = OptLevel::O2});
        CHECK(obj_res.ok);

        const char* harness_src =
            "#include \"stage2_abi.h\"\n"
            "#include <inttypes.h>\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "    telos_result_S3_A_B_S1_C rab = make_res_ab_c(111LL, 222LL);\n"
            "    telos_result_S1_A_S3_B_C rabc = make_res_a_bc(333);\n"
            "    printf(\"res=%d:%\" PRId64 \",%\" PRId64 \" %d:%d\\n\", rab.tag, rab.payload.ok.p, rab.payload.ok.q, rabc.tag, rabc.payload.ok.a);\n"
            "    struct i32 sarr[1] = {{9876543210LL}};\n"
            "    telos_slice_S3_i32 ssl = {sarr, 1};\n"
            "    int32_t parr[1] = {42};\n"
            "    telos_slice_i32 psl = {parr, 1};\n"
            "    printf(\"slices=%\" PRId64 \",%d\\n\", first_struct_i32(ssl), first_prim_i32(psl));\n"
            "    BoolPack bp = make_bool_pack(true, 200, false, -5);\n"
            "    printf(\"bp=%d,%u,%d,%d\\n\", (int)bp.f0, (unsigned)bp.b1, (int)bp.f2, bp.n);\n"
            "    bool bs[5] = {true, false, true, true, false};\n"
            "    telos_slice_bool bsl = {bs, 5};\n"
            "    printf(\"bcount=%\" PRId64 \",%\" PRId64 \"\\n\", count_true_slice(bsl), wrap_count_true(bsl));\n"
            "    bool src_b = true, dst_b = true;\n"
            "    flip_bool_ref(&dst_b, &src_b);\n"
            "    printf(\"flip=%d\\n\", (int)dst_b);\n"
            "    BoolFlag bf1 = {BoolFlag_Flag, {.Flag = true}};\n"
            "    BoolFlag bf2 = {BoolFlag_Flag, {.Flag = false}};\n"
            "    BoolFlag bf3 = {BoolFlag_Code, {.Code = 9}};\n"
            "    printf(\"mf=%d,%d,%d\\n\", match_fallthrough_flag(bf1), match_fallthrough_flag(bf2), match_fallthrough_flag(bf3));\n"
            "    telos_result_bool_u8 br1 = make_bool_res(true, true, 9);\n"
            "    telos_result_bool_u8 br2 = make_bool_res(false, false, 77);\n"
            "    printf(\"bres=%d:%d %d:%u\\n\", br1.tag, (int)br1.payload.ok, br2.tag, (unsigned)br2.payload.err);\n"
            "    Tiny3 t3 = roundtrip_tiny3((Tiny3){10, 20, true});\n"
            "    printf(\"t3=%u,%u,%d\\n\", (unsigned)t3.a, (unsigned)t3.b, (int)t3.c);\n"
            "    Odd5 o5 = roundtrip_odd5((Odd5){1, 2, 3, 4, false});\n"
            "    printf(\"o5=%u,%u,%u,%u,%d\\n\", (unsigned)o5.a, (unsigned)o5.b, (unsigned)o5.c, (unsigned)o5.d, (int)o5.e);\n"
            "    Odd9 o9 = roundtrip_odd9((Odd9){1, 2, 3, 4, 5, 6, 7, 8, true});\n"
            "    printf(\"o9=%u,%u,%u,%u,%u,%u,%u,%u,%d\\n\", o9.a, o9.b, o9.c, o9.d, o9.e, o9.f, o9.g, o9.h, (int)o9.flag);\n"
            "    telos_result_S5_Big24_i32 bigr1 = make_big_res(true, 1000LL, 2000LL, 3000LL);\n"
            "    telos_result_S5_Big24_i32 bigr2 = make_big_res(false, 0LL, 0LL, 0LL);\n"
            "    printf(\"bigr=%\" PRId64 \",%\" PRId64 \"\\n\", read_big_res(bigr1), read_big_res(bigr2));\n"
            "    int32_t sp_arr[3] = {1, 2, 3};\n"
            "    telos_slice_i32 sp_sl = {sp_arr, 3};\n"
            "    Big24 sp = gpr_spill_sret(10LL, 20LL, 30LL, 40LL, sp_sl, 999LL);\n"
            "    printf(\"spill=%\" PRId64 \",%\" PRId64 \",%\" PRId64 \"\\n\", sp.x, sp.y, sp.z);\n"
            "    return 0;\n"
            "}\n";
        CHECK(write_text_file(harness_c, harness_src));

        const char* ref_src =
            "#include \"stage2_abi.h\"\n"
            "telos_result_S3_A_B_S1_C make_res_ab_c(int64_t p, int64_t q) {\n"
            "    telos_result_S3_A_B_S1_C r = {0, {.ok = {p, q}}}; return r;\n"
            "}\n"
            "telos_result_S1_A_S3_B_C make_res_a_bc(int32_t a) {\n"
            "    telos_result_S1_A_S3_B_C r = {0, {.ok = {a}}}; return r;\n"
            "}\n"
            "int64_t first_struct_i32(telos_slice_S3_i32 s) { return s.len > 0 ? s.data[0].v : -1; }\n"
            "int32_t first_prim_i32(telos_slice_i32 s) { return s.len > 0 ? s.data[0] : -1; }\n"
            "BoolPack make_bool_pack(bool f0, uint8_t b1, bool f2, int32_t n) {\n"
            "    BoolPack bp = {f0, b1, f2, n}; return bp;\n"
            "}\n"
            "int64_t count_true_slice(telos_slice_bool s) {\n"
            "    int64_t acc = 0; for (int64_t i = 0; i < s.len; ++i) if (s.data[i]) ++acc; return acc;\n"
            "}\n"
            "int64_t wrap_count_true(telos_slice_bool s) { return count_true_slice(s); }\n"
            "void flip_bool_ref(bool* TELOS_RESTRICT dst, const bool* src) { *dst = !(*src); }\n"
            "int32_t match_fallthrough_flag(BoolFlag bf) {\n"
            "    int32_t out = bf.tag == BoolFlag_Flag ? (bf.payload.Flag ? 101 : 100) : 202;\n"
            "    return out + 5;\n"
            "}\n"
            "telos_result_bool_u8 make_bool_res(bool ok, bool val, uint8_t err_u8) {\n"
            "    telos_result_bool_u8 r;\n"
            "    if (ok) { r.tag = 0; r.payload.ok = val; } else { r.tag = 1; r.payload.err = err_u8; }\n"
            "    return r;\n"
            "}\n"
            "Tiny3 roundtrip_tiny3(Tiny3 t) { Tiny3 r = {t.b, t.a, !t.c}; return r; }\n"
            "Odd5 roundtrip_odd5(Odd5 o) { Odd5 r = {o.d, o.c, o.b, o.a, !o.e}; return r; }\n"
            "Odd9 roundtrip_odd9(Odd9 o) { Odd9 r = {o.h, o.g, o.f, o.e, o.d, o.c, o.b, o.a, !o.flag}; return r; }\n"
            "telos_result_S5_Big24_i32 make_big_res(bool ok, int64_t x, int64_t y, int64_t z) {\n"
            "    telos_result_S5_Big24_i32 r;\n"
            "    if (ok) { r.tag = 0; r.payload.ok = (Big24){x, y, z}; } else { r.tag = 1; r.payload.err = -7; }\n"
            "    return r;\n"
            "}\n"
            "int64_t read_big_res(telos_result_S5_Big24_i32 r) {\n"
            "    return r.tag == 0 ? (r.payload.ok.x + r.payload.ok.y + r.payload.ok.z) : -77;\n"
            "}\n"
            "Big24 gpr_spill_sret(int64_t a, int64_t b, int64_t c, int64_t d, telos_slice_i32 s, int64_t tail) {\n"
            "    Big24 r = {a + b, c + d + s.len, tail}; return r;\n"
            "}\n";
        CHECK(write_text_file(ref_c, ref_src));

        const ProcResult cc_link = spawn_process(
            {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror",
             harness_c.string(), obj_path.string(), "-o", telos_exe.string()},
            true);
        if (cc_link.exit_code != 0) {
            std::cerr << "stage2 cc stderr:\n" << cc_link.stderr_data << "\nHeader:\n" << hdr << "\n";
        }
        CHECK(cc_link.spawned && cc_link.exit_code == 0);

        const ProcResult clang_link = spawn_process(
            {"clang-18", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
             harness_c.string(), ref_c.string(), "-o", clang_exe.string()},
            true);
        if (clang_link.exit_code != 0) {
            std::cerr << "stage2 clang stderr:\n" << clang_link.stderr_data << "\n";
        }
        CHECK(clang_link.spawned && clang_link.exit_code == 0);

        const ProcResult run_t = spawn_process({telos_exe.string()}, false);
        const ProcResult run_c = spawn_process({clang_exe.string()}, false);
        CHECK(run_t.spawned && run_t.exit_code == 0);
        CHECK(run_c.spawned && run_c.exit_code == 0);
        if (run_t.stdout_data != run_c.stdout_data) {
            std::cerr << "stage2 stdout mismatch!\nTelos:\n" << run_t.stdout_data
                      << "\nClang:\n" << run_c.stdout_data << "\n";
        }
        CHECK(run_t.stdout_data == run_c.stdout_data);
    }
}

// ============================================================================
// Test 9: v0.4 Numerics, Bitwise, Cast, MutSlice & Box/Buf RAII LLVM IR
// ============================================================================

void test_v4_numerics_bitwise_mut_slice_and_raii_ir() {
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 4;
    mod.module_name = "v4_ir_check";

    // 1. u32_ops(a: u32, b: u32, s: u32) -> bool (requires b != 0u && s < 32u)
    {
        FuncDecl fn;
        fn.id = "fn:u32_ops";
        fn.name = "u32_ops";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::U32}},
            ParamDecl{"b", TelosType{TypeKind::U32}},
            ParamDecl{"s", TelosType{TypeKind::U32}},
        };
        fn.ret_type = TelosType{TypeKind::Bool};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Neq, Expr::make_var("b"), Expr::make_u32(0u)));
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("s"), Expr::make_u32(32u)));

        fn.body.push_back(Stmt::Let{
            "sum", TelosType{TypeKind::U32},
            Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b"))});
        fn.body.push_back(Stmt::Let{
            "q", TelosType{TypeKind::U32},
            Expr::make_binary(BinaryOp::Div, Expr::make_var("sum"), Expr::make_var("b"))});
        fn.body.push_back(Stmt::Let{
            "r", TelosType{TypeKind::U32},
            Expr::make_binary(BinaryOp::Rem, Expr::make_var("sum"), Expr::make_var("b"))});
        fn.body.push_back(Stmt::Let{
            "sh", TelosType{TypeKind::U32},
            Expr::make_binary(BinaryOp::Shr, Expr::make_var("q"), Expr::make_var("s"))});
        fn.body.push_back(Stmt::Let{
            "m", TelosType{TypeKind::U32},
            Expr::make_binary(
                BinaryOp::BitXor,
                Expr::make_unary(UnaryOp::BitNot, Expr::make_var("sh")),
                Expr::make_var("r"))});
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("m"), Expr::make_var("a"))});
        mod.functions.push_back(std::move(fn));
    }

    // 2. fp_and_cast_ops(x: f64, y: f64, a: f32, n: i32) -> bool
    {
        FuncDecl fn;
        fn.id = "fn:fp_and_cast_ops";
        fn.name = "fp_and_cast_ops";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"x", TelosType{TypeKind::F64}},
            ParamDecl{"y", TelosType{TypeKind::F64}},
            ParamDecl{"a", TelosType{TypeKind::F32}},
            ParamDecl{"n", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::Bool};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_f64(-1000.0)));
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("x"), Expr::make_f64(1000.0)));

        fn.body.push_back(Stmt::Let{
            "sum", TelosType{TypeKind::F64},
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_binary(BinaryOp::Mul, Expr::make_var("x"), Expr::make_var("y")),
                Expr::make_cast(TelosType{TypeKind::F64}, Expr::make_var("a")))});
        fn.body.push_back(Stmt::Let{
            "xi", TelosType{TypeKind::I32},
            Expr::make_cast(TelosType{TypeKind::I32}, Expr::make_var("x"))});
        fn.body.push_back(Stmt::Let{
            "nf", TelosType{TypeKind::F64},
            Expr::make_cast(TelosType{TypeKind::F64}, Expr::make_var("n"))});
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("sum"), Expr::make_var("nf")),
                Expr::make_binary(
                    BinaryOp::Neq,
                    Expr::make_var("x"),
                    Expr::make_cast(TelosType{TypeKind::F64}, Expr::make_var("xi"))))});
        mod.functions.push_back(std::move(fn));
    }

    // 3. scale_mut_slice(s: mut_slice<i32>, factor: i32) -> void (WriteMem)
    {
        FuncDecl fn;
        fn.id = "fn:scale_mut_slice";
        fn.name = "scale_mut_slice";
        fn.export_c = true;
        fn.effects = EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})},
            ParamDecl{"factor", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        std::vector<Expr> invs = {
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
                Expr::make_binary(
                    BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")))),
        };
        std::vector<Stmt> lbody;
        lbody.push_back(Stmt::make_slice_set(
            "s",
            Expr::make_var("i"),
            Expr::make_binary(
                BinaryOp::Mul,
                Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i")),
                Expr::make_var("factor"))));
        lbody.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i")),
            std::move(lbody)));
        mod.functions.push_back(std::move(fn));
    }

    // 4. box_buf_raii(n: i64, early: bool) -> i32 (Alloc, requires n >= 0)
    {
        FuncDecl fn;
        fn.id = "fn:box_buf_raii";
        fn.name = "box_buf_raii";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.params = {
            ParamDecl{"n", TelosType{TypeKind::I64}},
            ParamDecl{"early", TelosType{TypeKind::Bool}},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i64(0)));

        fn.body.push_back(Stmt::Let{
            "bx_res",
            TelosType::make_result(TelosType::make_box(TelosType{TypeKind::I32}), TelosType{TypeKind::I32}),
            Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(42)),
        });

        std::vector<MatchArm> buf_arms;
        {
            Stmt::If if_early;
            if_early.cond = Expr::make_var("early");
            if_early.then_body.push_back(Stmt::Return{Expr::make_deref(Expr::make_var("bx"))});
            buf_arms.push_back(MatchArm{
                "Ok",
                std::string("b"),
                {
                    std::move(if_early),
                    Stmt::Return{Expr::make_cast(TelosType{TypeKind::I32}, Expr::make_buf_len(Expr::make_var("b")))},
                },
            });
            buf_arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_var("e")}}});
        }

        std::vector<MatchArm> box_arms;
        box_arms.push_back(MatchArm{
            "Ok",
            std::string("bx"),
            {
                Stmt::make_match(
                    Expr::make_buf_alloc(TelosType{TypeKind::I32}, Expr::make_var("n")),
                    std::move(buf_arms)),
            },
        });
        box_arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_var("e")}}});
        fn.body.push_back(Stmt::make_match(Expr::make_var("bx_res"), std::move(box_arms)));
        mod.functions.push_back(std::move(fn));
    }

    // 5. Simple u32, u64, f32, f64 JIT test functions for run_tests_jit
    {
        FuncDecl fn;
        fn.id = "fn:add_u32";
        fn.name = "add_u32";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::U32}},
            ParamDecl{"b", TelosType{TypeKind::U32}},
        };
        fn.ret_type = TelosType{TypeKind::U32};
        fn.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b"))});
        mod.functions.push_back(std::move(fn));

        mod.tests.push_back(TestDecl{
            "t_add_u32",
            "fn:add_u32",
            {Expr::make_u32(100u), Expr::make_u32(23u)},
            Expr::make_u32(123u),
        });
    }
    {
        FuncDecl fn;
        fn.id = "fn:add_u64";
        fn.name = "add_u64";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::U64}},
            ParamDecl{"b", TelosType{TypeKind::U64}},
        };
        fn.ret_type = TelosType{TypeKind::U64};
        fn.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b"))});
        mod.functions.push_back(std::move(fn));

        mod.tests.push_back(TestDecl{
            "t_add_u64",
            "fn:add_u64",
            {Expr::make_u64(10ULL), Expr::make_u64(32ULL)},
            Expr::make_u64(42ULL),
        });
    }
    {
        FuncDecl fn;
        fn.id = "fn:mul_f32";
        fn.name = "mul_f32";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::F32}},
            ParamDecl{"b", TelosType{TypeKind::F32}},
        };
        fn.ret_type = TelosType{TypeKind::F32};
        fn.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Mul, Expr::make_var("a"), Expr::make_var("b"))});
        mod.functions.push_back(std::move(fn));

        mod.tests.push_back(TestDecl{
            "t_mul_f32",
            "fn:mul_f32",
            {Expr::make_f32(1.5f), Expr::make_f32(4.0f)},
            Expr::make_f32(6.0f),
        });
    }
    {
        FuncDecl fn;
        fn.id = "fn:mul_f64";
        fn.name = "mul_f64";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::F64}},
            ParamDecl{"b", TelosType{TypeKind::F64}},
        };
        fn.ret_type = TelosType{TypeKind::F64};
        fn.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Mul, Expr::make_var("a"), Expr::make_var("b"))});
        mod.functions.push_back(std::move(fn));

        mod.tests.push_back(TestDecl{
            "t_mul_f64",
            "fn:mul_f64",
            {Expr::make_f64(2.5), Expr::make_f64(4.0)},
            Expr::make_f64(10.0),
        });
    }

    TelosVerifyOptions vopts;
    vopts.strict_overflow_checks = false;
    const auto ver = TelosVerifier::verify(mod, vopts);
    if (!ver.ok) {
        for (const auto& d : ver.diagnostics) {
            std::cerr << "v4_ir verify diag: " << d.code << " @ " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(ver.ok && ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
        *ver.verified, CodegenOptions{.opt_level = OptLevel::O0, .emit_node_metadata = false});
    if (!ir_o0.ok) {
        std::cerr << "v4_ir emit_ir O0 error: " << ir_o0.error << "\n";
    }
    CHECK(ir_o0.ok);

    // Extract u32_ops body and verify unsigned ops (NO nsw!)
    {
        const auto pos = ir_o0.llvm_ir.find("define zeroext i1 @u32_ops(");
        CHECK(pos != std::string::npos);
        if (pos != std::string::npos) {
            const auto end = ir_o0.llvm_ir.find("\n}\n", pos);
            const std::string body = ir_o0.llvm_ir.substr(pos, end - pos);
            CHECK(body.find("add i32") != std::string::npos);
            CHECK(body.find("add nsw") == std::string::npos);
            CHECK(body.find("udiv i32") != std::string::npos);
            CHECK(body.find("urem i32") != std::string::npos);
            CHECK(body.find("lshr i32") != std::string::npos);
            CHECK(body.find("icmp ult i32") != std::string::npos);
            CHECK(body.find("xor i32") != std::string::npos);
        }
    }

    // Verify float ops & casts (including IEEE-754 fcmp une for !=)
    {
        const auto pos = ir_o0.llvm_ir.find("define zeroext i1 @fp_and_cast_ops(");
        CHECK(pos != std::string::npos);
        if (pos != std::string::npos) {
            const auto end = ir_o0.llvm_ir.find("\n}\n", pos);
            const std::string body = ir_o0.llvm_ir.substr(pos, end - pos);
            CHECK(body.find("fmul double") != std::string::npos);
            CHECK(body.find("fadd double") != std::string::npos);
            CHECK(body.find("fpext float") != std::string::npos);
            CHECK(body.find("fptosi double") != std::string::npos);
            CHECK(body.find("sitofp i32") != std::string::npos);
            CHECK(body.find("fcmp olt double") != std::string::npos);
            CHECK(body.find("fcmp une double") != std::string::npos);
        }
    }

    // Verify mut_slice<i32> SliceSet: inbounds GEP + store, zero bounds traps
    {
        const auto pos = ir_o0.llvm_ir.find("define void @scale_mut_slice(");
        CHECK(pos != std::string::npos);
        if (pos != std::string::npos) {
            const auto end = ir_o0.llvm_ir.find("\n}\n", pos);
            const std::string body = ir_o0.llvm_ir.substr(pos, end - pos);
            CHECK(body.find("getelementptr inbounds i32") != std::string::npos);
            CHECK(body.find("store i32") != std::string::npos);
            CHECK(body.find("abort") == std::string::npos);
            CHECK(body.find("trap") == std::string::npos);
        }
    }

    // Verify box_new / buf_alloc emit malloc and free on both early return & normal exit
    {
        const auto pos = ir_o0.llvm_ir.find("define i32 @box_buf_raii(");
        CHECK(pos != std::string::npos);
        if (pos != std::string::npos) {
            const auto end = ir_o0.llvm_ir.find("\n}\n", pos);
            const std::string body = ir_o0.llvm_ir.substr(pos, end - pos);
            CHECK(body.find("call ptr @malloc(") != std::string::npos);
            // Count free calls: at least 2 (box + buf drop paths)
            size_t free_count = 0;
            size_t search_pos = 0;
            while ((search_pos = body.find("call void @free(", search_pos)) != std::string::npos) {
                ++free_count;
                search_pos += 16;
            }
            CHECK(free_count >= 2);
        }
    }

    // Verify -O2 optimization passes verifyModule cleanly too
    const CodegenResult ir_o2 = TelosLlvmBackend::emit_ir(
        *ver.verified, CodegenOptions{.opt_level = OptLevel::O2, .emit_node_metadata = false});
    if (!ir_o2.ok) {
        std::cerr << "v4_ir emit_ir O2 error: " << ir_o2.error << "\n";
    }
    CHECK(ir_o2.ok);

    // Verify JIT test thunks work for u32, u64, f32 & f64!
    const TestSuiteRunResult tres = TelosLlvmBackend::run_tests_jit(
        *ver.verified, CodegenOptions{.opt_level = OptLevel::O2});
    if (!tres.ok) {
        std::cerr << "v4_ir run_tests_jit error: " << tres.error << "\n";
    }
    CHECK(tres.ok);
    CHECK(tres.passed_tests == 4);
    CHECK(tres.failed_tests == 0);
}

// ============================================================================
// Test 10: v0.4 C11 & C++20 Header Emission Parity (ZERO Warnings)
// ============================================================================

void test_v4_c_abi_header_c11_and_cpp20() {
    using namespace telos;

    TempDirGuard tmp("telos_v4_hdr_test");

    TelosModule mod;
    mod.ir_version = 4;
    mod.module_name = "v4_hdr_api";

    mod.structs.push_back(StructDecl{
        "Vec2f",
        {{"x", TelosType{TypeKind::F32}}, {"y", TelosType{TypeKind::F32}}},
    });
    mod.structs.push_back(StructDecl{
        "Vec2d",
        {{"x", TelosType{TypeKind::F64}}, {"y", TelosType{TypeKind::F64}}},
    });
    // Recursive struct via Box<Self>
    mod.structs.push_back(StructDecl{
        "Node",
        {
            {"val", TelosType{TypeKind::I32}},
            {"next",
             TelosType::make_result(
                 TelosType::make_box(TelosType::make_struct("Node")),
                 TelosType{TypeKind::I32})},
        },
    });

    {
        FuncDecl fn;
        fn.id = "fn:numerics_api";
        fn.name = "numerics_api";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::U32}},
            ParamDecl{"b", TelosType{TypeKind::U64}},
            ParamDecl{"c", TelosType{TypeKind::F32}},
            ParamDecl{"d", TelosType{TypeKind::F64}},
        };
        fn.ret_type = TelosType{TypeKind::F64};
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_var("d"),
                Expr::make_cast(TelosType{TypeKind::F64}, Expr::make_var("c")))});
        mod.functions.push_back(std::move(fn));
    }
    {
        FuncDecl fn;
        fn.id = "fn:vec2f_api";
        fn.name = "vec2f_api";
        fn.export_c = true;
        fn.params = {ParamDecl{"v", TelosType::make_struct("Vec2f")}};
        fn.ret_type = TelosType::make_struct("Vec2f");
        fn.body.push_back(Stmt::Return{Expr::make_var("v")});
        mod.functions.push_back(std::move(fn));
    }
    {
        FuncDecl fn;
        fn.id = "fn:vec2d_api";
        fn.name = "vec2d_api";
        fn.export_c = true;
        fn.params = {ParamDecl{"v", TelosType::make_struct("Vec2d")}};
        fn.ret_type = TelosType::make_struct("Vec2d");
        fn.body.push_back(Stmt::Return{Expr::make_var("v")});
        mod.functions.push_back(std::move(fn));
    }
    {
        FuncDecl fn;
        fn.id = "fn:mut_slice_api";
        fn.name = "mut_slice_api";
        fn.export_c = true;
        fn.effects = EffectBits::WriteMem;
        fn.params = {ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Return{Expr::make_slice_len(Expr::make_var("s"))});
        mod.functions.push_back(std::move(fn));
    }
    {
        FuncDecl fn;
        fn.id = "fn:box_api";
        fn.name = "box_api";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType::make_result(
            TelosType::make_box(TelosType{TypeKind::I32}), TelosType{TypeKind::I32});
        fn.body.push_back(
            Stmt::Return{Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_var("x"))});
        mod.functions.push_back(std::move(fn));
    }
    {
        FuncDecl fn;
        fn.id = "fn:buf_api";
        fn.name = "buf_api";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType::make_result(
            TelosType::make_buf(TelosType{TypeKind::I32}), TelosType{TypeKind::I32});
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i64(0)));
        fn.body.push_back(
            Stmt::Return{Expr::make_buf_alloc(TelosType{TypeKind::I32}, Expr::make_var("n"))});
        mod.functions.push_back(std::move(fn));
    }
    // East-const pointer qualification regression: ref<box<i32>> and slice<box<str_z>>
    {
        FuncDecl fn;
        fn.id = "fn:east_const_api";
        fn.name = "east_const_api";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"rb", TelosType::make_ref(TelosType::make_box(TelosType{TypeKind::I32}))},
            ParamDecl{"sb", TelosType::make_slice(TelosType::make_box(TelosType{TypeKind::StrZ}))},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Return{Expr::make_slice_len(Expr::make_var("sb"))});
        mod.functions.push_back(std::move(fn));
    }

    const auto ver = TelosVerifier::verify(mod);
    if (!ver.ok) {
        for (const auto& d : ver.diagnostics) {
            std::cerr << "v4_hdr verify diag: " << d.code << " @ " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(ver.ok && ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
    CHECK(hdr.find("double numerics_api(uint32_t a, uint64_t b, float c, double d);") !=
          std::string::npos);
    CHECK(hdr.find("typedef struct Vec2f { float x; float y; } Vec2f;") != std::string::npos);
    CHECK(hdr.find("typedef struct Vec2d { double x; double y; } Vec2d;") != std::string::npos);
    CHECK(hdr.find("typedef struct telos_mut_slice_i32 { int32_t* data; int64_t len; } telos_mut_slice_i32;") !=
          std::string::npos);
    CHECK(hdr.find("int64_t mut_slice_api(telos_mut_slice_i32 s);") != std::string::npos);
    CHECK(hdr.find("typedef struct telos_buf_i32 { int32_t* data; int64_t len; } telos_buf_i32;") !=
          std::string::npos);
    CHECK(hdr.find("telos_result_B_i32_i32 box_api(int32_t x);") != std::string::npos);
    CHECK(hdr.find("telos_result_F_i32_i32 buf_api(int64_t n);") != std::string::npos);
    CHECK(hdr.find("telos_result_B_S4_Node_i32") != std::string::npos);
    CHECK(hdr.find("int64_t east_const_api(int32_t* const* rb, telos_slice_B_str_z sb);") !=
          std::string::npos);
    CHECK(hdr.find("typedef struct telos_slice_B_str_z { const char** const* data; int64_t len; } telos_slice_B_str_z;") !=
          std::string::npos);

    const auto hdr_path = tmp.dir / "v4_api.h";
    const auto c_path = tmp.dir / "use_c11.c";
    const auto cpp_path = tmp.dir / "use_cpp20.cpp";
    const auto c_obj = tmp.dir / "use_c11.o";
    const auto cpp_obj = tmp.dir / "use_cpp20.o";
    CHECK(write_text_file(hdr_path, hdr));

    const char* use_src =
        "#include \"v4_api.h\"\n"
        "int check_types(void) {\n"
        "    Vec2f vf = {1.5f, 2.5f};\n"
        "    Vec2d vd = {3.25, 4.75};\n"
        "    int32_t arr[2] = {10, 20};\n"
        "    telos_mut_slice_i32 ms = {arr, 2};\n"
        "    telos_buf_i32 bf = {arr, 2};\n"
        "    Node nd;\n"
        "    nd.val = 7;\n"
        "    nd.next.tag = 1;\n"
        "    nd.next.payload.err = 0;\n"
        "    int32_t v = 42;\n"
        "    int32_t* vp = &v;\n"
        "    const char* s = \"hi\";\n"
        "    const char** sp = &s;\n"
        "    telos_slice_B_str_z sb = {&sp, 1};\n"
        "    if (0) { (void)east_const_api(&vp, sb); }\n"
        "    (void)vf; (void)vd; (void)ms; (void)bf; (void)nd;\n"
        "    return 0;\n"
        "}\n";
    CHECK(write_text_file(c_path, use_src));
    CHECK(write_text_file(cpp_path, use_src));

    const ProcResult cc_res = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-c",
         c_path.string(), "-o", c_obj.string()},
        true);
    if (cc_res.exit_code != 0) {
        std::cerr << "v4_hdr cc stderr:\n" << cc_res.stderr_data << "\nHeader:\n" << hdr << "\n";
    }
    CHECK(cc_res.spawned && cc_res.exit_code == 0);

    const ProcResult cxx_res = spawn_process(
        {"c++", "-std=c++20", "-Wall", "-Wextra", "-Werror", "-c",
         cpp_path.string(), "-o", cpp_obj.string()},
        true);
    if (cxx_res.exit_code != 0) {
        std::cerr << "v4_hdr c++ stderr:\n" << cxx_res.stderr_data << "\nHeader:\n" << hdr << "\n";
    }
    CHECK(cxx_res.spawned && cxx_res.exit_code == 0);
}

// ============================================================================
// Test 11: v0.4 Native AOT Parity vs clang-18 -O2 (Numerics, SSE ABI, MutSlice, RAII)
// ============================================================================

void test_v4_native_aot_numerics_mut_slice_and_raii_parity() {
    using namespace telos;

    TempDirGuard tmp("telos_v4_aot_parity");

    TelosModule mod;
    mod.ir_version = 4;
    mod.module_name = "v4_aot_lib";

    mod.structs.push_back(StructDecl{
        "Vec2f",
        {{"x", TelosType{TypeKind::F32}}, {"y", TelosType{TypeKind::F32}}},
    });
    mod.structs.push_back(StructDecl{
        "Vec2d",
        {{"x", TelosType{TypeKind::F64}}, {"y", TelosType{TypeKind::F64}}},
    });
    mod.structs.push_back(StructDecl{
        "MixID",
        {{"a", TelosType{TypeKind::I64}}, {"b", TelosType{TypeKind::F64}}},
    });
    mod.structs.push_back(StructDecl{
        "MixDI",
        {{"a", TelosType{TypeKind::F64}}, {"b", TelosType{TypeKind::I64}}},
    });
    mod.structs.push_back(StructDecl{
        "Pair32",
        {{"x", TelosType{TypeKind::I32}}, {"y", TelosType{TypeKind::I32}}},
    });
    mod.structs.push_back(StructDecl{
        "HeapOwner",
        {
            {"val", TelosType{TypeKind::I32}},
            {"inner",
             TelosType::make_result(
                 TelosType::make_box(TelosType{TypeKind::I32}),
                 TelosType{TypeKind::I32})},
        },
    });

    // 1. fnv1a_u64(s: slice<u8>) -> u64
    {
        FuncDecl fn;
        fn.id = "fn:fnv1a_u64";
        fn.name = "fnv1a_u64";
        fn.export_c = true;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::U8})}};
        fn.ret_type = TelosType{TypeKind::U64};

        fn.body.push_back(Stmt::Let{"h", TelosType{TypeKind::U64}, Expr::make_u64(14695981039346656037ULL)});
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        std::vector<Expr> invs = {
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
                Expr::make_binary(
                    BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")))),
        };
        std::vector<Stmt> lbody;
        lbody.push_back(Stmt::Assign{
            "h",
            Expr::make_binary(
                BinaryOp::BitXor,
                Expr::make_var("h"),
                Expr::make_cast(
                    TelosType{TypeKind::U64},
                    Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i")))),
        });
        lbody.push_back(Stmt::Assign{
            "h",
            Expr::make_binary(BinaryOp::Mul, Expr::make_var("h"), Expr::make_u64(1099511628211ULL)),
        });
        lbody.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i")),
            std::move(lbody)));
        fn.body.push_back(Stmt::Return{Expr::make_var("h")});
        mod.functions.push_back(std::move(fn));
    }

    // 2. dot_f64(xs: slice<f64>, ys: slice<f64>) -> f64 (requires len(xs) == len(ys))
    {
        FuncDecl fn;
        fn.id = "fn:dot_f64";
        fn.name = "dot_f64";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"xs", TelosType::make_slice(TelosType{TypeKind::F64})},
            ParamDecl{"ys", TelosType::make_slice(TelosType{TypeKind::F64})},
        };
        fn.ret_type = TelosType{TypeKind::F64};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_slice_len(Expr::make_var("xs")),
            Expr::make_slice_len(Expr::make_var("ys"))));

        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::F64}, Expr::make_f64(0.0)});
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        std::vector<Expr> invs = {
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
                Expr::make_binary(
                    BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("xs")))),
        };
        std::vector<Stmt> lbody;
        lbody.push_back(Stmt::Assign{
            "acc",
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_var("acc"),
                Expr::make_binary(
                    BinaryOp::Mul,
                    Expr::make_slice_index(Expr::make_var("xs"), Expr::make_var("i")),
                    Expr::make_slice_index(Expr::make_var("ys"), Expr::make_var("i")))),
        });
        lbody.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("xs"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("xs")), Expr::make_var("i")),
            std::move(lbody)));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));
    }

    // 3. float_neq(a: f64, b: f64) -> bool (tests IEEE-754 NaN != NaN == true!)
    {
        FuncDecl fn;
        fn.id = "fn:float_neq";
        fn.name = "float_neq";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::F64}},
            ParamDecl{"b", TelosType{TypeKind::F64}},
        };
        fn.ret_type = TelosType{TypeKind::Bool};
        fn.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Neq, Expr::make_var("a"), Expr::make_var("b"))});
        mod.functions.push_back(std::move(fn));
    }

    // 4. add_vec2f(a: Vec2f, b: Vec2f) -> Vec2f (<2 x float> SSE SysV ABI!)
    {
        FuncDecl fn;
        fn.id = "fn:add_vec2f";
        fn.name = "add_vec2f";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType::make_struct("Vec2f")},
            ParamDecl{"b", TelosType::make_struct("Vec2f")},
        };
        fn.ret_type = TelosType::make_struct("Vec2f");
        fn.body.push_back(Stmt::Return{Expr::make_struct_init(
            "Vec2f",
            {
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("a"), "x"),
                    Expr::make_field_get(Expr::make_var("b"), "x")),
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("a"), "y"),
                    Expr::make_field_get(Expr::make_var("b"), "y")),
            })});
        mod.functions.push_back(std::move(fn));
    }

    // 5. add_vec2d(a: Vec2d, b: Vec2d) -> Vec2d ({ double, double } SSE SysV ABI!)
    {
        FuncDecl fn;
        fn.id = "fn:add_vec2d";
        fn.name = "add_vec2d";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType::make_struct("Vec2d")},
            ParamDecl{"b", TelosType::make_struct("Vec2d")},
        };
        fn.ret_type = TelosType::make_struct("Vec2d");
        fn.body.push_back(Stmt::Return{Expr::make_struct_init(
            "Vec2d",
            {
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("a"), "x"),
                    Expr::make_field_get(Expr::make_var("b"), "x")),
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("a"), "y"),
                    Expr::make_field_get(Expr::make_var("b"), "y")),
            })});
        mod.functions.push_back(std::move(fn));
    }

    // 6. swap_mix_id(m: MixID) -> MixDI ({ i64, double } -> { double, i64 } mixed SysV ABI!)
    {
        FuncDecl fn;
        fn.id = "fn:swap_mix_id";
        fn.name = "swap_mix_id";
        fn.export_c = true;
        fn.params = {ParamDecl{"m", TelosType::make_struct("MixID")}};
        fn.ret_type = TelosType::make_struct("MixDI");
        fn.body.push_back(Stmt::Return{Expr::make_struct_init(
            "MixDI",
            {
                Expr::make_binary(
                    BinaryOp::Mul,
                    Expr::make_field_get(Expr::make_var("m"), "b"),
                    Expr::make_f64(2.0)),
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("m"), "a"),
                    Expr::make_i64(7)),
            })});
        mod.functions.push_back(std::move(fn));
    }

    // 7. cast_roundtrip(i: i32, u: u64, d: f64) -> i64
    {
        FuncDecl fn;
        fn.id = "fn:cast_roundtrip";
        fn.name = "cast_roundtrip";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"i", TelosType{TypeKind::I32}},
            ParamDecl{"u", TelosType{TypeKind::U64}},
            ParamDecl{"d", TelosType{TypeKind::F64}},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("d"), Expr::make_f64(-10000.0)));
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("d"), Expr::make_f64(10000.0)));

        fn.body.push_back(Stmt::Let{
            "a", TelosType{TypeKind::I64},
            Expr::make_cast(TelosType{TypeKind::I64}, Expr::make_var("i"))});
        fn.body.push_back(Stmt::Let{
            "b", TelosType{TypeKind::I64},
            Expr::make_cast(
                TelosType{TypeKind::I64},
                Expr::make_binary(BinaryOp::BitAnd, Expr::make_var("u"), Expr::make_u64(0xFFFFULL)))});
        fn.body.push_back(Stmt::Let{
            "c", TelosType{TypeKind::I64},
            Expr::make_cast(TelosType{TypeKind::I64}, Expr::make_var("d"))});
        fn.body.push_back(Stmt::Let{
            "nz", TelosType{TypeKind::Bool},
            Expr::make_cast(TelosType{TypeKind::Bool}, Expr::make_var("i"))});
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_var("a"),
                    Expr::make_binary(BinaryOp::Add, Expr::make_var("b"), Expr::make_var("c"))),
                Expr::make_cast(TelosType{TypeKind::I64}, Expr::make_var("nz")))});
        mod.functions.push_back(std::move(fn));
    }

    // 8. scale_mut_slice(s: mut_slice<i32>, factor: i32) -> void
    {
        FuncDecl fn;
        fn.id = "fn:scale_mut_slice";
        fn.name = "scale_mut_slice";
        fn.export_c = true;
        fn.effects = EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"s", TelosType::make_mut_slice(TelosType{TypeKind::I32})},
            ParamDecl{"factor", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        std::vector<Expr> invs = {
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
                Expr::make_binary(
                    BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")))),
        };
        std::vector<Stmt> lbody;
        lbody.push_back(Stmt::make_slice_set(
            "s",
            Expr::make_var("i"),
            Expr::make_binary(
                BinaryOp::Mul,
                Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i")),
                Expr::make_var("factor"))));
        lbody.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i")),
            std::move(lbody)));
        mod.functions.push_back(std::move(fn));
    }

    // 9. Helper sum_i32_slice(s: slice<i32>) -> i64
    {
        FuncDecl fn;
        fn.id = "fn:sum_i32_slice";
        fn.name = "sum_i32_slice";
        fn.export_c = false;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        std::vector<Expr> invs = {
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
                Expr::make_binary(
                    BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s")))),
        };
        std::vector<Stmt> lbody;
        lbody.push_back(Stmt::Assign{
            "acc",
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_var("acc"),
                Expr::make_cast(
                    TelosType{TypeKind::I64},
                    Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i")))),
        });
        lbody.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("s"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")), Expr::make_var("i")),
            std::move(lbody)));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));
    }

    // 10. box_early_return(val: i32, early: bool) -> result<box<i32>, i32>
    // Allocates b1(val) and b2(val+100), deref-assigns *b1 = val*2,
    // if early returns Ok(b1) (dropping b2!) else returns Ok(b2) (dropping b1!).
    {
        FuncDecl fn;
        fn.id = "fn:box_early_return";
        fn.name = "box_early_return";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.params = {
            ParamDecl{"val", TelosType{TypeKind::I32}},
            ParamDecl{"early", TelosType{TypeKind::Bool}},
        };
        const TelosType box_i32 = TelosType::make_box(TelosType{TypeKind::I32});
        fn.ret_type = TelosType::make_result(box_i32, TelosType{TypeKind::I32});

        Stmt::If if_early;
        if_early.cond = Expr::make_var("early");
        if_early.then_body.push_back(Stmt::Return{
            Expr::make_ok(box_i32, TelosType{TypeKind::I32}, Expr::make_var("b1"))});

        std::vector<MatchArm> arms2;
        arms2.push_back(MatchArm{
            "Ok",
            std::string("b2"),
            {
                Stmt::make_deref_assign(
                    "b1", Expr::make_binary(BinaryOp::Mul, Expr::make_var("val"), Expr::make_i32(2))),
                std::move(if_early),
                Stmt::Return{Expr::make_ok(box_i32, TelosType{TypeKind::I32}, Expr::make_var("b2"))},
            },
        });
        arms2.push_back(MatchArm{
            "Err",
            std::string("e2"),
            {Stmt::Return{Expr::make_err(box_i32, TelosType{TypeKind::I32}, Expr::make_var("e2"))}},
        });

        std::vector<MatchArm> arms1;
        arms1.push_back(MatchArm{
            "Ok",
            std::string("b1"),
            {
                Stmt::make_match(
                    Expr::make_box_new(
                        TelosType{TypeKind::I32},
                        Expr::make_binary(BinaryOp::Add, Expr::make_var("val"), Expr::make_i32(100))),
                    std::move(arms2)),
            },
        });
        arms1.push_back(MatchArm{
            "Err",
            std::string("e1"),
            {Stmt::Return{Expr::make_err(box_i32, TelosType{TypeKind::I32}, Expr::make_var("e1"))}},
        });

        fn.body.push_back(Stmt::make_match(
            Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_var("val")),
            std::move(arms1)));
        mod.functions.push_back(std::move(fn));
    }

    // 11. box_pair_mutate(x: i32, y: i32) -> i32 (tests FieldSet & FieldGet on Box<Struct> + drop!)
    {
        FuncDecl fn;
        fn.id = "fn:box_pair_mutate";
        fn.name = "box_pair_mutate";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.params = {
            ParamDecl{"x", TelosType{TypeKind::I32}},
            ParamDecl{"y", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::I32};

        std::vector<MatchArm> arms;
        arms.push_back(MatchArm{
            "Ok",
            std::string("bp"),
            {
                Stmt::make_field_set(
                    "bp", "x",
                    Expr::make_binary(
                        BinaryOp::Add,
                        Expr::make_field_get(Expr::make_var("bp"), "x"),
                        Expr::make_i32(10))),
                Stmt::Return{Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("bp"), "x"),
                    Expr::make_field_get(Expr::make_var("bp"), "y"))},
            },
        });
        arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_var("e")}}});
        fn.body.push_back(Stmt::make_match(
            Expr::make_box_new(
                TelosType::make_struct("Pair32"),
                Expr::make_struct_init("Pair32", {Expr::make_var("x"), Expr::make_var("y")})),
            std::move(arms)));
        mod.functions.push_back(std::move(fn));
    }

    // 12. buf_fill_and_sum(n: i64) -> i64 (Alloc | WriteMem, requires n >= 0)
    // Allocates buf<i32>(n), fills b[i] = i + 1 via SliceSet, scales via scale_mut_slice(buf_as_mut_slice(b), 3),
    // sums via sum_i32_slice(buf_as_slice(b)), and drops b deterministically on exit!
    {
        FuncDecl fn;
        fn.id = "fn:buf_fill_and_sum";
        fn.name = "buf_fill_and_sum";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc | EffectBits::WriteMem;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I64}}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i64(0)));

        std::vector<Stmt> ok_body;
        ok_body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        std::vector<Expr> invs = {
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
                Expr::make_binary(
                    BinaryOp::Lte, Expr::make_var("i"), Expr::make_buf_len(Expr::make_var("b")))),
        };
        std::vector<Stmt> lbody;
        lbody.push_back(Stmt::make_slice_set(
            "b",
            Expr::make_var("i"),
            Expr::make_cast(
                TelosType{TypeKind::I32},
                Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1)))));
        lbody.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});
        ok_body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::Lt, Expr::make_var("i"), Expr::make_buf_len(Expr::make_var("b"))),
            std::move(invs),
            Expr::make_binary(
                BinaryOp::Sub, Expr::make_buf_len(Expr::make_var("b")), Expr::make_var("i")),
            std::move(lbody)));
        ok_body.push_back(Stmt::ExprStmt{Expr::make_call(
            "fn:scale_mut_slice", {Expr::make_buf_as_mut_slice("b"), Expr::make_i32(3)})});
        ok_body.push_back(Stmt::Return{Expr::make_call(
            "fn:sum_i32_slice", {Expr::make_buf_as_slice("b")})});

        std::vector<MatchArm> arms;
        arms.push_back(MatchArm{"Ok", std::string("b"), std::move(ok_body)});
        arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i64(-1)}}});
        fn.body.push_back(Stmt::make_match(
            Expr::make_buf_alloc(TelosType{TypeKind::I32}, Expr::make_var("n")),
            std::move(arms)));
        mod.functions.push_back(std::move(fn));
    }

    // 13. res_f64_f64(ok: bool, v: f64) -> result<f64, f64> (SysV { i64, double }!)
    {
        FuncDecl fn;
        fn.id = "fn:res_f64_f64";
        fn.name = "res_f64_f64";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"ok", TelosType{TypeKind::Bool}},
            ParamDecl{"v", TelosType{TypeKind::F64}},
        };
        fn.ret_type = TelosType::make_result(TelosType{TypeKind::F64}, TelosType{TypeKind::F64});
        Stmt::If if_ok;
        if_ok.cond = Expr::make_var("ok");
        if_ok.then_body.push_back(Stmt::Return{Expr::make_ok(
            TelosType{TypeKind::F64},
            TelosType{TypeKind::F64},
            Expr::make_binary(BinaryOp::Add, Expr::make_var("v"), Expr::make_f64(1.5)))});
        if_ok.else_body.push_back(Stmt::Return{Expr::make_err(
            TelosType{TypeKind::F64},
            TelosType{TypeKind::F64},
            Expr::make_unary(UnaryOp::Neg, Expr::make_var("v")))});
        fn.body.push_back(std::move(if_ok));
        mod.functions.push_back(std::move(fn));
    }

    // 14. box_overwrite_and_struct_drop(a: i32, b: i32) -> i32
    // Exercises Stmt::Assign overwrite drop on Result<Box<i32>, i32> AND struct drop helper
    // (__telos_drop_S9_HeapOwner) recursively dropping nested Result<Box<i32>, i32>!
    {
        FuncDecl fn;
        fn.id = "fn:box_overwrite_and_struct_drop";
        fn.name = "box_overwrite_and_struct_drop";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.params = {
            ParamDecl{"a", TelosType{TypeKind::I32}},
            ParamDecl{"b", TelosType{TypeKind::I32}},
        };
        fn.ret_type = TelosType{TypeKind::I32};
        const TelosType res_box_i32 = TelosType::make_result(
            TelosType::make_box(TelosType{TypeKind::I32}), TelosType{TypeKind::I32});
        const TelosType owner_ty = TelosType::make_struct("HeapOwner");

        // Allocate r = box_new(a), overwrite r = box_new(b) (drops first box!), then match r.
        fn.body.push_back(Stmt::Let{
            "r", res_box_i32, Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_var("a"))});
        fn.body.push_back(Stmt::Assign{
            "r", Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_var("b"))});

        // Build HeapOwner { val: a, inner: box_new(b) }, read owner.val, drop owner on return!
        fn.body.push_back(Stmt::Let{
            "owner",
            owner_ty,
            Expr::make_struct_init(
                "HeapOwner",
                {Expr::make_var("a"),
                 Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_var("b"))}),
        });
        std::vector<MatchArm> r_arms;
        r_arms.push_back(MatchArm{
            "Ok",
            std::string("bx"),
            {Stmt::Return{Expr::make_binary(
                BinaryOp::Add,
                Expr::make_field_get(Expr::make_var("owner"), "val"),
                Expr::make_deref(Expr::make_var("bx")))}},
        });
        r_arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_var("e")}}});
        fn.body.push_back(Stmt::make_match(Expr::make_var("r"), std::move(r_arms)));
        mod.functions.push_back(std::move(fn));
    }

    TelosVerifyOptions vopts;
    vopts.strict_overflow_checks = false;
    const auto ver = TelosVerifier::verify(mod, vopts);
    if (!ver.ok) {
        for (const auto& d : ver.diagnostics) {
            std::cerr << "v4_aot verify diag: " << d.code << " @ " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(ver.ok && ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const auto hdr_path = tmp.dir / "v4_aot.h";
    const auto obj_o2_path = tmp.dir / "v4_aot_o2.o";
    const auto obj_o3_path = tmp.dir / "v4_aot_o3.o";
    const auto harness_c = tmp.dir / "v4_harness.c";
    const auto ref_c = tmp.dir / "v4_ref.c";
    const auto exe_o2 = tmp.dir / "v4_telos_o2";
    const auto exe_o3 = tmp.dir / "v4_telos_o3";
    const auto exe_clang = tmp.dir / "v4_clang_o2";

    const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
    CHECK(write_text_file(hdr_path, hdr));

    const CodegenResult o2_res = TelosLlvmBackend::emit_object(
        *ver.verified, obj_o2_path.string(), CodegenOptions{.opt_level = OptLevel::O2});
    if (!o2_res.ok) {
        std::cerr << "v4_aot O2 error: " << o2_res.error << "\n";
    }
    CHECK(o2_res.ok);

    const CodegenResult o3_res = TelosLlvmBackend::emit_object(
        *ver.verified, obj_o3_path.string(), CodegenOptions{.opt_level = OptLevel::O3});
    if (!o3_res.ok) {
        std::cerr << "v4_aot O3 error: " << o3_res.error << "\n";
    }
    CHECK(o3_res.ok);

    const char* harness_src =
        "#include \"v4_aot.h\"\n"
        "#include <inttypes.h>\n"
        "#include <math.h>\n"
        "#include <stdio.h>\n"
        "#include <stdlib.h>\n"
        "int main(void) {\n"
        "    const uint8_t msg[5] = {'t','e','l','o','s'};\n"
        "    telos_slice_u8 smsg = {msg, 5};\n"
        "    printf(\"fnv=%\" PRIu64 \"\\n\", fnv1a_u64(smsg));\n"
        "    double xs[3] = {1.5, -2.25, 4.0};\n"
        "    double ys[3] = {2.0, 4.0, -0.5};\n"
        "    telos_slice_f64 sxs = {xs, 3};\n"
        "    telos_slice_f64 sys = {ys, 3};\n"
        "    printf(\"dot=%.6f\\n\", dot_f64(sxs, sys));\n"
        "    double nan_v = (double)NAN;\n"
        "    printf(\"fneq=%d,%d,%d\\n\", (int)float_neq(nan_v, nan_v), (int)float_neq(1.0, 1.0), (int)float_neq(1.0, 2.0));\n"
        "    Vec2f vf = add_vec2f((Vec2f){1.25f, -3.5f}, (Vec2f){2.75f, 8.5f});\n"
        "    printf(\"v2f=%.4f,%.4f\\n\", (double)vf.x, (double)vf.y);\n"
        "    Vec2d vd = add_vec2d((Vec2d){10.5, -20.25}, (Vec2d){0.5, 40.75});\n"
        "    printf(\"v2d=%.4f,%.4f\\n\", vd.x, vd.y);\n"
        "    MixDI mdi = swap_mix_id((MixID){100LL, 3.25});\n"
        "    printf(\"mix=%.4f,%\" PRId64 \"\\n\", mdi.a, mdi.b);\n"
        "    printf(\"cast=%\" PRId64 \",%\" PRId64 \"\\n\", cast_roundtrip(-10, 0x123456780005ULL, 12.9), cast_roundtrip(0, 7ULL, -3.7));\n"
        "    int32_t nums[4] = {1, -2, 3, 4};\n"
        "    telos_mut_slice_i32 ms = {nums, 4};\n"
        "    scale_mut_slice(ms, 5);\n"
        "    printf(\"scale=%d,%d,%d,%d\\n\", nums[0], nums[1], nums[2], nums[3]);\n"
        "    telos_result_B_i32_i32 rb1 = box_early_return(21, true);\n"
        "    telos_result_B_i32_i32 rb2 = box_early_return(21, false);\n"
        "    printf(\"box=%d:%d %d:%d\\n\", rb1.tag, rb1.tag == 0 ? *rb1.payload.ok : -1, rb2.tag, rb2.tag == 0 ? *rb2.payload.ok : -1);\n"
        "    if (rb1.tag == 0) free(rb1.payload.ok);\n"
        "    if (rb2.tag == 0) free(rb2.payload.ok);\n"
        "    printf(\"bpair=%d\\n\", box_pair_mutate(5, 7));\n"
        "    printf(\"buf=%\" PRId64 \",%\" PRId64 \"\\n\", buf_fill_and_sum(10), buf_fill_and_sum(0));\n"
        "    telos_result_f64_f64 rff1 = res_f64_f64(true, 2.25);\n"
        "    telos_result_f64_f64 rff2 = res_f64_f64(false, 4.5);\n"
        "    printf(\"rff=%d:%.4f %d:%.4f\\n\", rff1.tag, rff1.payload.ok, rff2.tag, rff2.payload.err);\n"
        "    printf(\"rec=%d\\n\", box_overwrite_and_struct_drop(13, 29));\n"
        "    return 0;\n"
        "}\n";
    CHECK(write_text_file(harness_c, harness_src));

    const char* ref_src =
        "#include \"v4_aot.h\"\n"
        "#include <stdlib.h>\n"
        "uint64_t fnv1a_u64(telos_slice_u8 s) {\n"
        "    uint64_t h = 14695981039346656037ULL;\n"
        "    for (int64_t i = 0; i < s.len; ++i) {\n"
        "        h ^= (uint64_t)s.data[i];\n"
        "        h *= 1099511628211ULL;\n"
        "    }\n"
        "    return h;\n"
        "}\n"
        "double dot_f64(telos_slice_f64 xs, telos_slice_f64 ys) {\n"
        "    double acc = 0.0;\n"
        "    for (int64_t i = 0; i < xs.len; ++i) acc += xs.data[i] * ys.data[i];\n"
        "    return acc;\n"
        "}\n"
        "bool float_neq(double a, double b) { return a != b; }\n"
        "Vec2f add_vec2f(Vec2f a, Vec2f b) { Vec2f r = {a.x + b.x, a.y + b.y}; return r; }\n"
        "Vec2d add_vec2d(Vec2d a, Vec2d b) { Vec2d r = {a.x + b.x, a.y + b.y}; return r; }\n"
        "MixDI swap_mix_id(MixID m) { MixDI r = {m.b * 2.0, m.a + 7}; return r; }\n"
        "int64_t cast_roundtrip(int32_t i, uint64_t u, double d) {\n"
        "    return (int64_t)i + (int64_t)(u & 0xFFFFULL) + (int64_t)d + (int64_t)(i != 0);\n"
        "}\n"
        "void scale_mut_slice(telos_mut_slice_i32 s, int32_t factor) {\n"
        "    for (int64_t i = 0; i < s.len; ++i) s.data[i] *= factor;\n"
        "}\n"
        "telos_result_B_i32_i32 box_early_return(int32_t val, bool early) {\n"
        "    telos_result_B_i32_i32 r;\n"
        "    int32_t* p = (int32_t*)malloc(sizeof(int32_t));\n"
        "    if (!p) { r.tag = 1; r.payload.err = -1; return r; }\n"
        "    *p = early ? (val * 2) : (val + 100);\n"
        "    r.tag = 0; r.payload.ok = p;\n"
        "    return r;\n"
        "}\n"
        "int32_t box_pair_mutate(int32_t x, int32_t y) { return (x + 10) + y; }\n"
        "int64_t buf_fill_and_sum(int64_t n) {\n"
        "    int64_t acc = 0;\n"
        "    for (int64_t i = 0; i < n; ++i) acc += (int64_t)((int32_t)(i + 1) * 3);\n"
        "    return acc;\n"
        "}\n"
        "telos_result_f64_f64 res_f64_f64(bool ok, double v) {\n"
        "    telos_result_f64_f64 r;\n"
        "    if (ok) { r.tag = 0; r.payload.ok = v + 1.5; } else { r.tag = 1; r.payload.err = -v; }\n"
        "    return r;\n"
        "}\n"
        "int32_t box_overwrite_and_struct_drop(int32_t a, int32_t b) { return a + b; }\n";
    CHECK(write_text_file(ref_c, ref_src));

    const ProcResult cc_o2 = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror",
         harness_c.string(), obj_o2_path.string(), "-o", exe_o2.string()},
        true);
    if (cc_o2.exit_code != 0) {
        std::cerr << "v4_aot cc O2 stderr:\n" << cc_o2.stderr_data << "\nHeader:\n" << hdr << "\n";
    }
    CHECK(cc_o2.spawned && cc_o2.exit_code == 0);

    const ProcResult cc_o3 = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror",
         harness_c.string(), obj_o3_path.string(), "-o", exe_o3.string()},
        true);
    if (cc_o3.exit_code != 0) {
        std::cerr << "v4_aot cc O3 stderr:\n" << cc_o3.stderr_data << "\n";
    }
    CHECK(cc_o3.spawned && cc_o3.exit_code == 0);

    const ProcResult clang_ref = spawn_process(
        {"clang-18", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
         harness_c.string(), ref_c.string(), "-o", exe_clang.string()},
        true);
    if (clang_ref.exit_code != 0) {
        std::cerr << "v4_aot clang stderr:\n" << clang_ref.stderr_data << "\n";
    }
    CHECK(clang_ref.spawned && clang_ref.exit_code == 0);

    const ProcResult run_o2 = spawn_process({exe_o2.string()}, false);
    const ProcResult run_o3 = spawn_process({exe_o3.string()}, false);
    const ProcResult run_cl = spawn_process({exe_clang.string()}, false);
    CHECK(run_o2.spawned && run_o2.exit_code == 0);
    CHECK(run_o3.spawned && run_o3.exit_code == 0);
    CHECK(run_cl.spawned && run_cl.exit_code == 0);
    if (run_o2.stdout_data != run_cl.stdout_data) {
        std::cerr << "v4_aot O2 stdout mismatch!\nTelos O2:\n" << run_o2.stdout_data
                  << "\nClang O2:\n" << run_cl.stdout_data << "\n";
    }
    CHECK(run_o2.stdout_data == run_cl.stdout_data);
    CHECK(run_o3.stdout_data == run_cl.stdout_data);
}

// ============================================================================
// Test 12: Stage 2 Regression — Real malloc/free Allocation-Balance RAII Proof
//          + x86-64 System V SSE Edge Cases + Numeric Edge Casts
// ============================================================================

void test_v4_raii_allocation_balance_and_sse_abi() {
    using namespace telos;

    TempDirGuard tmp("telos_v4_raii_balance");

    TelosModule mod;
    mod.ir_version = 4;
    mod.module_name = "v4_raii_sse_reg";

    const TelosType box_i32 = TelosType::make_box(TelosType{TypeKind::I32});
    const TelosType res_box_i32 = TelosType::make_result(box_i32, TelosType{TypeKind::I32});
    const TelosType buf_i32 = TelosType::make_buf(TelosType{TypeKind::I32});
    const TelosType buf_box_i32 = TelosType::make_buf(box_i32);
    const TelosType pair_ty = TelosType::make_struct("PairBox");

    mod.structs.push_back(StructDecl{
        "PairBox",
        {{"a", box_i32}, {"b", box_i32}},
    });
    mod.structs.push_back(StructDecl{
        "Vec3f",
        {{"x", TelosType{TypeKind::F32}},
         {"y", TelosType{TypeKind::F32}},
         {"z", TelosType{TypeKind::F32}}},
    });
    mod.structs.push_back(StructDecl{
        "FloatDouble",
        {{"a", TelosType{TypeKind::F32}}, {"b", TelosType{TypeKind::F64}}},
    });
    mod.structs.push_back(StructDecl{
        "Vec2d",
        {{"x", TelosType{TypeKind::F64}}, {"y", TelosType{TypeKind::F64}}},
    });

    // Helper: id_buf(b: buf<i32>) -> buf<i32>
    {
        FuncDecl fn;
        fn.id = "fn:id_buf";
        fn.name = "id_buf";
        fn.export_c = false;
        fn.params = {ParamDecl{"b", buf_i32}};
        fn.ret_type = buf_i32;
        fn.body.push_back(Stmt::Return{Expr::make_var("b")});
        mod.functions.push_back(std::move(fn));
    }
    // Helper: id_buf_box(b: buf<box<i32>>) -> buf<box<i32>>
    {
        FuncDecl fn;
        fn.id = "fn:id_buf_box";
        fn.name = "id_buf_box";
        fn.export_c = false;
        fn.params = {ParamDecl{"b", buf_box_i32}};
        fn.ret_type = buf_box_i32;
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_buf_len(Expr::make_var("result")),
            Expr::make_buf_len(Expr::make_var("b"))));
        fn.body.push_back(Stmt::Return{Expr::make_var("b")});
        mod.functions.push_back(std::move(fn));
    }
    // Helper: id_pair(p: PairBox) -> PairBox
    {
        FuncDecl fn;
        fn.id = "fn:id_pair";
        fn.name = "id_pair";
        fn.export_c = false;
        fn.params = {ParamDecl{"p", pair_ty}};
        fn.ret_type = pair_ty;
        fn.body.push_back(Stmt::Return{Expr::make_var("p")});
        mod.functions.push_back(std::move(fn));
    }
    // Helper: consume_res_box(r: result<box<i32>, i32>) -> i32
    {
        FuncDecl fn;
        fn.id = "fn:consume_res_box";
        fn.name = "consume_res_box";
        fn.export_c = false;
        fn.params = {ParamDecl{"r", res_box_i32}};
        fn.ret_type = TelosType{TypeKind::I32};
        std::vector<MatchArm> arms;
        arms.push_back(MatchArm{
            "Ok", std::string("b"), {Stmt::Return{Expr::make_deref(Expr::make_var("b"))}}});
        arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_var("e")}}});
        fn.body.push_back(Stmt::make_match(Expr::make_var("r"), std::move(arms)));
        mod.functions.push_back(std::move(fn));
    }
    // Helper: make_buf_len_nonzero() -> bool (allocates a box rvalue inside short-circuit RHS)
    {
        FuncDecl fn;
        fn.id = "fn:alloc_and_check_len";
        fn.name = "alloc_and_check_len";
        fn.export_c = false;
        fn.effects = EffectBits::Alloc;
        fn.ret_type = TelosType{TypeKind::Bool};
        std::vector<MatchArm> arms;
        arms.push_back(MatchArm{
            "Ok",
            std::string("b"),
            {Stmt::Return{Expr::make_binary(
                BinaryOp::Gt,
                Expr::make_buf_len(Expr::make_call("fn:id_buf", {Expr::make_var("b")})),
                Expr::make_i64(0))}},
        });
        arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_bool(false)}}});
        fn.body.push_back(Stmt::make_match(
            Expr::make_buf_alloc(TelosType{TypeKind::I32}, Expr::make_i64(3)), std::move(arms)));
        mod.functions.push_back(std::move(fn));
    }

    // 1. raii_buf_of_boxes() -> i32
    // Allocates buf<box<i32>>(3), fills with box(10), box(20), overwrites slot 1 with box(200)
    // (dropping box(20)!), fills slot 2 with box(30), reads *slice_index(b, 0..2) (borrowed!),
    // drops all 3 element boxes + buf on exit -> returns 240.
    {
        FuncDecl fn;
        fn.id = "fn:raii_buf_of_boxes";
        fn.name = "raii_buf_of_boxes";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.ret_type = TelosType{TypeKind::I32};

        auto wrap_box = [&](std::string bname, int32_t v, std::vector<Stmt> inner) -> Stmt {
            std::vector<MatchArm> arms;
            arms.push_back(MatchArm{"Ok", std::move(bname), std::move(inner)});
            arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i32(-1)}}});
            return Stmt::make_match(
                Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(v)), std::move(arms));
        };

        std::vector<Stmt> core;
        core.push_back(Stmt::make_slice_set("b", Expr::make_i64(0), Expr::make_var("b0")));
        core.push_back(Stmt::make_slice_set("b", Expr::make_i64(1), Expr::make_var("b1_old")));
        core.push_back(Stmt::make_slice_set("b", Expr::make_i64(1), Expr::make_var("b1_new")));
        core.push_back(Stmt::make_slice_set("b", Expr::make_i64(2), Expr::make_var("b2")));
        core.push_back(Stmt::Let{
            "sum",
            TelosType{TypeKind::I32},
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_deref(Expr::make_slice_index(Expr::make_var("b"), Expr::make_i64(0))),
                    Expr::make_deref(Expr::make_slice_index(Expr::make_var("b"), Expr::make_i64(1)))),
                Expr::make_deref(Expr::make_slice_index(Expr::make_var("b"), Expr::make_i64(2)))),
        });
        core.push_back(Stmt::Return{Expr::make_var("sum")});

        Stmt s3 = wrap_box("b2", 30, std::move(core));
        Stmt s2 = wrap_box("b1_new", 200, {std::move(s3)});
        Stmt s1 = wrap_box("b1_old", 20, {std::move(s2)});
        Stmt s0 = wrap_box("b0", 10, {std::move(s1)});

        std::vector<MatchArm> buf_arms;
        buf_arms.push_back(MatchArm{"Ok", std::string("b"), {std::move(s0)}});
        buf_arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i32(-2)}}});
        fn.body.push_back(Stmt::make_match(
            Expr::make_buf_alloc(box_i32, Expr::make_i64(3)), std::move(buf_arms)));
        mod.functions.push_back(std::move(fn));
    }

    // 2. raii_pair_partial_move() -> i32
    // Moves `p.a` out of `PairBox { a: box(11), b: box(22) }` -> drops `p.b` immediately!
    {
        FuncDecl fn;
        fn.id = "fn:raii_pair_partial_move";
        fn.name = "raii_pair_partial_move";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.ret_type = TelosType{TypeKind::I32};

        std::vector<Stmt> body_inner;
        body_inner.push_back(Stmt::Let{
            "p", pair_ty,
            Expr::make_struct_init("PairBox", {Expr::make_var("ba"), Expr::make_var("bb")})});
        body_inner.push_back(Stmt::Let{
            "moved_a", box_i32, Expr::make_field_get(Expr::make_var("p"), "a")});
        body_inner.push_back(Stmt::Return{Expr::make_deref(Expr::make_var("moved_a"))});

        std::vector<MatchArm> arms_b;
        arms_b.push_back(MatchArm{"Ok", std::string("bb"), std::move(body_inner)});
        arms_b.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i32(-1)}}});

        std::vector<MatchArm> arms_a;
        arms_a.push_back(MatchArm{
            "Ok",
            std::string("ba"),
            {Stmt::make_match(
                Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(22)),
                std::move(arms_b))},
        });
        arms_a.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i32(-1)}}});

        fn.body.push_back(Stmt::make_match(
            Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(11)), std::move(arms_a)));
        mod.functions.push_back(std::move(fn));
    }

    // 3. raii_nested_box_deref_move() -> i32
    // Allocates `box<box<i32>>`, moves inner `box<i32>` via `*outer` (frees outer shell!), returns 77.
    {
        FuncDecl fn;
        fn.id = "fn:raii_nested_box_deref_move";
        fn.name = "raii_nested_box_deref_move";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.ret_type = TelosType{TypeKind::I32};

        std::vector<MatchArm> outer_arms;
        outer_arms.push_back(MatchArm{
            "Ok",
            std::string("outer"),
            {
                Stmt::Let{"inner", box_i32, Expr::make_deref(Expr::make_var("outer"))},
                Stmt::Return{Expr::make_deref(Expr::make_var("inner"))},
            },
        });
        outer_arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i32(-1)}}});

        std::vector<MatchArm> inner_arms;
        inner_arms.push_back(MatchArm{
            "Ok",
            std::string("b0"),
            {Stmt::make_match(
                Expr::make_box_new(box_i32, Expr::make_var("b0")), std::move(outer_arms))},
        });
        inner_arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i32(-1)}}});

        fn.body.push_back(Stmt::make_match(
            Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(77)), std::move(inner_arms)));
        mod.functions.push_back(std::move(fn));
    }

    // 4. raii_box_pair_partial_move() -> i32
    // Allocates `box<PairBox>`, moves `bp.a` out (drops `bp.b` AND frees `bp` heap shell!), returns 33.
    {
        FuncDecl fn;
        fn.id = "fn:raii_box_pair_partial_move";
        fn.name = "raii_box_pair_partial_move";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.ret_type = TelosType{TypeKind::I32};

        std::vector<MatchArm> bp_arms;
        bp_arms.push_back(MatchArm{
            "Ok",
            std::string("bp"),
            {
                Stmt::Let{"a", box_i32, Expr::make_field_get(Expr::make_var("bp"), "a")},
                Stmt::Return{Expr::make_deref(Expr::make_var("a"))},
            },
        });
        bp_arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i32(-1)}}});

        std::vector<MatchArm> b_arms;
        b_arms.push_back(MatchArm{
            "Ok",
            std::string("bb"),
            {Stmt::make_match(
                Expr::make_box_new(
                    pair_ty,
                    Expr::make_struct_init("PairBox", {Expr::make_var("ba"), Expr::make_var("bb")})),
                std::move(bp_arms))},
        });
        b_arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i32(-1)}}});

        std::vector<MatchArm> a_arms;
        a_arms.push_back(MatchArm{
            "Ok",
            std::string("ba"),
            {Stmt::make_match(
                Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(44)),
                std::move(b_arms))},
        });
        a_arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i32(-1)}}});

        fn.body.push_back(Stmt::make_match(
            Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(33)), std::move(a_arms)));
        mod.functions.push_back(std::move(fn));
    }

    // 5. raii_rvalue_temps(run_rhs: bool) -> i32
    // Tests:
    //  - ExprStmt { box_new<i32>(99) }
    //  - buf_len(id_buf(b)) (rvalue Buf dropped at stmt end)
    //  - *slice_index(id_buf_box(bb), 0) (rvalue Buf<Box<i32>> kept alive across borrow, dropped at stmt end!)
    //  - id_pair(p).a (partial move out of rvalue PairBox!)
    //  - short-circuit `run_rhs && alloc_and_check_len()`
    {
        FuncDecl fn;
        fn.id = "fn:raii_rvalue_temps";
        fn.name = "raii_rvalue_temps";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.params = {ParamDecl{"run_rhs", TelosType{TypeKind::Bool}}};
        fn.ret_type = TelosType{TypeKind::I32};

        // 5a. Discarded ExprStmt box_new
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(99))});

        // 5b. Short-circuit And with droppable temp on RHS
        fn.body.push_back(Stmt::Let{"sc", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        {
            Stmt::If if_sc;
            if_sc.cond = Expr::make_binary(
                BinaryOp::And,
                Expr::make_var("run_rhs"),
                Expr::make_call("fn:alloc_and_check_len", {}));
            if_sc.then_body.push_back(Stmt::Assign{"sc", Expr::make_i32(1)});
            fn.body.push_back(std::move(if_sc));
        }

        // 5c. buf_len(id_buf(b)) + *slice_index(id_buf_box(bb), 0) + id_pair(p).a
        std::vector<Stmt> inner_steps;
        inner_steps.push_back(Stmt::make_slice_set("bb", Expr::make_i64(0), Expr::make_var("e0")));
        inner_steps.push_back(Stmt::Let{
            "v_elem",
            TelosType{TypeKind::I32},
            Expr::make_deref(Expr::make_slice_index(
                Expr::make_call("fn:id_buf_box", {Expr::make_var("bb")}), Expr::make_i64(0))),
        });
        inner_steps.push_back(Stmt::Let{
            "blen",
            TelosType{TypeKind::I64},
            Expr::make_buf_len(Expr::make_call("fn:id_buf", {Expr::make_var("b")})),
        });
        inner_steps.push_back(Stmt::Let{
            "pa",
            box_i32,
            Expr::make_field_get(
                Expr::make_call(
                    "fn:id_pair",
                    {Expr::make_struct_init("PairBox", {Expr::make_var("p0"), Expr::make_var("p1")})}),
                "a"),
        });
        inner_steps.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add,
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_var("v_elem"),
                Expr::make_cast(TelosType{TypeKind::I32}, Expr::make_var("blen"))),
            Expr::make_binary(
                BinaryOp::Add, Expr::make_deref(Expr::make_var("pa")), Expr::make_var("sc")))});

        auto wrap_box = [&](std::string bname, int32_t v, std::vector<Stmt> body) -> Stmt {
            std::vector<MatchArm> arms;
            arms.push_back(MatchArm{"Ok", std::move(bname), std::move(body)});
            arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i32(-1)}}});
            return Stmt::make_match(
                Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(v)), std::move(arms));
        };

        Stmt sp1 = wrap_box("p1", 6, std::move(inner_steps));
        Stmt sp0 = wrap_box("p0", 5, {std::move(sp1)});
        Stmt se0 = wrap_box("e0", 80, {std::move(sp0)});

        std::vector<MatchArm> bb_arms;
        bb_arms.push_back(MatchArm{"Ok", std::string("bb"), {std::move(se0)}});
        bb_arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i32(-1)}}});

        std::vector<MatchArm> b_arms;
        b_arms.push_back(MatchArm{
            "Ok",
            std::string("b"),
            {Stmt::make_match(
                Expr::make_buf_alloc(box_i32, Expr::make_i64(1)), std::move(bb_arms))},
        });
        b_arms.push_back(MatchArm{"Err", std::string("e"), {Stmt::Return{Expr::make_i32(-1)}}});

        fn.body.push_back(Stmt::make_match(
            Expr::make_buf_alloc(TelosType{TypeKind::I32}, Expr::make_i64(4)), std::move(b_arms)));
        mod.functions.push_back(std::move(fn));
    }

    // 6. raii_while_early_return(stop_at: i32) -> i32
    // Allocates box<i32> inside While body each iteration; returns early when i == stop_at.
    {
        FuncDecl fn;
        fn.id = "fn:raii_while_early_return";
        fn.name = "raii_while_early_return";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.params = {ParamDecl{"stop_at", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};

        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});

        std::vector<Stmt> lbody;
        lbody.push_back(Stmt::Let{
            "bx", res_box_i32,
            Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_var("i"))});
        {
            Stmt::If if_stop;
            if_stop.cond = Expr::make_binary(BinaryOp::Eq, Expr::make_var("i"), Expr::make_var("stop_at"));
            if_stop.then_body.push_back(Stmt::Return{Expr::make_var("acc")});
            lbody.push_back(std::move(if_stop));
        }
        lbody.push_back(Stmt::Assign{
            "acc",
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_var("acc"),
                Expr::make_call("fn:consume_res_box", {Expr::make_var("bx")}))});
        lbody.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1))});

        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_i32(5)),
            {Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i32(0), Expr::make_var("i")),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_i32(5)))},
            Expr::make_binary(BinaryOp::Sub, Expr::make_i32(5), Expr::make_var("i")),
            std::move(lbody)));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));
    }

    // 7. raii_cond_move_uninit_and_unbound_match(do_move: bool) -> i32
    {
        FuncDecl fn;
        fn.id = "fn:raii_cond_move_uninit_and_unbound_match";
        fn.name = "raii_cond_move_uninit_and_unbound_match";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc;
        fn.params = {ParamDecl{"do_move", TelosType{TypeKind::Bool}}};
        fn.ret_type = TelosType{TypeKind::I32};

        // 7a. Uninitialized droppable Let (zero-initialized, live_flag = 0)
        fn.body.push_back(Stmt::Let{"uninit_r", res_box_i32, std::nullopt});
        // 7b. Live droppable Let conditionally moved inside If
        fn.body.push_back(Stmt::Let{
            "r", res_box_i32, Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(17))});
        fn.body.push_back(Stmt::Let{"out", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        {
            Stmt::If if_m;
            if_m.cond = Expr::make_var("do_move");
            if_m.then_body.push_back(Stmt::Assign{
                "out", Expr::make_call("fn:consume_res_box", {Expr::make_var("r")})});
            if_m.then_body.push_back(Stmt::Assign{
                "uninit_r", Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(3))});
            fn.body.push_back(std::move(if_m));
        }
        // 7c. Unbound droppable Match arm payload (Ok arm has NO bind_name -> still freed!)
        {
            std::vector<MatchArm> uarms;
            uarms.push_back(MatchArm{
                "Ok",
                std::nullopt,
                {Stmt::Assign{
                    "out", Expr::make_binary(BinaryOp::Add, Expr::make_var("out"), Expr::make_i32(100))}},
            });
            uarms.push_back(MatchArm{"Err", std::string("e"), {}});
            fn.body.push_back(Stmt::make_match(
                Expr::make_box_new(TelosType{TypeKind::I32}, Expr::make_i32(55)),
                std::move(uarms)));
        }
        fn.body.push_back(Stmt::Return{Expr::make_var("out")});
        mod.functions.push_back(std::move(fn));
    }

    // 8. SSE ABI: Vec3f (12B -> { <2 x float>, float })
    {
        FuncDecl fn;
        fn.id = "fn:add_vec3f";
        fn.name = "add_vec3f";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a", TelosType::make_struct("Vec3f")},
            ParamDecl{"b", TelosType::make_struct("Vec3f")},
        };
        fn.ret_type = TelosType::make_struct("Vec3f");
        fn.body.push_back(Stmt::Return{Expr::make_struct_init(
            "Vec3f",
            {
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("a"), "x"),
                    Expr::make_field_get(Expr::make_var("b"), "x")),
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("a"), "y"),
                    Expr::make_field_get(Expr::make_var("b"), "y")),
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("a"), "z"),
                    Expr::make_field_get(Expr::make_var("b"), "z")),
            })});
        mod.functions.push_back(std::move(fn));
    }

    // 9. SSE ABI: FloatDouble { float a; double b; } (16B -> { float, double })
    {
        FuncDecl fn;
        fn.id = "fn:scale_float_double";
        fn.name = "scale_float_double";
        fn.export_c = true;
        fn.params = {ParamDecl{"fd", TelosType::make_struct("FloatDouble")}};
        fn.ret_type = TelosType::make_struct("FloatDouble");
        fn.body.push_back(Stmt::Return{Expr::make_struct_init(
            "FloatDouble",
            {
                Expr::make_binary(
                    BinaryOp::Mul,
                    Expr::make_field_get(Expr::make_var("fd"), "a"),
                    Expr::make_f32(2.0f)),
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_field_get(Expr::make_var("fd"), "b"),
                    Expr::make_f64(3.5)),
            })});
        mod.functions.push_back(std::move(fn));
    }

    // 10. SSE ABI: Result<f64, f32> ({ i64, double })
    {
        FuncDecl fn;
        fn.id = "fn:make_res_df";
        fn.name = "make_res_df";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"ok", TelosType{TypeKind::Bool}},
            ParamDecl{"d", TelosType{TypeKind::F64}},
            ParamDecl{"f", TelosType{TypeKind::F32}},
        };
        fn.ret_type = TelosType::make_result(TelosType{TypeKind::F64}, TelosType{TypeKind::F32});
        Stmt::If if_ok;
        if_ok.cond = Expr::make_var("ok");
        if_ok.then_body.push_back(Stmt::Return{
            Expr::make_ok(TelosType{TypeKind::F64}, TelosType{TypeKind::F32}, Expr::make_var("d"))});
        if_ok.else_body.push_back(Stmt::Return{
            Expr::make_err(TelosType{TypeKind::F64}, TelosType{TypeKind::F32}, Expr::make_var("f"))});
        fn.body.push_back(std::move(if_ok));
        mod.functions.push_back(std::move(fn));
    }

    // 11. SSE ABI register exhaustion: 7 f64s (%xmm0..%xmm6) + Vec2d (spills byval!) + f64 tail (%xmm7)
    {
        FuncDecl fn;
        fn.id = "fn:sse_spill_vec2d";
        fn.name = "sse_spill_vec2d";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"a0", TelosType{TypeKind::F64}},
            ParamDecl{"a1", TelosType{TypeKind::F64}},
            ParamDecl{"a2", TelosType{TypeKind::F64}},
            ParamDecl{"a3", TelosType{TypeKind::F64}},
            ParamDecl{"a4", TelosType{TypeKind::F64}},
            ParamDecl{"a5", TelosType{TypeKind::F64}},
            ParamDecl{"a6", TelosType{TypeKind::F64}},
            ParamDecl{"v", TelosType::make_struct("Vec2d")},
            ParamDecl{"tail", TelosType{TypeKind::F64}},
        };
        fn.ret_type = TelosType{TypeKind::F64};
        Expr sum = Expr::make_binary(BinaryOp::Add, Expr::make_var("a0"), Expr::make_var("a1"));
        for (const char* nm : {"a2", "a3", "a4", "a5", "a6"}) {
            sum = Expr::make_binary(BinaryOp::Add, std::move(sum), Expr::make_var(nm));
        }
        sum = Expr::make_binary(
            BinaryOp::Add, std::move(sum), Expr::make_field_get(Expr::make_var("v"), "x"));
        sum = Expr::make_binary(
            BinaryOp::Add, std::move(sum), Expr::make_field_get(Expr::make_var("v"), "y"));
        sum = Expr::make_binary(BinaryOp::Add, std::move(sum), Expr::make_var("tail"));
        fn.body.push_back(Stmt::Return{std::move(sum)});
        mod.functions.push_back(std::move(fn));
    }

    // 12. Numeric edge casts: -0.0 negation & bool cast, u64(MSB)->f64, f64->u64, f64->f32
    {
        FuncDecl fn;
        fn.id = "fn:fp_bool_cast";
        fn.name = "fp_bool_cast";
        fn.export_c = true;
        fn.params = {ParamDecl{"d", TelosType{TypeKind::F64}}};
        fn.ret_type = TelosType{TypeKind::Bool};
        fn.body.push_back(Stmt::Return{
            Expr::make_cast(TelosType{TypeKind::Bool}, Expr::make_unary(UnaryOp::Neg, Expr::make_var("d")))});
        mod.functions.push_back(std::move(fn));
    }
    {
        FuncDecl fn;
        fn.id = "fn:u64_to_f64";
        fn.name = "u64_to_f64";
        fn.export_c = true;
        fn.params = {ParamDecl{"u", TelosType{TypeKind::U64}}};
        fn.ret_type = TelosType{TypeKind::F64};
        fn.body.push_back(Stmt::Return{Expr::make_cast(TelosType{TypeKind::F64}, Expr::make_var("u"))});
        mod.functions.push_back(std::move(fn));
    }
    {
        FuncDecl fn;
        fn.id = "fn:f64_to_u64";
        fn.name = "f64_to_u64";
        fn.export_c = true;
        fn.params = {ParamDecl{"d", TelosType{TypeKind::F64}}};
        fn.ret_type = TelosType{TypeKind::U64};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("d"), Expr::make_f64(0.0)));
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("d"), Expr::make_f64(1000000.0)));
        fn.body.push_back(Stmt::Return{Expr::make_cast(TelosType{TypeKind::U64}, Expr::make_var("d"))});
        mod.functions.push_back(std::move(fn));
    }
    {
        FuncDecl fn;
        fn.id = "fn:f64_to_f32";
        fn.name = "f64_to_f32";
        fn.export_c = true;
        fn.params = {ParamDecl{"d", TelosType{TypeKind::F64}}};
        fn.ret_type = TelosType{TypeKind::F32};
        fn.body.push_back(Stmt::Return{Expr::make_cast(TelosType{TypeKind::F32}, Expr::make_var("d"))});
        mod.functions.push_back(std::move(fn));
    }

    TelosVerifyOptions vopts;
    vopts.strict_overflow_checks = false;
    const auto ver = TelosVerifier::verify(mod, vopts);
    if (!ver.ok) {
        for (const auto& d : ver.diagnostics) {
            std::cerr << "raii_balance verify diag: " << d.code << " @ " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(ver.ok && ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const auto hdr_path = tmp.dir / "raii_sse.h";
    const auto obj_o2_path = tmp.dir / "raii_sse_o2.o";
    const auto obj_o0_path = tmp.dir / "raii_sse_o0.o";
    const auto harness_c = tmp.dir / "raii_harness.c";
    const auto ref_c = tmp.dir / "raii_ref.c";
    const auto exe_o2 = tmp.dir / "raii_telos_o2";
    const auto exe_o0 = tmp.dir / "raii_telos_o0";
    const auto exe_clang = tmp.dir / "raii_clang_o2";

    const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
    CHECK(write_text_file(hdr_path, hdr));
    CHECK(TelosLlvmBackend::emit_object(
              *ver.verified, obj_o2_path.string(), CodegenOptions{.opt_level = OptLevel::O2})
              .ok);
    CHECK(TelosLlvmBackend::emit_object(
              *ver.verified, obj_o0_path.string(), CodegenOptions{.opt_level = OptLevel::O0})
              .ok);

    // Real --wrap=malloc / --wrap=free allocation-balance & double-free detector in C11!
    const char* harness_src =
        "#include \"raii_sse.h\"\n"
        "#include <inttypes.h>\n"
        "#include <math.h>\n"
        "#include <stdio.h>\n"
        "#include <stdlib.h>\n"
        "#include <string.h>\n"
        "\n"
        "#ifdef TRACK_ALLOCS\n"
        "extern void* __real_malloc(size_t n);\n"
        "extern void __real_free(void* p);\n"
        "static void* g_live[4096];\n"
        "static size_t g_live_n = 0;\n"
        "static int g_allocs = 0;\n"
        "static int g_frees = 0;\n"
        "static int g_double_frees = 0;\n"
        "static int g_tracking = 0;\n"
        "void* __wrap_malloc(size_t n) {\n"
        "    void* p = __real_malloc(n);\n"
        "    if (g_tracking && p != NULL) {\n"
        "        ++g_allocs;\n"
        "        if (g_live_n < 4096) g_live[g_live_n++] = p;\n"
        "    }\n"
        "    return p;\n"
        "}\n"
        "void __wrap_free(void* p) {\n"
        "    if (g_tracking && p != NULL) {\n"
        "        int found = 0;\n"
        "        for (size_t i = 0; i < g_live_n; ++i) {\n"
        "            if (g_live[i] == p) {\n"
        "                g_live[i] = g_live[--g_live_n];\n"
        "                found = 1;\n"
        "                break;\n"
        "            }\n"
        "        }\n"
        "        if (!found) { ++g_double_frees; return; }\n"
        "        ++g_frees;\n"
        "    }\n"
        "    __real_free(p);\n"
        "}\n"
        "static void reset_tracker(void) { g_live_n = 0; g_allocs = 0; g_frees = 0; g_double_frees = 0; g_tracking = 1; }\n"
        "static int check_balanced(const char* name, int expect_min_allocs) {\n"
        "    g_tracking = 0;\n"
        "#ifndef REQUIRE_MIN_ALLOCS\n"
        "    (void)expect_min_allocs;\n"
        "#endif\n"
        "    if (g_double_frees != 0 || g_allocs != g_frees || g_live_n != 0\n"
        "#ifdef REQUIRE_MIN_ALLOCS\n"
        "        || g_allocs < expect_min_allocs\n"
        "#endif\n"
        "    ) {\n"
        "        fprintf(stderr, \"ALLOC IMBALANCE in %s: allocs=%d frees=%d live=%zu double_frees=%d\\n\",\n"
        "                name, g_allocs, g_frees, g_live_n, g_double_frees);\n"
        "        return 1;\n"
        "    }\n"
        "    return 0;\n"
        "}\n"
        "#else\n"
        "static void reset_tracker(void) {}\n"
        "static int check_balanced(const char* name, int expect_min_allocs) { (void)name; (void)expect_min_allocs; return 0; }\n"
        "#endif\n"
        "\n"
        "int main(void) {\n"
        "    reset_tracker();\n"
        "    int32_t r1 = raii_buf_of_boxes();\n"
        "    if (check_balanced(\"buf_of_boxes\", 5)) return 1;\n"
        "    reset_tracker();\n"
        "    int32_t r2 = raii_pair_partial_move();\n"
        "    if (check_balanced(\"pair_partial_move\", 2)) return 2;\n"
        "    reset_tracker();\n"
        "    int32_t r3 = raii_nested_box_deref_move();\n"
        "    if (check_balanced(\"nested_box_deref_move\", 2)) return 3;\n"
        "    reset_tracker();\n"
        "    int32_t r4 = raii_box_pair_partial_move();\n"
        "    if (check_balanced(\"box_pair_partial_move\", 3)) return 4;\n"
        "    reset_tracker();\n"
        "    int32_t r5f = raii_rvalue_temps(false);\n"
        "    if (check_balanced(\"rvalue_temps_false\", 6)) return 5;\n"
        "    reset_tracker();\n"
        "    int32_t r5t = raii_rvalue_temps(true);\n"
        "    if (check_balanced(\"rvalue_temps_true\", 7)) return 6;\n"
        "    reset_tracker();\n"
        "    int32_t r6e = raii_while_early_return(3);\n"
        "    if (check_balanced(\"while_early_return\", 4)) return 7;\n"
        "    reset_tracker();\n"
        "    int32_t r6f = raii_while_early_return(99);\n"
        "    if (check_balanced(\"while_full\", 5)) return 8;\n"
        "    reset_tracker();\n"
        "    int32_t r7t = raii_cond_move_uninit_and_unbound_match(true);\n"
        "    if (check_balanced(\"cond_move_true\", 3)) return 9;\n"
        "    reset_tracker();\n"
        "    int32_t r7f = raii_cond_move_uninit_and_unbound_match(false);\n"
        "    if (check_balanced(\"cond_move_false\", 2)) return 10;\n"
        "    printf(\"raii=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\\n\", r1, r2, r3, r4, r5f, r5t, r6e, r6f, r7t, r7f);\n"
        "\n"
        "    Vec3f v3 = add_vec3f((Vec3f){1.25f, 2.5f, -3.75f}, (Vec3f){0.75f, -0.5f, 7.75f});\n"
        "    printf(\"v3f=%.3f,%.3f,%.3f\\n\", (double)v3.x, (double)v3.y, (double)v3.z);\n"
        "    FloatDouble fd = scale_float_double((FloatDouble){3.25f, 10.5});\n"
        "    printf(\"fd=%.3f,%.3f\\n\", (double)fd.a, fd.b);\n"
        "    telos_result_f64_f32 rdf1 = make_res_df(true, 9.25, 1.5f);\n"
        "    telos_result_f64_f32 rdf2 = make_res_df(false, 9.25, -2.5f);\n"
        "    printf(\"rdf=%d:%.3f %d:%.3f\\n\", rdf1.tag, rdf1.payload.ok, rdf2.tag, (double)rdf2.payload.err);\n"
        "    double sp = sse_spill_vec2d(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, (Vec2d){100.5, 200.25}, 0.25);\n"
        "    printf(\"spill=%.3f\\n\", sp);\n"
        "    printf(\"edge=%d,%d,%d,%.1f,%\" PRIu64 \",%.4f\\n\",\n"
        "           (int)fp_bool_cast(0.0), (int)fp_bool_cast(-0.0), (int)fp_bool_cast((double)NAN),\n"
        "           u64_to_f64(0x8000000000000000ULL), f64_to_u64(424242.9), (double)f64_to_f32(1.5));\n"
        "    return 0;\n"
        "}\n";
    CHECK(write_text_file(harness_c, harness_src));

    const char* ref_src =
        "#include \"raii_sse.h\"\n"
        "int32_t raii_buf_of_boxes(void) { return 240; }\n"
        "int32_t raii_pair_partial_move(void) { return 11; }\n"
        "int32_t raii_nested_box_deref_move(void) { return 77; }\n"
        "int32_t raii_box_pair_partial_move(void) { return 33; }\n"
        "int32_t raii_rvalue_temps(bool run_rhs) { return 80 + 4 + 5 + (run_rhs ? 1 : 0); }\n"
        "int32_t raii_while_early_return(int32_t stop_at) {\n"
        "    int32_t acc = 0;\n"
        "    for (int32_t i = 0; i < 5; ++i) { if (i == stop_at) return acc; acc += i; }\n"
        "    return acc;\n"
        "}\n"
        "int32_t raii_cond_move_uninit_and_unbound_match(bool do_move) { return (do_move ? 17 : 0) + 100; }\n"
        "Vec3f add_vec3f(Vec3f a, Vec3f b) { Vec3f r = {a.x + b.x, a.y + b.y, a.z + b.z}; return r; }\n"
        "FloatDouble scale_float_double(FloatDouble fd) { FloatDouble r = {fd.a * 2.0f, fd.b + 3.5}; return r; }\n"
        "telos_result_f64_f32 make_res_df(bool ok, double d, float f) {\n"
        "    telos_result_f64_f32 r;\n"
        "    if (ok) { r.tag = 0; r.payload.ok = d; } else { r.tag = 1; r.payload.err = f; }\n"
        "    return r;\n"
        "}\n"
        "double sse_spill_vec2d(double a0, double a1, double a2, double a3, double a4, double a5, double a6, Vec2d v, double tail) {\n"
        "    return a0 + a1 + a2 + a3 + a4 + a5 + a6 + v.x + v.y + tail;\n"
        "}\n"
        "bool fp_bool_cast(double d) { return (-d) != 0.0; }\n"
        "double u64_to_f64(uint64_t u) { return (double)u; }\n"
        "uint64_t f64_to_u64(double d) { return (uint64_t)d; }\n"
        "float f64_to_f32(double d) { return (float)d; }\n";
    CHECK(write_text_file(ref_c, ref_src));

    // Link BOTH -O2 and -O0 Telos objects with -DTRACK_ALLOCS -Wl,--wrap=malloc -Wl,--wrap=free!
    const ProcResult cc_o2 = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-DTRACK_ALLOCS",
         harness_c.string(), obj_o2_path.string(),
         "-Wl,--wrap=malloc", "-Wl,--wrap=free", "-o", exe_o2.string()},
        true);
    if (cc_o2.exit_code != 0) {
        std::cerr << "raii_balance cc O2 stderr:\n" << cc_o2.stderr_data << "\n";
    }
    CHECK(cc_o2.spawned && cc_o2.exit_code == 0);

    const ProcResult cc_o0 = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-DTRACK_ALLOCS", "-DREQUIRE_MIN_ALLOCS",
         harness_c.string(), obj_o0_path.string(),
         "-Wl,--wrap=malloc", "-Wl,--wrap=free", "-o", exe_o0.string()},
        true);
    if (cc_o0.exit_code != 0) {
        std::cerr << "raii_balance cc O0 stderr:\n" << cc_o0.stderr_data << "\n";
    }
    CHECK(cc_o0.spawned && cc_o0.exit_code == 0);

    const ProcResult clang_ref = spawn_process(
        {"clang-18", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
         harness_c.string(), ref_c.string(), "-o", exe_clang.string()},
        true);
    if (clang_ref.exit_code != 0) {
        std::cerr << "raii_balance clang stderr:\n" << clang_ref.stderr_data << "\n";
    }
    CHECK(clang_ref.spawned && clang_ref.exit_code == 0);

    const ProcResult run_o2 = spawn_process({exe_o2.string()}, false);
    const ProcResult run_o0 = spawn_process({exe_o0.string()}, false);
    const ProcResult run_cl = spawn_process({exe_clang.string()}, false);
    if (run_o2.exit_code != 0) {
        std::cerr << "raii_balance O2 stderr:\n" << run_o2.stderr_data << "\n";
    }
    if (run_o0.exit_code != 0) {
        std::cerr << "raii_balance O0 stderr:\n" << run_o0.stderr_data << "\n";
    }
    CHECK(run_o2.spawned && run_o2.exit_code == 0);
    CHECK(run_o0.spawned && run_o0.exit_code == 0);
    CHECK(run_cl.spawned && run_cl.exit_code == 0);
    if (run_o2.stdout_data != run_cl.stdout_data) {
        std::cerr << "raii_balance O2 stdout mismatch!\nTelos O2:\n" << run_o2.stdout_data
                  << "\nClang O2:\n" << run_cl.stdout_data << "\n";
    }
    CHECK(run_o2.stdout_data == run_cl.stdout_data);
    CHECK(run_o0.stdout_data == run_cl.stdout_data);
}

// ============================================================================
// Test 13: v0.5 3-Module Multi-Threaded Native ELF (-pthread) & Relinking
// ============================================================================

void test_v5_multimodule_pthread_elf_and_relink() {
    using namespace telos;

    TempDirGuard tmp("telos_v5_pthread_elf");

    auto build_shared_state = []() {
        TelosModule m;
        m.ir_version = 5;
        m.module_name = "shared_state";

        GlobalDecl total;
        total.id = "g:total";
        total.name = "total";
        total.type = TelosType::make_mutex(TelosType{TypeKind::I64});
        total.init = Expr::make_i64(0);
        total.visibility = Visibility::Public;
        m.globals.push_back(std::move(total));

        FuncDecl add_locked;
        add_locked.id = "fn:add_locked";
        add_locked.name = "add_locked";
        add_locked.visibility = Visibility::Public;
        add_locked.visibility_explicit = true;
        add_locked.params = {ParamDecl{"delta", TelosType{TypeKind::I64}}};
        add_locked.ret_type = TelosType{TypeKind::Void};
        add_locked.effects = EffectBits::Lock;
        add_locked.requires_exprs = {
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("delta"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("delta"), Expr::make_i64(100)),
        };

        Stmt::WithLock wl;
        wl.mutex_expr = Expr::make_var("total");
        wl.guard_name = "g";
        wl.body.push_back(Stmt::Let{"cur", TelosType{TypeKind::I64},
                                    Expr::make_deref(Expr::make_var("g"))});
        Stmt::If guard_ov;
        guard_ov.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("cur"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("cur"), Expr::make_i64(1000000000)));
        guard_ov.then_body.push_back(Stmt::DerefAssign{
            "g",
            Expr::make_binary(BinaryOp::Add, Expr::make_var("cur"), Expr::make_var("delta")),
        });
        wl.body.push_back(std::move(guard_ov));
        add_locked.body.push_back(std::move(wl));
        m.functions.push_back(std::move(add_locked));
        return m;
    };

    auto build_workers = []() {
        TelosModule m;
        m.ir_version = 5;
        m.module_name = "workers";
        m.imports.push_back(ImportDecl{"shared_state", "", {}});

        FuncDecl worker;
        worker.id = "fn:worker_loop";
        worker.name = "worker_loop";
        worker.visibility = Visibility::Public;
        worker.visibility_explicit = true;
        worker.ret_type = TelosType{TypeKind::I64};
        worker.effects = EffectBits::Lock;
        worker.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});

        Stmt::While loop;
        loop.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_i64(25000));
        loop.invariants = {
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_i64(25000)),
        };
        loop.decreases =
            Expr::make_binary(BinaryOp::Sub, Expr::make_i64(25000), Expr::make_var("i"));
        loop.body.push_back(Stmt::ExprStmt{
            Expr::make_call("shared_state::fn:add_locked", {Expr::make_i64(1)}),
        });
        loop.body.push_back(Stmt::Assign{
            "i",
            Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1)),
        });
        worker.body.push_back(std::move(loop));
        worker.body.push_back(Stmt::Return{Expr::make_var("i")});
        m.functions.push_back(std::move(worker));

        // Also test spawning an imported function that takes ref<mutex<i64>> across threads!
        FuncDecl bump_ref;
        bump_ref.id = "fn:bump_mutex_ref";
        bump_ref.name = "bump_mutex_ref";
        bump_ref.visibility = Visibility::Public;
        bump_ref.visibility_explicit = true;
        bump_ref.params = {
            ParamDecl{"mtx", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))},
        };
        bump_ref.ret_type = TelosType{TypeKind::I64};
        bump_ref.effects = EffectBits::Lock;
        {
            Stmt::WithLock wl;
            wl.mutex_expr = Expr::make_var("mtx");
            wl.guard_name = "g";
            wl.body.push_back(Stmt::Let{"v", TelosType{TypeKind::I64},
                                        Expr::make_deref(Expr::make_var("g"))});
            wl.body.push_back(Stmt::DerefAssign{
                "g", Expr::make_binary(BinaryOp::Add, Expr::make_var("v"), Expr::make_i64(0))});
            bump_ref.body.push_back(std::move(wl));
            bump_ref.body.push_back(Stmt::Return{Expr::make_i64(1)});
        }
        m.functions.push_back(std::move(bump_ref));
        return m;
    };

    auto build_main_app = [](const std::string& ok_msg) {
        TelosModule m;
        m.ir_version = 5;
        m.module_name = "main_app";
        m.imports.push_back(ImportDecl{"shared_state", "", {}});
        m.imports.push_back(ImportDecl{"workers", "", {}});

        ExternFuncDecl ext_puts;
        ext_puts.id = "extern:puts";
        ext_puts.c_name = "puts";
        ext_puts.params = {ParamDecl{"s", TelosType{TypeKind::StrZ}}};
        ext_puts.ret_type = TelosType{TypeKind::I32};
        ext_puts.effects = EffectBits::Io | EffectBits::Ffi;
        m.externs.push_back(std::move(ext_puts));

        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.visibility = Visibility::Public;
        main_fn.visibility_explicit = true;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.effects = EffectBits::Io | EffectBits::Ffi | EffectBits::Thread | EffectBits::Lock;

        for (int k = 1; k <= 4; ++k) {
            main_fn.body.push_back(Stmt::Let{
                "t" + std::to_string(k),
                TelosType::make_thread_handle(TelosType{TypeKind::I64}),
                Expr::make_spawn("workers::fn:worker_loop", {}),
            });
        }
        for (int k = 1; k <= 4; ++k) {
            main_fn.body.push_back(Stmt::Let{
                "r" + std::to_string(k),
                TelosType{TypeKind::I64},
                Expr::make_join("t" + std::to_string(k)),
            });
        }
        // Spawn imported function receiving borrowed imported mutex global across threads
        main_fn.body.push_back(Stmt::Let{
            "t_ref",
            TelosType::make_thread_handle(TelosType{TypeKind::I64}),
            Expr::make_spawn("workers::fn:bump_mutex_ref",
                             {Expr::make_borrow("shared_state::total")}),
        });
        main_fn.body.push_back(Stmt::Let{
            "r_ref",
            TelosType{TypeKind::I64},
            Expr::make_join("t_ref"),
        });
        main_fn.body.push_back(Stmt::Let{"final_val", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        Stmt::WithLock wl;
        wl.mutex_expr = Expr::make_var("shared_state::total");
        wl.guard_name = "g";
        wl.body.push_back(Stmt::Assign{"final_val", Expr::make_deref(Expr::make_var("g"))});
        main_fn.body.push_back(std::move(wl));

        Expr sum12 = Expr::make_binary(BinaryOp::Add, Expr::make_var("r1"), Expr::make_var("r2"));
        Expr sum34 = Expr::make_binary(BinaryOp::Add, Expr::make_var("r3"), Expr::make_var("r4"));
        Expr rsum = Expr::make_binary(
            BinaryOp::Add,
            Expr::make_binary(BinaryOp::Add, std::move(sum12), std::move(sum34)),
            Expr::make_var("r_ref"));

        Stmt::If check_if;
        check_if.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("final_val"), Expr::make_i64(100000)),
            Expr::make_binary(BinaryOp::Eq, std::move(rsum), Expr::make_i64(100001)));
        check_if.then_body.push_back(
            Stmt::ExprStmt{Expr::make_call("extern:puts", {Expr::make_str_z(ok_msg)})});
        check_if.then_body.push_back(Stmt::Return{Expr::make_i32(0)});
        check_if.else_body.push_back(
            Stmt::ExprStmt{Expr::make_call("extern:puts", {Expr::make_str_z("BAD")})});
        check_if.else_body.push_back(Stmt::Return{Expr::make_i32(1)});
        main_fn.body.push_back(std::move(check_if));

        m.functions.push_back(std::move(main_fn));
        return m;
    };

    const TelosModule mod_state = build_shared_state();
    const TelosModule mod_workers = build_workers();
    const TelosModule mod_app = build_main_app("OK 100000");

    TelosVerifyOptions vopts;
    vopts.strict_dead_code = false;
    const auto ws = TelosVerifier::verify_workspace({mod_app, mod_workers, mod_state}, vopts);
    if (!ws.ok) {
        for (const auto& d : ws.diagnostics) {
            std::cerr << "v5 pthread verify diag: " << d.code << " @ " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(ws.ok && ws.verified.has_value());
    if (!ws.verified.has_value()) {
        return;
    }

    const VerifiedTelosModule* vm_state = ws.verified->find_module("shared_state");
    const VerifiedTelosModule* vm_workers = ws.verified->find_module("workers");
    const VerifiedTelosModule* vm_app = ws.verified->find_module("main_app");
    CHECK(vm_state != nullptr && vm_workers != nullptr && vm_app != nullptr);
    if (!vm_state || !vm_workers || !vm_app) {
        return;
    }

    const auto hints = TelosLlvmBackend::build_workspace_proof_hints(*ws.verified);

    const auto lookup_imports = [&](const std::string& mod_name) -> const ImportedSymbolTable* {
        const auto it = ws.verified->import_tables().find(mod_name);
        return (it == ws.verified->import_tables().end()) ? nullptr : &it->second;
    };

    // Inspect emitted LLVM IR for deterministic injective mangling & external decls
    const CodegenResult ir_state = TelosLlvmBackend::emit_module_ir(
        *vm_state, lookup_imports("shared_state"), &hints, CodegenOptions{.opt_level = OptLevel::O0});
    CHECK(ir_state.ok);
    CHECK(ir_state.llvm_ir.find("@__telos_g_12_shared_state_total = global") != std::string::npos);
    CHECK(ir_state.llvm_ir.find("define void @__telos_m_12_shared_state_add_locked") !=
          std::string::npos);

    const CodegenResult ir_workers = TelosLlvmBackend::emit_module_ir(
        *vm_workers, lookup_imports("workers"), &hints, CodegenOptions{.opt_level = OptLevel::O0});
    CHECK(ir_workers.ok);
    CHECK(ir_workers.llvm_ir.find("declare void @__telos_m_12_shared_state_add_locked") !=
          std::string::npos);
    CHECK(ir_workers.llvm_ir.find("define i64 @__telos_m_7_workers_worker_loop") !=
          std::string::npos);

    const CodegenResult ir_app = TelosLlvmBackend::emit_module_ir(
        *vm_app, lookup_imports("main_app"), &hints, CodegenOptions{.opt_level = OptLevel::O0});
    CHECK(ir_app.ok);
    CHECK(ir_app.llvm_ir.find("@__telos_g_12_shared_state_total = external global") !=
          std::string::npos);
    CHECK(ir_app.llvm_ir.find("declare i64 @__telos_m_7_workers_worker_loop") != std::string::npos);
    // ref<mutex<i64>> parameter MUST carry nonnull and MUST NOT carry readonly!
    CHECK(ir_app.llvm_ir.find("declare i64 @__telos_m_7_workers_bump_mutex_ref(ptr nonnull)") !=
          std::string::npos);
    CHECK(ir_app.llvm_ir.find("define i32 @main()") != std::string::npos);

    // Emit 3 separate .o files & link native ELF executable (-pthread)
    const auto o_state = tmp.dir / "shared_state.o";
    const auto o_workers = tmp.dir / "workers.o";
    const auto o_app = tmp.dir / "main_app.o";
    const auto exe1 = tmp.dir / "app_v1";

    CHECK(TelosLlvmBackend::emit_module_object(
              *vm_state, lookup_imports("shared_state"), &hints, o_state.string(),
              CodegenOptions{.opt_level = OptLevel::O2})
              .ok);
    CHECK(TelosLlvmBackend::emit_module_object(
              *vm_workers, lookup_imports("workers"), &hints, o_workers.string(),
              CodegenOptions{.opt_level = OptLevel::O2})
              .ok);
    CHECK(TelosLlvmBackend::emit_module_object(
              *vm_app, lookup_imports("main_app"), &hints, o_app.string(),
              CodegenOptions{.opt_level = OptLevel::O2})
              .ok);

    const LinkResult link1 = TelosLlvmBackend::link_objects_to_executable(
        {o_state.string(), o_workers.string(), o_app.string()}, exe1.string());
    if (!link1.ok) {
        std::cerr << "link_objects_to_executable failed: " << link1.error << "\n";
    }
    CHECK(link1.ok);

    const ProcResult run1 = spawn_process({exe1.string()}, false);
    CHECK(run1.spawned);
    CHECK(run1.exit_code == 0);
    CHECK(run1.stdout_data == "OK 100000\n");

    // Incremental relink: edit ONLY main_app, reuse untouched shared_state.o & workers.o!
    const auto state_bytes_before = read_binary_file(o_state);
    const auto workers_bytes_before = read_binary_file(o_workers);

    const TelosModule mod_app_v2 = build_main_app("OK 100000 RELINKED");
    const auto ws2 = TelosVerifier::verify_workspace({mod_state, mod_workers, mod_app_v2}, vopts);
    CHECK(ws2.ok && ws2.verified.has_value());
    if (ws2.verified.has_value()) {
        const VerifiedTelosModule* vm_app2 = ws2.verified->find_module("main_app");
        CHECK(vm_app2 != nullptr);
        const auto it2 = ws2.verified->import_tables().find("main_app");
        const ImportedSymbolTable* imp2 =
            (it2 == ws2.verified->import_tables().end()) ? nullptr : &it2->second;
        const auto o_app2 = tmp.dir / "main_app_v2.o";
        const auto exe2 = tmp.dir / "app_v2";
        CHECK(TelosLlvmBackend::emit_module_object(
                  *vm_app2, imp2, &hints, o_app2.string(),
                  CodegenOptions{.opt_level = OptLevel::O2})
                  .ok);
        const LinkResult link2 = TelosLlvmBackend::link_objects_to_executable(
            {o_state.string(), o_workers.string(), o_app2.string()}, exe2.string());
        CHECK(link2.ok);
        const ProcResult run2 = spawn_process({exe2.string()}, false);
        CHECK(run2.spawned && run2.exit_code == 0);
        CHECK(run2.stdout_data == "OK 100000 RELINKED\n");
        CHECK(read_binary_file(o_state) == state_bytes_before);
        CHECK(read_binary_file(o_workers) == workers_bytes_before);
    }

    // Fail-closed linker injection & empty-input guards
    CHECK(!TelosLlvmBackend::link_objects_to_executable({}, exe1.string()).ok);
    CHECK(!TelosLlvmBackend::link_objects_to_executable({"--version"}, exe1.string()).ok);
    CHECK(!TelosLlvmBackend::link_objects_to_executable({"@resp"}, exe1.string()).ok);
    CHECK(!TelosLlvmBackend::link_objects_to_static_lib({}, (tmp.dir / "empty.a").string()).ok);
    CHECK(!TelosLlvmBackend::link_objects_to_static_lib({"-bad"}, (tmp.dir / "bad.a").string()).ok);
    CHECK(!TelosLlvmBackend::link_objects_to_static_lib({o_state.string()}, "@resp.a").ok);
}

// ============================================================================
// Test 14: v0.5 Static Library (.a) & Unified C11 + C++20 Header Parity
// ============================================================================

void test_v5_static_lib_and_unified_c11_cpp20_header() {
    using namespace telos;

    TempDirGuard tmp("telos_v5_static_lib");

    TelosModule geometry;
    geometry.ir_version = 5;
    geometry.module_name = "geometry";
    {
        StructDecl vec2;
        vec2.name = "Vec2";
        vec2.visibility = Visibility::Public;
        vec2.fields = {
            FieldDecl{"x", TelosType{TypeKind::I64}},
            FieldDecl{"y", TelosType{TypeKind::I64}},
        };
        geometry.structs.push_back(std::move(vec2));

        // Pure public helper (non-export_c) with contract -> proves willreturn + memory(none)
        FuncDecl dot;
        dot.id = "fn:dot_i64";
        dot.name = "dot_i64";
        dot.visibility = Visibility::Public;
        dot.visibility_explicit = true;
        dot.params = {
            ParamDecl{"a", TelosType::make_struct("Vec2")},
            ParamDecl{"b", TelosType::make_struct("Vec2")},
        };
        dot.ret_type = TelosType{TypeKind::I64};
        dot.effects = EffectBits::Pure;
        dot.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add,
            Expr::make_binary(
                BinaryOp::Mul,
                Expr::make_field_get(Expr::make_var("a"), "x"),
                Expr::make_field_get(Expr::make_var("b"), "x")),
            Expr::make_binary(
                BinaryOp::Mul,
                Expr::make_field_get(Expr::make_var("a"), "y"),
                Expr::make_field_get(Expr::make_var("b"), "y")))});
        geometry.functions.push_back(std::move(dot));

        FuncDecl c_dot;
        c_dot.id = "fn:vec2_dot";
        c_dot.name = "vec2_dot";
        c_dot.export_c = true;
        c_dot.visibility = Visibility::Public;
        c_dot.visibility_explicit = true;
        c_dot.params = {
            ParamDecl{"a", TelosType::make_struct("Vec2")},
            ParamDecl{"b", TelosType::make_struct("Vec2")},
        };
        c_dot.ret_type = TelosType{TypeKind::I64};
        c_dot.effects = EffectBits::Pure;
        c_dot.body.push_back(
            Stmt::Return{Expr::make_call("fn:dot_i64", {Expr::make_var("a"), Expr::make_var("b")})});
        geometry.functions.push_back(std::move(c_dot));
    }

    TelosModule metrics;
    metrics.ir_version = 5;
    metrics.module_name = "metrics";
    metrics.imports.push_back(ImportDecl{"geometry", "g", {}});
    {
        FuncDecl scaled;
        scaled.id = "fn:scaled_dot";
        scaled.name = "scaled_dot";
        scaled.export_c = true;
        scaled.visibility = Visibility::Public;
        scaled.visibility_explicit = true;
        scaled.params = {
            ParamDecl{"a", TelosType::make_struct("g::Vec2")},
            ParamDecl{"b", TelosType::make_struct("g::Vec2")},
            ParamDecl{"scale", TelosType{TypeKind::I64}},
        };
        scaled.ret_type = TelosType{TypeKind::I64};
        scaled.effects = EffectBits::Pure;
        scaled.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Mul,
            Expr::make_call("g::fn:dot_i64", {Expr::make_var("a"), Expr::make_var("b")}),
            Expr::make_var("scale"))});
        metrics.functions.push_back(std::move(scaled));

        FuncDecl first_x;
        first_x.id = "fn:sum_vec2_x";
        first_x.name = "sum_vec2_x";
        first_x.export_c = true;
        first_x.visibility = Visibility::Public;
        first_x.visibility_explicit = true;
        first_x.params = {
            ParamDecl{"items", TelosType::make_slice(TelosType::make_struct("g::Vec2"))},
        };
        first_x.ret_type = TelosType{TypeKind::I64};
        first_x.effects = EffectBits::Pure;
        first_x.requires_exprs = {
            Expr::make_binary(
                BinaryOp::Gte, Expr::make_slice_len(Expr::make_var("items")), Expr::make_i64(0)),
            Expr::make_binary(
                BinaryOp::Lte, Expr::make_slice_len(Expr::make_var("items")), Expr::make_i64(1000)),
        };
        first_x.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        first_x.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        Stmt::While loop;
        loop.cond = Expr::make_binary(
            BinaryOp::Lt, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("items")));
        loop.invariants = {
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i64(0)),
            Expr::make_binary(
                BinaryOp::Lte, Expr::make_var("i"), Expr::make_slice_len(Expr::make_var("items"))),
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("acc"), Expr::make_i64(0)),
            Expr::make_binary(
                BinaryOp::Lte,
                Expr::make_var("acc"),
                Expr::make_binary(BinaryOp::Mul, Expr::make_var("i"), Expr::make_i64(1000000))),
        };
        loop.decreases = Expr::make_binary(
            BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("items")), Expr::make_var("i"));
        loop.body.push_back(Stmt::Let{
            "vx",
            TelosType{TypeKind::I64},
            Expr::make_field_get(
                Expr::make_slice_index(Expr::make_var("items"), Expr::make_var("i")), "x"),
        });
        Stmt::If vx_range;
        vx_range.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("vx"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("vx"), Expr::make_i64(1000000)));
        vx_range.then_body.push_back(Stmt::Assign{
            "acc",
            Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_var("vx")),
        });
        loop.body.push_back(std::move(vx_range));
        loop.body.push_back(Stmt::Assign{
            "i",
            Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1)),
        });
        first_x.body.push_back(std::move(loop));
        first_x.body.push_back(Stmt::Return{Expr::make_var("acc")});
        metrics.functions.push_back(std::move(first_x));
    }

    TelosVerifyOptions vopts;
    vopts.strict_dead_code = false;
    const auto ws = TelosVerifier::verify_workspace({geometry, metrics}, vopts);
    if (!ws.ok) {
        for (const auto& d : ws.diagnostics) {
            std::cerr << "v5 lib verify diag: " << d.code << " @ " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(ws.ok && ws.verified.has_value());
    if (!ws.verified.has_value()) {
        return;
    }

    const auto hints = TelosLlvmBackend::build_workspace_proof_hints(*ws.verified);

    const VerifiedTelosModule* vm_geom = ws.verified->find_module("geometry");
    const VerifiedTelosModule* vm_met = ws.verified->find_module("metrics");
    CHECK(vm_geom != nullptr && vm_met != nullptr);
    if (!vm_geom || !vm_met) {
        return;
    }

    const auto lookup_imports = [&](const std::string& mod_name) -> const ImportedSymbolTable* {
        const auto it = ws.verified->import_tables().find(mod_name);
        return (it == ws.verified->import_tables().end()) ? nullptr : &it->second;
    };

    // Verify cross-module LLVM attribute propagation on imported Pure + loops_proved fn
    const CodegenResult ir_met = TelosLlvmBackend::emit_module_ir(
        *vm_met, lookup_imports("metrics"), &hints, CodegenOptions{.opt_level = OptLevel::O0});
    CHECK(ir_met.ok);
    CHECK(ir_met.llvm_ir.find("declare i64 @__telos_m_8_geometry_dot_i64") != std::string::npos);
    CHECK(ir_met.llvm_ir.find("willreturn") != std::string::npos);
    CHECK(ir_met.llvm_ir.find("memory(none)") != std::string::npos);

    const auto o_geom = tmp.dir / "geometry.o";
    const auto o_met = tmp.dir / "metrics.o";
    const auto lib_a = tmp.dir / "libgeom.a";
    const auto hdr_h = tmp.dir / "geom.h";

    CHECK(TelosLlvmBackend::emit_module_object(
              *vm_geom, lookup_imports("geometry"), &hints, o_geom.string(),
              CodegenOptions{.opt_level = OptLevel::O2})
              .ok);
    CHECK(TelosLlvmBackend::emit_module_object(
              *vm_met, lookup_imports("metrics"), &hints, o_met.string(),
              CodegenOptions{.opt_level = OptLevel::O2})
              .ok);

    const LinkResult ar_res = TelosLlvmBackend::link_objects_to_static_lib(
        {o_geom.string(), o_met.string()}, lib_a.string());
    if (!ar_res.ok) {
        std::cerr << "link_objects_to_static_lib failed: " << ar_res.error << "\n";
    }
    CHECK(ar_res.ok);
    CHECK(std::filesystem::exists(lib_a));

    const std::string hdr = TelosLlvmBackend::emit_workspace_c_header(*ws.verified);
    CHECK(hdr.find("#ifndef TELOS_WS_") != std::string::npos);
    CHECK(hdr.find("extern \"C\"") != std::string::npos);
    CHECK(hdr.find("typedef struct Vec2") != std::string::npos);
    CHECK(hdr.find("vec2_dot(") != std::string::npos);
    CHECK(hdr.find("scaled_dot(") != std::string::npos);
    CHECK(hdr.find("sum_vec2_x(") != std::string::npos);
    CHECK(hdr.find("::") == std::string::npos);
    // Ensure Vec2 is defined exactly once
    const size_t first_vec2 = hdr.find("typedef struct Vec2");
    CHECK(first_vec2 != std::string::npos &&
          hdr.find("typedef struct Vec2", first_vec2 + 1) == std::string::npos);
    CHECK(write_text_file(hdr_h, hdr));

    const char* c11_src =
        "#include \"geom.h\"\n"
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "    Vec2 a = { 3, 4 };\n"
        "    Vec2 b = { 5, 6 };\n"
        "    int64_t d = vec2_dot(a, b);\n"
        "    int64_t s = scaled_dot(a, b, 10);\n"
        "    Vec2 arr[3] = { {10, 1}, {20, 2}, {12, 3} };\n"
        "    telos_slice_S4_Vec2 sl = { arr, 3 };\n"
        "    int64_t sx = sum_vec2_x(sl);\n"
        "    if (d != 39) return 1;\n"
        "    if (s != 390) return 2;\n"
        "    if (sx != 42) return 3;\n"
        "    printf(\"%lld %lld %lld\\n\", (long long)d, (long long)s, (long long)sx);\n"
        "    return 0;\n"
        "}\n";
    const auto c11_path = tmp.dir / "harness_c11.c";
    const auto cpp20_path = tmp.dir / "harness_cpp20.cpp";
    const auto exe_c11 = tmp.dir / "harness_c11";
    const auto exe_cpp20 = tmp.dir / "harness_cpp20";
    CHECK(write_text_file(c11_path, c11_src));
    CHECK(write_text_file(cpp20_path, c11_src));

    const ProcResult cc_c11 = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror", c11_path.string(), lib_a.string(),
         "-pthread", "-o", exe_c11.string()},
        true);
    if (cc_c11.exit_code != 0) {
        std::cerr << "v5 C11 harness stderr:\n" << cc_c11.stderr_data << "\nHeader:\n" << hdr << "\n";
    }
    CHECK(cc_c11.spawned && cc_c11.exit_code == 0);

    const ProcResult cc_cpp20 = spawn_process(
        {"c++", "-std=c++20", "-Wall", "-Wextra", "-Werror", cpp20_path.string(), lib_a.string(),
         "-pthread", "-o", exe_cpp20.string()},
        true);
    if (cc_cpp20.exit_code != 0) {
        std::cerr << "v5 C++20 harness stderr:\n" << cc_cpp20.stderr_data << "\n";
    }
    CHECK(cc_cpp20.spawned && cc_cpp20.exit_code == 0);

    const ProcResult r_c11 = spawn_process({exe_c11.string()}, false);
    const ProcResult r_cpp20 = spawn_process({exe_cpp20.string()}, false);
    CHECK(r_c11.spawned && r_c11.exit_code == 0 && r_c11.stdout_data == "39 390 42\n");
    CHECK(r_cpp20.spawned && r_cpp20.exit_code == 0 && r_cpp20.stdout_data == "39 390 42\n");
}

// ============================================================================
// Test 15: v0.5 Multi-Module ORC LLJIT (run_workspace_tests_jit & run_workspace_jit)
// ============================================================================

void test_v5_workspace_orc_lljit_tests_and_entry() {
    using namespace telos;

    TelosModule math_mod;
    math_mod.ir_version = 5;
    math_mod.module_name = "math_mod";
    {
        FuncDecl inc;
        inc.id = "fn:inc";
        inc.name = "inc";
        inc.visibility = Visibility::Private;
        inc.visibility_explicit = true;
        inc.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        inc.ret_type = TelosType{TypeKind::I32};
        inc.requires_exprs = {
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i32(-1000)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("x"), Expr::make_i32(1000)),
        };
        inc.ensures_exprs = {
            Expr::make_binary(
                BinaryOp::Eq, Expr::make_var("result"),
                Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(1))),
        };
        inc.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(1))});
        math_mod.functions.push_back(std::move(inc));

        FuncDecl triple;
        triple.id = "fn:triple";
        triple.name = "triple";
        triple.visibility = Visibility::Public;
        triple.visibility_explicit = true;
        triple.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        triple.ret_type = TelosType{TypeKind::I32};
        triple.requires_exprs = {
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i32(-1000)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("x"), Expr::make_i32(1000)),
        };
        triple.ensures_exprs = {
            Expr::make_binary(
                BinaryOp::Eq, Expr::make_var("result"),
                Expr::make_binary(BinaryOp::Mul, Expr::make_var("x"), Expr::make_i32(3))),
        };
        triple.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Mul, Expr::make_var("x"), Expr::make_i32(3))});
        math_mod.functions.push_back(std::move(triple));

        math_mod.tests.push_back(TestDecl{
            "test:math_inc", "fn:inc", {Expr::make_i32(41)}, Expr::make_i32(42), false});
        math_mod.tests.push_back(TestDecl{
            "test:math_triple", "fn:triple", {Expr::make_i32(7)}, Expr::make_i32(21), false});
    }

    TelosModule app_mod;
    app_mod.ir_version = 5;
    app_mod.module_name = "app_mod";
    app_mod.imports.push_back(ImportDecl{"math_mod", "m", {}});
    {
        FuncDecl tp1;
        tp1.id = "fn:triple_plus_one";
        tp1.name = "triple_plus_one";
        tp1.visibility = Visibility::Public;
        tp1.visibility_explicit = true;
        tp1.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        tp1.ret_type = TelosType{TypeKind::I32};
        tp1.requires_exprs = {
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i32(-1000)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("x"), Expr::make_i32(1000)),
        };
        tp1.ensures_exprs = {
            Expr::make_binary(
                BinaryOp::Eq, Expr::make_var("result"),
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_binary(BinaryOp::Mul, Expr::make_var("x"), Expr::make_i32(3)),
                    Expr::make_i32(1))),
        };
        tp1.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add,
            Expr::make_call("m::fn:triple", {Expr::make_var("x")}),
            Expr::make_i32(1))});
        app_mod.functions.push_back(std::move(tp1));

        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.visibility = Visibility::Public;
        main_fn.visibility_explicit = true;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.body.push_back(Stmt::Let{
            "v",
            TelosType{TypeKind::I32},
            Expr::make_call("fn:triple_plus_one", {Expr::make_i32(14)}),
        });
        main_fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("v"), Expr::make_i32(43)),
        });
        app_mod.functions.push_back(std::move(main_fn));

        FuncDecl answer_fn;
        answer_fn.id = "fn:compute_answer";
        answer_fn.name = "compute_answer";
        answer_fn.visibility = Visibility::Private;
        answer_fn.visibility_explicit = true;
        answer_fn.ret_type = TelosType{TypeKind::I32};
        answer_fn.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Sub,
            Expr::make_call("fn:triple_plus_one", {Expr::make_i32(14)}),
            Expr::make_i32(1))});
        app_mod.functions.push_back(std::move(answer_fn));

        app_mod.tests.push_back(TestDecl{
            "test:app_tp1", "fn:triple_plus_one", {Expr::make_i32(10)}, Expr::make_i32(31), false});
        app_mod.tests.push_back(TestDecl{
            "test:app_cross_direct", "m::fn:triple", {Expr::make_i32(9)}, Expr::make_i32(27), false});
    }

    TelosVerifyOptions vopts;
    vopts.strict_dead_code = false;
    const auto ws = TelosVerifier::verify_workspace({app_mod, math_mod}, vopts);
    if (!ws.ok) {
        for (const auto& d : ws.diagnostics) {
            std::cerr << "v5 lljit verify diag: " << d.code << " @ " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(ws.ok && ws.verified.has_value());
    if (!ws.verified.has_value()) {
        return;
    }

    const TestSuiteRunResult tres =
        TelosLlvmBackend::run_workspace_tests_jit(*ws.verified, CodegenOptions{.opt_level = OptLevel::O2});
    if (!tres.ok) {
        std::cerr << "run_workspace_tests_jit error: " << tres.error << "\n";
        for (const auto& r : tres.results) {
            if (!r.passed) {
                std::cerr << "  failed test " << r.test_id << ": " << r.error << "\n";
            }
        }
    }
    CHECK(tres.ok);
    CHECK(tres.passed_tests == 4);
    CHECK(tres.failed_tests == 0);
    CHECK(tres.results.size() == 4);

    const JitRunResult jmain =
        TelosLlvmBackend::run_workspace_jit(*ws.verified, "app_mod", "main");
    if (!jmain.ok) {
        std::cerr << "run_workspace_jit(main) error: " << jmain.error << "\n";
    }
    CHECK(jmain.ok);
    CHECK(jmain.exit_value == 0);

    const JitRunResult jans =
        TelosLlvmBackend::run_workspace_jit(*ws.verified, "app_mod", "compute_answer");
    if (!jans.ok) {
        std::cerr << "run_workspace_jit(compute_answer) error: " << jans.error << "\n";
    }
    CHECK(jans.ok);
    CHECK(jans.exit_value == 42);

    // Fail closed on unknown module / unknown function
    CHECK(!TelosLlvmBackend::run_workspace_jit(*ws.verified, "no_such_mod", "main").ok);
    CHECK(!TelosLlvmBackend::run_workspace_jit(*ws.verified, "app_mod", "no_such_fn").ok);
}

// ============================================================================
// Test 16: v0.5 3-Module Transitive Struct ABI Layout (base -> mid -> app)
// ============================================================================

void test_v5_transitive_3_module_struct_abi_layout() {
    using namespace telos;

    TempDirGuard tmp("telos_v5_transitive_abi");

    // Module 1: base — 24-byte struct Point (>16B => SysV ByVal / SRet)
    TelosModule base;
    base.ir_version = 5;
    base.module_name = "base";
    {
        StructDecl pt;
        pt.name = "Point";
        pt.visibility = Visibility::Public;
        pt.fields = {
            FieldDecl{"x", TelosType{TypeKind::I64}},
            FieldDecl{"y", TelosType{TypeKind::I64}},
            FieldDecl{"flag", TelosType{TypeKind::Bool}},
            FieldDecl{"tag", TelosType{TypeKind::U8}},
        };
        base.structs.push_back(std::move(pt));

        FuncDecl mk;
        mk.id = "fn:make_point";
        mk.name = "make_point";
        mk.visibility = Visibility::Public;
        mk.visibility_explicit = true;
        mk.params = {
            ParamDecl{"x", TelosType{TypeKind::I64}},
            ParamDecl{"y", TelosType{TypeKind::I64}},
            ParamDecl{"flag", TelosType{TypeKind::Bool}},
            ParamDecl{"tag", TelosType{TypeKind::U8}},
        };
        mk.ret_type = TelosType::make_struct("Point");
        mk.body.push_back(Stmt::Return{Expr::make_struct_init(
            "Point",
            {Expr::make_var("x"), Expr::make_var("y"), Expr::make_var("flag"),
             Expr::make_var("tag")})});
        base.functions.push_back(std::move(mk));

        FuncDecl chk;
        chk.id = "fn:point_checksum";
        chk.name = "point_checksum";
        chk.visibility = Visibility::Public;
        chk.visibility_explicit = true;
        chk.params = {ParamDecl{"p", TelosType::make_struct("Point")}};
        chk.ret_type = TelosType{TypeKind::I64};
        chk.body.push_back(Stmt::Let{
            "f_i64",
            TelosType{TypeKind::I64},
            Expr::make_cast(TelosType{TypeKind::I64},
                            Expr::make_field_get(Expr::make_var("p"), "flag")),
        });
        chk.body.push_back(Stmt::Let{
            "t_i64",
            TelosType{TypeKind::I64},
            Expr::make_cast(TelosType{TypeKind::I64},
                            Expr::make_field_get(Expr::make_var("p"), "tag")),
        });
        chk.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add,
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_binary(
                    BinaryOp::Mul,
                    Expr::make_field_get(Expr::make_var("p"), "x"),
                    Expr::make_i64(100)),
                Expr::make_binary(
                    BinaryOp::Mul,
                    Expr::make_field_get(Expr::make_var("p"), "y"),
                    Expr::make_i64(10))),
            Expr::make_binary(BinaryOp::Add, Expr::make_var("f_i64"), Expr::make_var("t_i64")))});
        base.functions.push_back(std::move(chk));
    }

    // Module 2: mid — imports base as "b", embeds b::Point in Segment (48 bytes)
    TelosModule mid;
    mid.ir_version = 5;
    mid.module_name = "mid";
    mid.imports.push_back(ImportDecl{"base", "b", {}});
    {
        StructDecl seg;
        seg.name = "Segment";
        seg.visibility = Visibility::Public;
        seg.fields = {
            FieldDecl{"a", TelosType::make_struct("b::Point")},
            FieldDecl{"b", TelosType::make_struct("b::Point")},
        };
        mid.structs.push_back(std::move(seg));

        FuncDecl mk_seg;
        mk_seg.id = "fn:make_segment";
        mk_seg.name = "make_segment";
        mk_seg.visibility = Visibility::Public;
        mk_seg.visibility_explicit = true;
        mk_seg.params = {
            ParamDecl{"a", TelosType::make_struct("b::Point")},
            ParamDecl{"b", TelosType::make_struct("b::Point")},
        };
        mk_seg.ret_type = TelosType::make_struct("Segment");
        mk_seg.body.push_back(Stmt::Return{
            Expr::make_struct_init("Segment", {Expr::make_var("a"), Expr::make_var("b")})});
        mid.functions.push_back(std::move(mk_seg));

        FuncDecl score;
        score.id = "fn:segment_score";
        score.name = "segment_score";
        score.visibility = Visibility::Public;
        score.visibility_explicit = true;
        score.params = {ParamDecl{"seg", TelosType::make_struct("Segment")}};
        score.ret_type = TelosType{TypeKind::I64};
        score.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add,
            Expr::make_call("b::fn:point_checksum",
                            {Expr::make_field_get(Expr::make_var("seg"), "a")}),
            Expr::make_call("b::fn:point_checksum",
                            {Expr::make_field_get(Expr::make_var("seg"), "b")}))});
        mid.functions.push_back(std::move(score));
    }

    // Module 3: app — imports base as "b_alias" and mid as "m_alias" (distinct aliases!)
    TelosModule app;
    app.ir_version = 5;
    app.module_name = "app";
    app.imports.push_back(ImportDecl{"base", "b_alias", {}});
    app.imports.push_back(ImportDecl{"mid", "m_alias", {}});
    {
        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.visibility = Visibility::Public;
        main_fn.visibility_explicit = true;
        main_fn.ret_type = TelosType{TypeKind::I32};

        main_fn.body.push_back(Stmt::Let{
            "p1",
            TelosType::make_struct("b_alias::Point"),
            Expr::make_call("b_alias::fn:make_point",
                            {Expr::make_i64(3), Expr::make_i64(4), Expr::make_bool(true),
                             Expr::make_cast(TelosType{TypeKind::U8}, Expr::make_i32(5))}),
        });
        main_fn.body.push_back(Stmt::Let{
            "p2",
            TelosType::make_struct("b_alias::Point"),
            Expr::make_struct_init(
                "b_alias::Point",
                {Expr::make_i64(7), Expr::make_i64(8), Expr::make_bool(false),
                 Expr::make_cast(TelosType{TypeKind::U8}, Expr::make_i32(2))}),
        });
        main_fn.body.push_back(Stmt::Let{
            "seg",
            TelosType::make_struct("m_alias::Segment"),
            Expr::make_call("m_alias::fn:make_segment", {Expr::make_var("p1"), Expr::make_var("p2")}),
        });
        main_fn.body.push_back(Stmt::Let{
            "sc",
            TelosType{TypeKind::I64},
            Expr::make_call("m_alias::fn:segment_score", {Expr::make_var("seg")}),
        });
        main_fn.body.push_back(Stmt::Let{
            "direct_sum",
            TelosType{TypeKind::I64},
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_field_get(Expr::make_field_get(Expr::make_var("seg"), "a"), "x"),
                Expr::make_field_get(Expr::make_field_get(Expr::make_var("seg"), "b"), "y")),
        });
        // p1: 3*100 + 4*10 + 1 + 5 = 346; p2: 7*100 + 8*10 + 0 + 2 = 782; total = 1128; direct = 11
        Stmt::If chk_if;
        chk_if.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("sc"), Expr::make_i64(1128)),
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("direct_sum"), Expr::make_i64(11)));
        chk_if.then_body.push_back(Stmt::Return{Expr::make_i32(0)});
        chk_if.else_body.push_back(Stmt::Return{Expr::make_i32(1)});
        main_fn.body.push_back(std::move(chk_if));
        app.functions.push_back(std::move(main_fn));
    }

    TelosVerifyOptions vopts;
    vopts.strict_dead_code = false;
    const auto ws = TelosVerifier::verify_workspace({app, mid, base}, vopts);
    if (!ws.ok) {
        for (const auto& d : ws.diagnostics) {
            std::cerr << "v5 transitive verify diag: " << d.code << " @ " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(ws.ok && ws.verified.has_value());
    if (!ws.verified.has_value()) {
        return;
    }

    // 1. Multi-module ORC LLJIT
    const JitRunResult jres = TelosLlvmBackend::run_workspace_jit(*ws.verified, "app", "main");
    if (!jres.ok) {
        std::cerr << "v5 transitive LLJIT error: " << jres.error << "\n";
    }
    CHECK(jres.ok);
    CHECK(jres.exit_value == 0);

    // 2. Native 3-object ELF executable
    std::vector<std::string> objs;
    for (const auto& vm : ws.verified->ordered_modules()) {
        const auto obj_path = tmp.dir / (vm.module().module_name + ".o");
        const auto it = ws.verified->import_tables().find(vm.module().module_name);
        const ImportedSymbolTable* imp =
            (it == ws.verified->import_tables().end()) ? nullptr : &it->second;
        const CodegenResult cr = TelosLlvmBackend::emit_module_object(
            vm, imp, nullptr, obj_path.string(), CodegenOptions{.opt_level = OptLevel::O2});
        if (!cr.ok) {
            std::cerr << "v5 transitive emit_module_object(" << vm.module().module_name
                      << ") error: " << cr.error << "\n";
        }
        CHECK(cr.ok);
        objs.push_back(obj_path.string());
    }
    const auto exe_path = tmp.dir / "transitive_app";
    const LinkResult lr = TelosLlvmBackend::link_objects_to_executable(objs, exe_path.string());
    CHECK(lr.ok);
    const ProcResult rr = spawn_process({exe_path.string()}, false);
    CHECK(rr.spawned && rr.exit_code == 0);
}

// ============================================================================
// Test 17: Negative Cross-Module Attribute Propagation & Strict owner_module Key
// ============================================================================

void test_v5_negative_cross_module_attr_propagation() {
    using namespace telos;

    auto extract_fn_attrs = [](const std::string& ir, const std::string& sym) -> std::string {
        const std::string needle = "@" + sym + "(";
        std::string decl_line;
        size_t start = 0;
        while (start < ir.size()) {
            const size_t nl = ir.find('\n', start);
            const std::string line = ir.substr(start, nl == std::string::npos ? std::string::npos : nl - start);
            if ((line.rfind("declare ", 0) == 0 || line.rfind("define ", 0) == 0) &&
                line.find(needle) != std::string::npos) {
                decl_line = line;
                break;
            }
            if (nl == std::string::npos) {
                break;
            }
            start = nl + 1;
        }
        if (decl_line.empty()) {
            return {};
        }
        std::string combined = decl_line;
        const size_t hash_pos = decl_line.rfind('#');
        if (hash_pos != std::string::npos) {
            size_t end_digits = hash_pos + 1;
            while (end_digits < decl_line.size() &&
                   std::isdigit(static_cast<unsigned char>(decl_line[end_digits]))) {
                ++end_digits;
            }
            const std::string attr_id = decl_line.substr(hash_pos, end_digits - hash_pos);
            const std::string attr_needle = "attributes " + attr_id + " = {";
            const size_t apos = ir.find(attr_needle);
            if (apos != std::string::npos) {
                const size_t aend = ir.find('}', apos);
                combined += " || " + ir.substr(apos, aend - apos + 1);
            }
        }
        return combined;
    };

    TelosModule provider;
    provider.ir_version = 5;
    provider.module_name = "impure_pure";
    {
        ExternFuncDecl ext_abs;
        ext_abs.id = "extern:abs";
        ext_abs.c_name = "abs";
        ext_abs.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        ext_abs.ret_type = TelosType{TypeKind::I32};
        ext_abs.effects = EffectBits::Pure;
        provider.externs.push_back(std::move(ext_abs));

        // 1. Pure fn calling Pure extern -> MUST NOT get willreturn / memory(none) / memory(read)
        FuncDecl f_ext;
        f_ext.id = "fn:calls_pure_extern";
        f_ext.name = "calls_pure_extern";
        f_ext.visibility = Visibility::Public;
        f_ext.visibility_explicit = true;
        f_ext.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        f_ext.ret_type = TelosType{TypeKind::I32};
        f_ext.effects = EffectBits::Pure;
        f_ext.body.push_back(Stmt::Return{Expr::make_call("extern:abs", {Expr::make_var("x")})});
        provider.functions.push_back(std::move(f_ext));

        // 2. Pure fn constructing & dropping a local Mutex<i64> -> calls pthread_mutex_destroy!
        FuncDecl f_mtx;
        f_mtx.id = "fn:local_mutex_fn";
        f_mtx.name = "local_mutex_fn";
        f_mtx.visibility = Visibility::Public;
        f_mtx.visibility_explicit = true;
        f_mtx.params = {ParamDecl{"x", TelosType{TypeKind::I64}}};
        f_mtx.ret_type = TelosType{TypeKind::I64};
        f_mtx.effects = EffectBits::Pure;
        f_mtx.body.push_back(Stmt::Let{
            "m",
            TelosType::make_mutex(TelosType{TypeKind::I64}),
            Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_var("x")),
        });
        f_mtx.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i64(1))});
        provider.functions.push_back(std::move(f_mtx));

        // 3. Truly pure terminating fn -> SHOULD get willreturn + memory(none)!
        FuncDecl f_pure;
        f_pure.id = "fn:truly_pure";
        f_pure.name = "truly_pure";
        f_pure.visibility = Visibility::Public;
        f_pure.visibility_explicit = true;
        f_pure.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        f_pure.ret_type = TelosType{TypeKind::I32};
        f_pure.effects = EffectBits::Pure;
        f_pure.body.push_back(
            Stmt::Return{Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(1))});
        provider.functions.push_back(std::move(f_pure));
    }

    TelosModule caller;
    caller.ir_version = 5;
    caller.module_name = "caller";
    caller.imports.push_back(ImportDecl{"impure_pure", "ip", {}});
    {
        FuncDecl use_all;
        use_all.id = "fn:use_all";
        use_all.name = "use_all";
        use_all.visibility = Visibility::Public;
        use_all.visibility_explicit = true;
        use_all.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        use_all.ret_type = TelosType{TypeKind::I64};
        use_all.effects = EffectBits::Pure;
        use_all.body.push_back(Stmt::Let{
            "a", TelosType{TypeKind::I32}, Expr::make_call("ip::fn:calls_pure_extern", {Expr::make_var("x")})});
        use_all.body.push_back(Stmt::Let{
            "b", TelosType{TypeKind::I64},
            Expr::make_call("ip::fn:local_mutex_fn", {Expr::make_cast(TelosType{TypeKind::I64}, Expr::make_var("a"))})});
        use_all.body.push_back(Stmt::Let{
            "d", TelosType{TypeKind::I32}, Expr::make_call("ip::fn:truly_pure", {Expr::make_var("a")})});
        use_all.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add, Expr::make_var("b"), Expr::make_cast(TelosType{TypeKind::I64}, Expr::make_var("d")))});
        caller.functions.push_back(std::move(use_all));

        FuncDecl use_pure_only;
        use_pure_only.id = "fn:use_pure_only";
        use_pure_only.name = "use_pure_only";
        use_pure_only.visibility = Visibility::Public;
        use_pure_only.visibility_explicit = true;
        use_pure_only.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        use_pure_only.ret_type = TelosType{TypeKind::I32};
        use_pure_only.effects = EffectBits::Pure;
        use_pure_only.body.push_back(
            Stmt::Return{Expr::make_call("ip::fn:truly_pure", {Expr::make_var("x")})});
        caller.functions.push_back(std::move(use_pure_only));
    }

    TelosVerifyOptions vopts;
    vopts.strict_dead_code = false;
    const auto ws = TelosVerifier::verify_workspace({provider, caller}, vopts);
    if (!ws.ok) {
        for (const auto& d : ws.diagnostics) {
            std::cerr << "v5 neg attr verify diag: " << d.code << " @ " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(ws.ok && ws.verified.has_value());
    if (!ws.verified.has_value()) {
        return;
    }

    const auto hints = TelosLlvmBackend::build_workspace_proof_hints(*ws.verified);
    CHECK(hints.contains("impure_pure"));
    const auto& ph = hints.at("impure_pure").pure_terminating_fn_ids;
    CHECK(ph.contains("fn:truly_pure"));
    CHECK(!ph.contains("fn:calls_pure_extern"));
    CHECK(!ph.contains("fn:local_mutex_fn"));

    const VerifiedTelosModule* vm_caller = ws.verified->find_module("caller");
    CHECK(vm_caller != nullptr);
    if (!vm_caller) {
        return;
    }
    const auto imp_it = ws.verified->import_tables().find("caller");
    const ImportedSymbolTable* imp =
        (imp_it == ws.verified->import_tables().end()) ? nullptr : &imp_it->second;

    const CodegenResult ir_res = TelosLlvmBackend::emit_module_ir(
        *vm_caller, imp, &hints, CodegenOptions{.opt_level = OptLevel::O0});
    CHECK(ir_res.ok);

    const std::string a_pure = extract_fn_attrs(ir_res.llvm_ir, "__telos_m_11_impure_pure_truly_pure");
    const std::string a_ext = extract_fn_attrs(ir_res.llvm_ir, "__telos_m_11_impure_pure_calls_pure_extern");
    const std::string a_mtx = extract_fn_attrs(ir_res.llvm_ir, "__telos_m_11_impure_pure_local_mutex_fn");
    const std::string a_caller_all = extract_fn_attrs(ir_res.llvm_ir, "__telos_m_6_caller_use_all");
    const std::string a_caller_pure = extract_fn_attrs(ir_res.llvm_ir, "__telos_m_6_caller_use_pure_only");

    CHECK(!a_pure.empty() && a_pure.find("willreturn") != std::string::npos &&
          a_pure.find("memory(none)") != std::string::npos);
    CHECK(!a_caller_pure.empty() && a_caller_pure.find("willreturn") != std::string::npos &&
          a_caller_pure.find("memory(none)") != std::string::npos);

    for (const std::string& bad_attrs : {a_ext, a_mtx, a_caller_all}) {
        CHECK(!bad_attrs.empty());
        CHECK(bad_attrs.find("willreturn") == std::string::npos);
        CHECK(bad_attrs.find("memory(none)") == std::string::npos);
        CHECK(bad_attrs.find("memory(read)") == std::string::npos);
    }

    // Strict owner_module lookup: keying import_hints ONLY by alias "ip" MUST fail closed!
    std::unordered_map<std::string, ImportedModuleProofHints> alias_only_hints;
    alias_only_hints.emplace("ip", hints.at("impure_pure"));
    const CodegenResult ir_alias = TelosLlvmBackend::emit_module_ir(
        *vm_caller, imp, &alias_only_hints, CodegenOptions{.opt_level = OptLevel::O0});
    CHECK(ir_alias.ok);
    const std::string a_pure_alias =
        extract_fn_attrs(ir_alias.llvm_ir, "__telos_m_11_impure_pure_truly_pure");
    CHECK(!a_pure_alias.empty());
    CHECK(a_pure_alias.find("willreturn") == std::string::npos);
    CHECK(a_pure_alias.find("memory(none)") == std::string::npos);

    // Also verify recursive Pure fn (when verify_contracts=false) is NEVER marked pure_terminating
    {
        TelosModule rec_mod;
        rec_mod.ir_version = 5;
        rec_mod.module_name = "rec_mod";
        FuncDecl f_rec;
        f_rec.id = "fn:pure_recursive";
        f_rec.name = "pure_recursive";
        f_rec.visibility = Visibility::Public;
        f_rec.visibility_explicit = true;
        f_rec.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        f_rec.ret_type = TelosType{TypeKind::I32};
        f_rec.effects = EffectBits::Pure;
        Stmt::If base_if;
        base_if.cond = Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i32(0));
        base_if.then_body.push_back(Stmt::Return{Expr::make_i32(0)});
        base_if.else_body.push_back(Stmt::Return{Expr::make_call(
            "fn:pure_recursive",
            {Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_i32(1))})});
        f_rec.body.push_back(std::move(base_if));
        rec_mod.functions.push_back(std::move(f_rec));

        TelosVerifyOptions nvc_opts;
        nvc_opts.strict_dead_code = false;
        nvc_opts.verify_contracts = false;
        const auto rec_ws = TelosVerifier::verify_workspace({rec_mod}, nvc_opts);
        CHECK(rec_ws.ok && rec_ws.verified.has_value());
        if (rec_ws.verified.has_value()) {
            const auto rec_hints = TelosLlvmBackend::build_workspace_proof_hints(*rec_ws.verified);
            CHECK(!rec_hints.at("rec_mod").pure_terminating_fn_ids.contains("fn:pure_recursive"));
        }
    }
}

// ============================================================================
// Test 18: Workspace C Header Edge Cases (Digit Module, Dup Structs, Enum/Result/Box)
// ============================================================================

void test_v5_workspace_c_header_edge_cases_and_hygiene() {
    using namespace telos;

    TempDirGuard tmp("telos_v5_hdr_hygiene");

    // Digit-prefixed module name "2d_math" + duplicate struct "Point" + Private type + non-export_c Public fn
    TelosModule m2d;
    m2d.ir_version = 5;
    m2d.module_name = "2d_math";
    {
        StructDecl pt;
        pt.name = "Point";
        pt.visibility = Visibility::Public;
        pt.fields = {
            FieldDecl{"x", TelosType{TypeKind::I64}},
            FieldDecl{"y", TelosType{TypeKind::I64}},
        };
        m2d.structs.push_back(std::move(pt));

        StructDecl secret;
        secret.name = "Secret2D";
        secret.visibility = Visibility::Private;
        secret.fields = {FieldDecl{"k", TelosType{TypeKind::I32}}};
        m2d.structs.push_back(std::move(secret));

        EnumDecl axis;
        axis.name = "Axis";
        axis.visibility = Visibility::Public;
        axis.variants = {
            VariantDecl{"X", TelosType{TypeKind::I64}},
            VariantDecl{"Y", TelosType{TypeKind::I64}},
            VariantDecl{"Zero", std::nullopt},
        };
        m2d.enums.push_back(std::move(axis));

        FuncDecl pub_non_c;
        pub_non_c.id = "fn:internal_2d_pub";
        pub_non_c.name = "internal_2d_pub";
        pub_non_c.visibility = Visibility::Public;
        pub_non_c.visibility_explicit = true;
        pub_non_c.params = {ParamDecl{"p", TelosType::make_struct("Point")}};
        pub_non_c.ret_type = TelosType{TypeKind::I64};
        pub_non_c.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add,
            Expr::make_field_get(Expr::make_var("p"), "x"),
            Expr::make_field_get(Expr::make_var("p"), "y"))});
        m2d.functions.push_back(std::move(pub_non_c));

        FuncDecl c_mk;
        c_mk.id = "fn:make_2d_pt";
        c_mk.name = "make_2d_pt";
        c_mk.export_c = true;
        c_mk.visibility = Visibility::Public;
        c_mk.visibility_explicit = true;
        c_mk.params = {
            ParamDecl{"x", TelosType{TypeKind::I64}},
            ParamDecl{"y", TelosType{TypeKind::I64}},
        };
        c_mk.ret_type = TelosType::make_struct("Point");
        c_mk.body.push_back(
            Stmt::Return{Expr::make_struct_init("Point", {Expr::make_var("x"), Expr::make_var("y")})});
        m2d.functions.push_back(std::move(c_mk));

        FuncDecl c_ax;
        c_ax.id = "fn:axis_val";
        c_ax.name = "axis_val";
        c_ax.export_c = true;
        c_ax.visibility = Visibility::Public;
        c_ax.visibility_explicit = true;
        c_ax.params = {ParamDecl{"a", TelosType::make_enum("Axis")}};
        c_ax.ret_type = TelosType{TypeKind::I64};
        {
            Stmt::Match m;
            m.scrutinee = Expr::make_var("a");
            m.arms.push_back(MatchArm{"X", "v", {Stmt::Return{Expr::make_var("v")}}});
            m.arms.push_back(MatchArm{
                "Y", "v",
                {Stmt::Return{Expr::make_binary(BinaryOp::Mul, Expr::make_var("v"), Expr::make_i64(2))}}});
            m.arms.push_back(MatchArm{"Zero", std::nullopt, {Stmt::Return{Expr::make_i64(0)}}});
            c_ax.body.push_back(std::move(m));
        }
        m2d.functions.push_back(std::move(c_ax));
    }

    // Second digit-prefixed module "3d_math" ALSO defining Public struct "Point" + Box/Result across modules!
    TelosModule m3d;
    m3d.ir_version = 5;
    m3d.module_name = "3d_math";
    m3d.imports.push_back(ImportDecl{"2d_math", "m2d", {}});
    {
        StructDecl pt3;
        pt3.name = "Point";
        pt3.visibility = Visibility::Public;
        pt3.fields = {
            FieldDecl{"x", TelosType{TypeKind::I64}},
            FieldDecl{"y", TelosType{TypeKind::I64}},
            FieldDecl{"z", TelosType{TypeKind::I64}},
        };
        m3d.structs.push_back(std::move(pt3));

        FuncDecl proj;
        proj.id = "fn:project_3d_to_2d";
        proj.name = "project_3d_to_2d";
        proj.export_c = true;
        proj.visibility = Visibility::Public;
        proj.visibility_explicit = true;
        proj.params = {ParamDecl{"p", TelosType::make_struct("Point")}};
        proj.ret_type = TelosType::make_struct("m2d::Point");
        proj.body.push_back(Stmt::Return{Expr::make_struct_init(
            "m2d::Point",
            {Expr::make_field_get(Expr::make_var("p"), "x"),
             Expr::make_field_get(Expr::make_var("p"), "y")})});
        m3d.functions.push_back(std::move(proj));

        FuncDecl box_pt;
        box_pt.id = "fn:box_2d_pt";
        box_pt.name = "box_2d_pt";
        box_pt.export_c = true;
        box_pt.visibility = Visibility::Public;
        box_pt.visibility_explicit = true;
        box_pt.params = {ParamDecl{"p", TelosType::make_struct("m2d::Point")}};
        box_pt.ret_type = TelosType::make_result(
            TelosType::make_box(TelosType::make_struct("m2d::Point")), TelosType{TypeKind::I32});
        box_pt.effects = EffectBits::Alloc;
        box_pt.body.push_back(Stmt::Return{
            Expr::make_box_new(TelosType::make_struct("m2d::Point"), Expr::make_var("p"))});
        m3d.functions.push_back(std::move(box_pt));

        FuncDecl consume_box;
        consume_box.id = "fn:consume_box_2d";
        consume_box.name = "consume_box_2d";
        consume_box.export_c = true;
        consume_box.visibility = Visibility::Public;
        consume_box.visibility_explicit = true;
        consume_box.params = {
            ParamDecl{"b", TelosType::make_box(TelosType::make_struct("m2d::Point"))},
        };
        consume_box.ret_type = TelosType{TypeKind::I64};
        consume_box.body.push_back(Stmt::Return{
            Expr::make_call("m2d::fn:internal_2d_pub", {Expr::make_deref(Expr::make_var("b"))})});
        m3d.functions.push_back(std::move(consume_box));
    }

    TelosVerifyOptions vopts;
    vopts.strict_dead_code = false;
    const auto ws = TelosVerifier::verify_workspace({m2d, m3d}, vopts);
    if (!ws.ok) {
        for (const auto& d : ws.diagnostics) {
            std::cerr << "v5 hdr hygiene verify diag: " << d.code << " @ " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(ws.ok && ws.verified.has_value());
    if (!ws.verified.has_value()) {
        return;
    }

    const std::string hdr = TelosLlvmBackend::emit_workspace_c_header(*ws.verified);
    CHECK(hdr.find("#ifndef TELOS_WS_M_2D_MATH_M_3D_MATH_H") != std::string::npos);
    CHECK(hdr.find("__H") == std::string::npos);
    CHECK(hdr.find("typedef struct m_2d_math_Point") != std::string::npos);
    CHECK(hdr.find("typedef struct m_3d_math_Point") != std::string::npos);
    CHECK(hdr.find("enum Axis_Tag") != std::string::npos);
    CHECK(hdr.find("Secret2D") == std::string::npos);
    CHECK(hdr.find("internal_2d_pub") == std::string::npos);
    CHECK(hdr.find("::") == std::string::npos);

    const auto hints = TelosLlvmBackend::build_workspace_proof_hints(*ws.verified);
    std::vector<std::string> objs;
    for (const auto& vm : ws.verified->ordered_modules()) {
        const auto obj_path = tmp.dir / (vm.module().module_name + ".o");
        const auto it = ws.verified->import_tables().find(vm.module().module_name);
        const ImportedSymbolTable* imp =
            (it == ws.verified->import_tables().end()) ? nullptr : &it->second;
        CHECK(TelosLlvmBackend::emit_module_object(
                  vm, imp, &hints, obj_path.string(), CodegenOptions{.opt_level = OptLevel::O2})
                  .ok);
        objs.push_back(obj_path.string());
    }

    const auto lib_a = tmp.dir / "libmath_edge.a";
    const auto hdr_h = tmp.dir / "math_edge.h";
    CHECK(TelosLlvmBackend::link_objects_to_static_lib(objs, lib_a.string()).ok);
    CHECK(write_text_file(hdr_h, hdr));

    const char* harness_src =
        "#include \"math_edge.h\"\n"
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "    m_2d_math_Point p2 = make_2d_pt(10, 20);\n"
        "    m_3d_math_Point p3 = { 5, 7, 99 };\n"
        "    m_2d_math_Point proj = project_3d_to_2d(p3);\n"
        "    if (p2.x != 10 || p2.y != 20) return 1;\n"
        "    if (proj.x != 5 || proj.y != 7) return 2;\n"
        "    Axis ax;\n"
        "    ax.tag = Axis_Y;\n"
        "    ax.payload.Y = 21;\n"
        "    if (axis_val(ax) != 42) return 3;\n"
        "    telos_result_B_S15_m_2d_math_Point_i32 boxed = box_2d_pt(proj);\n"
        "    if (boxed.tag != 0) return 4;\n"
        "    int64_t sum = consume_box_2d(boxed.payload.ok);\n"
        "    if (sum != 12) return 5;\n"
        "    printf(\"EDGE_OK %lld\\n\", (long long)sum);\n"
        "    return 0;\n"
        "}\n";
    const auto c11_path = tmp.dir / "edge_c11.c";
    const auto cpp20_path = tmp.dir / "edge_cpp20.cpp";
    const auto exe_c11 = tmp.dir / "edge_c11";
    const auto exe_cpp20 = tmp.dir / "edge_cpp20";
    CHECK(write_text_file(c11_path, harness_src));
    CHECK(write_text_file(cpp20_path, harness_src));

    const ProcResult cc_c11 = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror", c11_path.string(), lib_a.string(),
         "-pthread", "-o", exe_c11.string()},
        true);
    if (cc_c11.exit_code != 0) {
        std::cerr << "edge C11 stderr:\n" << cc_c11.stderr_data << "\nHeader:\n" << hdr << "\n";
    }
    CHECK(cc_c11.spawned && cc_c11.exit_code == 0);

    const ProcResult cc_cpp20 = spawn_process(
        {"c++", "-std=c++20", "-Wall", "-Wextra", "-Werror", cpp20_path.string(), lib_a.string(),
         "-pthread", "-o", exe_cpp20.string()},
        true);
    if (cc_cpp20.exit_code != 0) {
        std::cerr << "edge C++20 stderr:\n" << cc_cpp20.stderr_data << "\n";
    }
    CHECK(cc_cpp20.spawned && cc_cpp20.exit_code == 0);

    const ProcResult r1 = spawn_process({exe_c11.string()}, false);
    const ProcResult r2 = spawn_process({exe_cpp20.string()}, false);
    CHECK(r1.spawned && r1.exit_code == 0 && r1.stdout_data == "EDGE_OK 12\n");
    CHECK(r2.spawned && r2.exit_code == 0 && r2.stdout_data == "EDGE_OK 12\n");
}

// ============================================================================
// Test 19: Cross-Module Atomic<i64> Global & Box/Buf RAII Balance (-Wl,--wrap)
// ============================================================================

void test_v5_cross_module_atomic_and_raii_box_buf_balance() {
    using namespace telos;

    TempDirGuard tmp("telos_v5_atomic_raii");

    TelosModule mem_sync;
    mem_sync.ir_version = 5;
    mem_sync.module_name = "mem_sync";
    {
        GlobalDecl ctr;
        ctr.id = "g:counter";
        ctr.name = "counter";
        ctr.type = TelosType::make_atomic(TelosType{TypeKind::I64});
        ctr.init = Expr::make_i64(10);
        ctr.visibility = Visibility::Public;
        mem_sync.globals.push_back(std::move(ctr));

        FuncDecl bump;
        bump.id = "fn:bump_atomic";
        bump.name = "bump_atomic";
        bump.visibility = Visibility::Public;
        bump.visibility_explicit = true;
        bump.params = {ParamDecl{"delta", TelosType{TypeKind::I64}}};
        bump.ret_type = TelosType{TypeKind::I64};
        bump.effects = EffectBits::Lock;
        bump.body.push_back(Stmt::Return{Expr::make_atomic_fetch_add(
            Expr::make_var("counter"), Expr::make_var("delta"), MemoryOrder::AcqRel)});
        mem_sync.functions.push_back(std::move(bump));

        FuncDecl mk_box;
        mk_box.id = "fn:make_box_i64";
        mk_box.name = "make_box_i64";
        mk_box.visibility = Visibility::Public;
        mk_box.visibility_explicit = true;
        mk_box.params = {ParamDecl{"v", TelosType{TypeKind::I64}}};
        mk_box.ret_type =
            TelosType::make_result(TelosType::make_box(TelosType{TypeKind::I64}),
                                   TelosType{TypeKind::I32});
        mk_box.effects = EffectBits::Alloc;
        mk_box.body.push_back(
            Stmt::Return{Expr::make_box_new(TelosType{TypeKind::I64}, Expr::make_var("v"))});
        mem_sync.functions.push_back(std::move(mk_box));

        FuncDecl mk_buf;
        mk_buf.id = "fn:make_buf_i32";
        mk_buf.name = "make_buf_i32";
        mk_buf.visibility = Visibility::Public;
        mk_buf.visibility_explicit = true;
        mk_buf.params = {ParamDecl{"n", TelosType{TypeKind::I64}}};
        mk_buf.ret_type =
            TelosType::make_result(TelosType::make_buf(TelosType{TypeKind::I32}),
                                   TelosType{TypeKind::I32});
        mk_buf.effects = EffectBits::Alloc;
        mk_buf.requires_exprs = {
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("n"), Expr::make_i64(1)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i64(1024)),
        };
        mk_buf.body.push_back(
            Stmt::Return{Expr::make_buf_alloc(TelosType{TypeKind::I32}, Expr::make_var("n"))});
        mem_sync.functions.push_back(std::move(mk_buf));
    }

    TelosModule consumer;
    consumer.ir_version = 5;
    consumer.module_name = "consumer";
    consumer.imports.push_back(ImportDecl{"mem_sync", "ms", {}});
    {
        FuncDecl run_fn;
        run_fn.id = "fn:run_cross_atomic_raii";
        run_fn.name = "run_cross_atomic_raii";
        run_fn.export_c = true;
        run_fn.visibility = Visibility::Public;
        run_fn.visibility_explicit = true;
        run_fn.ret_type = TelosType{TypeKind::I64};
        run_fn.effects = EffectBits::Lock | EffectBits::Alloc;

        // Cross-module Atomic<i64> store, load, fetch_add, cas
        run_fn.body.push_back(
            Stmt::AtomicStore{Expr::make_var("ms::counter"), Expr::make_i64(100), MemoryOrder::Release});
        run_fn.body.push_back(Stmt::Let{
            "v0", TelosType{TypeKind::I64},
            Expr::make_atomic_load(Expr::make_var("ms::counter"), MemoryOrder::Acquire)});
        run_fn.body.push_back(Stmt::Let{
            "prev", TelosType{TypeKind::I64},
            Expr::make_call("ms::fn:bump_atomic", {Expr::make_i64(25)})});
        run_fn.body.push_back(Stmt::Let{
            "cas_ok", TelosType{TypeKind::Bool},
            Expr::make_atomic_cas(Expr::make_var("ms::counter"), Expr::make_i64(125),
                                  Expr::make_i64(200), MemoryOrder::AcqRel, MemoryOrder::Acquire)});
        run_fn.body.push_back(Stmt::Let{
            "v1", TelosType{TypeKind::I64},
            Expr::make_atomic_load(Expr::make_var("ms::counter"), MemoryOrder::SeqCst)});

        run_fn.body.push_back(Stmt::Let{"total", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        {
            Stmt::If ok_at;
            ok_at.cond = Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(BinaryOp::Eq, Expr::make_var("v0"), Expr::make_i64(100)),
                    Expr::make_binary(BinaryOp::Eq, Expr::make_var("prev"), Expr::make_i64(100))),
                Expr::make_binary(
                    BinaryOp::And, Expr::make_var("cas_ok"),
                    Expr::make_binary(BinaryOp::Eq, Expr::make_var("v1"), Expr::make_i64(200))));
            ok_at.then_body.push_back(Stmt::Assign{"total", Expr::make_var("v1")});
            run_fn.body.push_back(std::move(ok_at));
        }

        // Cross-module Box<i64> return & drop in consumer
        {
            Stmt::Match mb;
            mb.scrutinee = Expr::make_call("ms::fn:make_box_i64", {Expr::make_i64(42)});
            mb.arms.push_back(MatchArm{
                "Ok", "bx",
                {Stmt::Assign{"total", Expr::make_binary(BinaryOp::Add, Expr::make_var("total"),
                                                         Expr::make_deref(Expr::make_var("bx")))}}});
            mb.arms.push_back(MatchArm{"Err", "e", {Stmt::Assign{"total", Expr::make_i64(-1)}}});
            run_fn.body.push_back(std::move(mb));
        }

        // Cross-module Buf<i32> return, mutate, index & drop in consumer
        {
            Stmt::Match mf;
            mf.scrutinee = Expr::make_call("ms::fn:make_buf_i32", {Expr::make_i64(4)});
            Stmt::If len_ok;
            len_ok.cond =
                Expr::make_binary(BinaryOp::Gte, Expr::make_buf_len(Expr::make_var("buf")),
                                  Expr::make_i64(4));
            len_ok.then_body.push_back(Stmt::SliceSet{"buf", Expr::make_i64(0), Expr::make_i32(7)});
            len_ok.then_body.push_back(Stmt::SliceSet{"buf", Expr::make_i64(3), Expr::make_i32(11)});
            len_ok.then_body.push_back(Stmt::Let{
                "bsum", TelosType{TypeKind::I32},
                Expr::make_binary(
                    BinaryOp::Add,
                    Expr::make_slice_index(Expr::make_var("buf"), Expr::make_i64(0)),
                    Expr::make_slice_index(Expr::make_var("buf"), Expr::make_i64(3)))});
            len_ok.then_body.push_back(Stmt::Assign{
                "total",
                Expr::make_binary(
                    BinaryOp::Add, Expr::make_var("total"),
                    Expr::make_cast(TelosType{TypeKind::I64}, Expr::make_var("bsum")))});
            mf.arms.push_back(MatchArm{"Ok", "buf", {std::move(len_ok)}});
            mf.arms.push_back(MatchArm{"Err", "e", {Stmt::Assign{"total", Expr::make_i64(-2)}}});
            run_fn.body.push_back(std::move(mf));
        }

        run_fn.body.push_back(Stmt::Return{Expr::make_var("total")});
        consumer.functions.push_back(std::move(run_fn));
    }

    TelosVerifyOptions vopts;
    vopts.strict_dead_code = false;
    const auto ws = TelosVerifier::verify_workspace({mem_sync, consumer}, vopts);
    if (!ws.ok) {
        for (const auto& d : ws.diagnostics) {
            std::cerr << "v5 atomic/raii verify diag: " << d.code << " @ " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(ws.ok && ws.verified.has_value());
    if (!ws.verified.has_value()) {
        return;
    }

    const auto hints = TelosLlvmBackend::build_workspace_proof_hints(*ws.verified);
    const auto o_ms = tmp.dir / "mem_sync.o";
    const auto o_cons = tmp.dir / "consumer.o";
    const auto hdr_h = tmp.dir / "atomic_raii.h";
    const auto c_path = tmp.dir / "wrap_harness.c";
    const auto exe_path = tmp.dir / "wrap_harness";

    const auto lookup_imp = [&](const std::string& n) -> const ImportedSymbolTable* {
        const auto it = ws.verified->import_tables().find(n);
        return (it == ws.verified->import_tables().end()) ? nullptr : &it->second;
    };
    CHECK(TelosLlvmBackend::emit_module_object(
              *ws.verified->find_module("mem_sync"), lookup_imp("mem_sync"), &hints, o_ms.string(),
              CodegenOptions{.opt_level = OptLevel::O0})
              .ok);
    CHECK(TelosLlvmBackend::emit_module_object(
              *ws.verified->find_module("consumer"), lookup_imp("consumer"), &hints, o_cons.string(),
              CodegenOptions{.opt_level = OptLevel::O0})
              .ok);
    CHECK(write_text_file(hdr_h, TelosLlvmBackend::emit_workspace_c_header(*ws.verified)));

    const char* wrap_src =
        "#include \"atomic_raii.h\"\n"
        "#include <stddef.h>\n"
        "#include <stdint.h>\n"
        "#include <stdio.h>\n"
        "void* __real_malloc(size_t n);\n"
        "void __real_free(void* p);\n"
        "static void* g_live[64];\n"
        "static int g_live_cnt = 0;\n"
        "static int g_mallocs = 0;\n"
        "static int g_frees = 0;\n"
        "static int g_bad_frees = 0;\n"
        "void* __wrap_malloc(size_t n) {\n"
        "    void* p = __real_malloc(n);\n"
        "    if (p && g_live_cnt < 64) { g_live[g_live_cnt++] = p; }\n"
        "    ++g_mallocs;\n"
        "    return p;\n"
        "}\n"
        "void __wrap_free(void* p) {\n"
        "    if (!p) return;\n"
        "    int found = 0;\n"
        "    for (int i = 0; i < g_live_cnt; ++i) {\n"
        "        if (g_live[i] == p) {\n"
        "            g_live[i] = g_live[--g_live_cnt];\n"
        "            found = 1;\n"
        "            break;\n"
        "        }\n"
        "    }\n"
        "    if (!found) ++g_bad_frees;\n"
        "    ++g_frees;\n"
        "    __real_free(p);\n"
        "}\n"
        "int main(void) {\n"
        "    int64_t r = run_cross_atomic_raii();\n"
        "    if (r != 260) return 1;\n"
        "    if (g_mallocs < 2) return 2;\n"
        "    if (g_frees != g_mallocs) return 3;\n"
        "    if (g_live_cnt != 0) return 4;\n"
        "    if (g_bad_frees != 0) return 5;\n"
        "    printf(\"BALANCED %lld %d %d\\n\", (long long)r, g_mallocs, g_frees);\n"
        "    return 0;\n"
        "}\n";
    CHECK(write_text_file(c_path, wrap_src));

    const ProcResult cc_res = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-Werror", c_path.string(), o_ms.string(),
         o_cons.string(), "-Wl,--wrap=malloc", "-Wl,--wrap=free", "-pthread", "-o",
         exe_path.string()},
        true);
    if (cc_res.exit_code != 0) {
        std::cerr << "v5 atomic/raii cc stderr:\n" << cc_res.stderr_data << "\n";
    }
    CHECK(cc_res.spawned && cc_res.exit_code == 0);

    const ProcResult run_res = spawn_process({exe_path.string()}, false);
    CHECK(run_res.spawned && run_res.exit_code == 0);
    CHECK(run_res.stdout_data == "BALANCED 260 2 2\n");
}

// ============================================================================
// Test 20: Multi-Module Symbol Isolation, Private Mangling & Collision Fail-Closed
// ============================================================================

void test_v5_symbol_isolation_and_collision_fail_closed() {
    using namespace telos;

    TempDirGuard tmp("telos_v5_sym_isolation");

    auto make_ext_puts = []() {
        ExternFuncDecl ext;
        ext.id = "extern:puts";
        ext.c_name = "puts";
        ext.params = {ParamDecl{"s", TelosType{TypeKind::StrZ}}};
        ext.ret_type = TelosType{TypeKind::I32};
        ext.effects = EffectBits::Io | EffectBits::Ffi;
        return ext;
    };

    // Module A: extern puts, Private "helper", Public "helper" (same name!), Private "main", spawns thread
    TelosModule mod_a;
    mod_a.ir_version = 5;
    mod_a.module_name = "mod_a";
    mod_a.externs.push_back(make_ext_puts());
    {
        FuncDecl priv_h;
        priv_h.id = "fn:priv_helper";
        priv_h.name = "helper";
        priv_h.visibility = Visibility::Private;
        priv_h.visibility_explicit = true;
        priv_h.ret_type = TelosType{TypeKind::I32};
        priv_h.body.push_back(Stmt::Return{Expr::make_i32(10)});
        mod_a.functions.push_back(std::move(priv_h));

        FuncDecl priv_main;
        priv_main.id = "fn:priv_main";
        priv_main.name = "main";
        priv_main.visibility = Visibility::Private;
        priv_main.visibility_explicit = true;
        priv_main.ret_type = TelosType{TypeKind::I32};
        priv_main.body.push_back(Stmt::Return{Expr::make_i32(1)});
        mod_a.functions.push_back(std::move(priv_main));

        FuncDecl pub_h;
        pub_h.id = "fn:pub_helper";
        pub_h.name = "helper";
        pub_h.visibility = Visibility::Public;
        pub_h.visibility_explicit = true;
        pub_h.ret_type = TelosType{TypeKind::I32};
        pub_h.effects = EffectBits::Io | EffectBits::Ffi | EffectBits::Thread;
        pub_h.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
            Expr::make_spawn("fn:priv_helper", {})});
        pub_h.body.push_back(Stmt::Let{"r", TelosType{TypeKind::I32}, Expr::make_join("t")});
        pub_h.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:puts", {Expr::make_str_z("A")})});
        pub_h.body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Add, Expr::make_var("r"), Expr::make_call("fn:priv_main", {}))});
        mod_a.functions.push_back(std::move(pub_h));
    }

    // Module B: ALSO declares extern puts, Private "helper", spawns thread!
    TelosModule mod_b;
    mod_b.ir_version = 5;
    mod_b.module_name = "mod_b";
    mod_b.externs.push_back(make_ext_puts());
    {
        FuncDecl priv_h;
        priv_h.id = "fn:priv_helper";
        priv_h.name = "helper";
        priv_h.visibility = Visibility::Private;
        priv_h.visibility_explicit = true;
        priv_h.ret_type = TelosType{TypeKind::I32};
        priv_h.body.push_back(Stmt::Return{Expr::make_i32(31)});
        mod_b.functions.push_back(std::move(priv_h));

        FuncDecl pub_run;
        pub_run.id = "fn:run_b";
        pub_run.name = "run_b";
        pub_run.visibility = Visibility::Public;
        pub_run.visibility_explicit = true;
        pub_run.ret_type = TelosType{TypeKind::I32};
        pub_run.effects = EffectBits::Io | EffectBits::Ffi | EffectBits::Thread;
        pub_run.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
            Expr::make_spawn("fn:priv_helper", {})});
        pub_run.body.push_back(Stmt::Let{"r", TelosType{TypeKind::I32}, Expr::make_join("t")});
        pub_run.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:puts", {Expr::make_str_z("B")})});
        pub_run.body.push_back(Stmt::Return{Expr::make_var("r")});
        mod_b.functions.push_back(std::move(pub_run));
    }

    // Driver: imports mod_a & mod_b, defines export_c main
    TelosModule driver;
    driver.ir_version = 5;
    driver.module_name = "driver";
    driver.imports.push_back(ImportDecl{"mod_a", "", {}});
    driver.imports.push_back(ImportDecl{"mod_b", "", {}});
    {
        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.visibility = Visibility::Public;
        main_fn.visibility_explicit = true;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.effects = EffectBits::Io | EffectBits::Ffi | EffectBits::Thread;
        main_fn.body.push_back(Stmt::Let{
            "s", TelosType{TypeKind::I32},
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_call("mod_a::fn:pub_helper", {}),
                Expr::make_call("mod_b::fn:run_b", {}))});
        Stmt::If chk;
        chk.cond = Expr::make_binary(BinaryOp::Eq, Expr::make_var("s"), Expr::make_i32(42));
        chk.then_body.push_back(Stmt::Return{Expr::make_i32(0)});
        chk.else_body.push_back(Stmt::Return{Expr::make_i32(1)});
        main_fn.body.push_back(std::move(chk));
        driver.functions.push_back(std::move(main_fn));
    }

    TelosVerifyOptions vopts;
    vopts.strict_dead_code = false;
    const auto ws = TelosVerifier::verify_workspace({mod_a, mod_b, driver}, vopts);
    if (!ws.ok) {
        for (const auto& d : ws.diagnostics) {
            std::cerr << "v5 sym iso verify diag: " << d.code << " @ " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(ws.ok && ws.verified.has_value());
    if (ws.verified.has_value()) {
        const auto hints = TelosLlvmBackend::build_workspace_proof_hints(*ws.verified);
        std::vector<std::string> objs;
        for (const auto& vm : ws.verified->ordered_modules()) {
            const auto obj_path = tmp.dir / (vm.module().module_name + ".o");
            const auto it = ws.verified->import_tables().find(vm.module().module_name);
            const ImportedSymbolTable* imp =
                (it == ws.verified->import_tables().end()) ? nullptr : &it->second;
            const CodegenResult cr = TelosLlvmBackend::emit_module_object(
                vm, imp, &hints, obj_path.string(), CodegenOptions{.opt_level = OptLevel::O2});
            if (!cr.ok) {
                std::cerr << "v5 sym iso emit(" << vm.module().module_name << ") error: "
                          << cr.error << "\n";
            }
            CHECK(cr.ok);
            objs.push_back(obj_path.string());
        }
        const auto exe = tmp.dir / "sym_iso_app";
        CHECK(TelosLlvmBackend::link_objects_to_executable(objs, exe.string()).ok);
        const ProcResult r = spawn_process({exe.string()}, false);
        CHECK(r.spawned && r.exit_code == 0);
        CHECK(r.stdout_data == "A\nB\n");
    }

    // Fail-closed test: two Public functions with distinct IDs sharing the same name "dup"
    TelosModule dup_mod;
    dup_mod.ir_version = 5;
    dup_mod.module_name = "dup_mod";
    {
        FuncDecl f1;
        f1.id = "fn:dup_one";
        f1.name = "dup";
        f1.visibility = Visibility::Public;
        f1.visibility_explicit = true;
        f1.ret_type = TelosType{TypeKind::I32};
        f1.body.push_back(Stmt::Return{Expr::make_i32(1)});
        dup_mod.functions.push_back(std::move(f1));

        FuncDecl f2;
        f2.id = "fn:dup_two";
        f2.name = "dup";
        f2.visibility = Visibility::Public;
        f2.visibility_explicit = true;
        f2.ret_type = TelosType{TypeKind::I32};
        f2.body.push_back(Stmt::Return{Expr::make_i32(2)});
        dup_mod.functions.push_back(std::move(f2));
    }
    const auto dup_ver = TelosVerifier::verify(dup_mod, vopts);
    CHECK(dup_ver.ok && dup_ver.verified.has_value());
    if (dup_ver.verified.has_value()) {
        const CodegenResult col = TelosLlvmBackend::emit_module_ir(
            *dup_ver.verified, nullptr, nullptr, CodegenOptions{.opt_level = OptLevel::O0});
        CHECK(!col.ok);
        CHECK(col.error.find("collision") != std::string::npos);
    }
}

void test_v5_byte_primitives_bitcast_subslice_slice_copy_jit_and_aot() {
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 5;
    mod.module_name = "v5_byte_ops";

    // 1. f64 -> u64 bitcast
    {
        FuncDecl fn;
        fn.id = "fn:f64_to_bits";
        fn.name = "f64_to_bits";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::F64}}};
        fn.ret_type = TelosType{TypeKind::U64};
        fn.body.push_back(Stmt::Return{
            Expr::make_bitcast(TelosType{TypeKind::U64}, Expr::make_var("x"))});
        mod.functions.push_back(std::move(fn));
    }
    // 2. u64 -> f64 bitcast
    {
        FuncDecl fn;
        fn.id = "fn:bits_to_f64";
        fn.name = "bits_to_f64";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"b", TelosType{TypeKind::U64}}};
        fn.ret_type = TelosType{TypeKind::F64};
        fn.body.push_back(Stmt::Return{
            Expr::make_bitcast(TelosType{TypeKind::F64}, Expr::make_var("b"))});
        mod.functions.push_back(std::move(fn));
    }
    // 3. f32 -> u32 bitcast
    {
        FuncDecl fn;
        fn.id = "fn:f32_to_bits";
        fn.name = "f32_to_bits";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::F32}}};
        fn.ret_type = TelosType{TypeKind::U32};
        fn.body.push_back(Stmt::Return{
            Expr::make_bitcast(TelosType{TypeKind::U32}, Expr::make_var("x"))});
        mod.functions.push_back(std::move(fn));
    }
    // 4. u32 -> f32 bitcast
    {
        FuncDecl fn;
        fn.id = "fn:bits_to_f32";
        fn.name = "bits_to_f32";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"b", TelosType{TypeKind::U32}}};
        fn.ret_type = TelosType{TypeKind::F32};
        fn.body.push_back(Stmt::Return{
            Expr::make_bitcast(TelosType{TypeKind::F32}, Expr::make_var("b"))});
        mod.functions.push_back(std::move(fn));
    }
    // 5. Helper sum_bytes(s: slice<u8>) -> i64 (called with subslice!)
    {
        FuncDecl fn;
        fn.id = "fn:sum_bytes";
        fn.name = "sum_bytes";
        fn.visibility = Visibility::Public;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::U8})}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(1024)));
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"n", TelosType{TypeKind::I64},
                                    Expr::make_slice_len(Expr::make_var("s"))});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            {
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("i"), Expr::make_i64(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("n")),
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("acc"), Expr::make_i64(0)),
                Expr::make_binary(
                    BinaryOp::Lte, Expr::make_var("acc"),
                    Expr::make_binary(BinaryOp::Mul, Expr::make_var("i"), Expr::make_i64(255))),
            },
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
            {
                Stmt::Assign{
                    "acc",
                    Expr::make_binary(
                        BinaryOp::Add, Expr::make_var("acc"),
                        Expr::make_cast(
                            TelosType{TypeKind::I64},
                            Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i"))))},
                Stmt::Assign{
                    "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))},
            }));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));
    }
    // 6. subslice_sum(s: slice<u8>, start: i64, len: i64) -> i64
    {
        FuncDecl fn;
        fn.id = "fn:subslice_sum";
        fn.name = "subslice_sum";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.params = {
            ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::U8})},
            ParamDecl{"start", TelosType{TypeKind::I64}},
            ParamDecl{"len", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("start"), Expr::make_i64(0)));
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("len"), Expr::make_i64(0)));
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("len"), Expr::make_i64(1024)));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_var("len"), Expr::make_slice_len(Expr::make_var("s"))));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_var("start"),
            Expr::make_binary(BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("s")),
                              Expr::make_var("len"))));
        fn.body.push_back(Stmt::Return{Expr::make_call(
            "fn:sum_bytes",
            {Expr::make_subslice(Expr::make_var("s"), Expr::make_var("start"),
                                 Expr::make_var("len"))})});
        mod.functions.push_back(std::move(fn));
    }
    // 7. copy_from_slice(dst: mut_slice<u8>, dst_ofs: i64, src: slice<u8>, src_ofs: i64, len: i64) -> void (memcpy)
    {
        FuncDecl fn;
        fn.id = "fn:copy_from_slice";
        fn.name = "copy_from_slice";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::ReadMem | EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"dst", TelosType::make_mut_slice(TelosType{TypeKind::U8})},
            ParamDecl{"dst_ofs", TelosType{TypeKind::I64}},
            ParamDecl{"src", TelosType::make_slice(TelosType{TypeKind::U8})},
            ParamDecl{"src_ofs", TelosType{TypeKind::I64}},
            ParamDecl{"len", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::Void};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("len"), Expr::make_i64(0)));
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("dst_ofs"), Expr::make_i64(0)));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_var("len"), Expr::make_slice_len(Expr::make_var("dst"))));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_var("dst_ofs"),
            Expr::make_binary(BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("dst")),
                              Expr::make_var("len"))));
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("src_ofs"), Expr::make_i64(0)));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_var("len"), Expr::make_slice_len(Expr::make_var("src"))));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_var("src_ofs"),
            Expr::make_binary(BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("src")),
                              Expr::make_var("len"))));
        fn.body.push_back(Stmt::make_slice_copy(
            Expr::make_var("dst"), Expr::make_var("dst_ofs"),
            Expr::make_var("src"), Expr::make_var("src_ofs"), Expr::make_var("len")));
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));
    }
    // 8. shift_in_place(buf: mut_slice<u8>, dst_ofs: i64, src_ofs: i64, len: i64) -> void (memmove!)
    {
        FuncDecl fn;
        fn.id = "fn:shift_in_place";
        fn.name = "shift_in_place";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::ReadMem | EffectBits::WriteMem;
        fn.params = {
            ParamDecl{"buf", TelosType::make_mut_slice(TelosType{TypeKind::U8})},
            ParamDecl{"dst_ofs", TelosType{TypeKind::I64}},
            ParamDecl{"src_ofs", TelosType{TypeKind::I64}},
            ParamDecl{"len", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::Void};
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("len"), Expr::make_i64(0)));
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("dst_ofs"), Expr::make_i64(0)));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_var("len"), Expr::make_slice_len(Expr::make_var("buf"))));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_var("dst_ofs"),
            Expr::make_binary(BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("buf")),
                              Expr::make_var("len"))));
        fn.requires_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("src_ofs"), Expr::make_i64(0)));
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Lte, Expr::make_var("src_ofs"),
            Expr::make_binary(BinaryOp::Sub, Expr::make_slice_len(Expr::make_var("buf")),
                              Expr::make_var("len"))));
        fn.body.push_back(Stmt::make_slice_copy(
            Expr::make_var("buf"), Expr::make_var("dst_ofs"),
            Expr::make_var("buf"), Expr::make_var("src_ofs"), Expr::make_var("len")));
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));
    }
    // 9. JIT test driver function checking bitcast edge cases (including -0.0 and custom NaN!)
    {
        FuncDecl fn;
        fn.id = "fn:jit_bitcast_check";
        fn.name = "jit_bitcast_check";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.ret_type = TelosType{TypeKind::I32};
        // -0.0 f64 -> u64 == 0x8000000000000000u64 -> f64 -> u64
        fn.body.push_back(Stmt::Let{
            "nz64", TelosType{TypeKind::U64},
            Expr::make_call("fn:f64_to_bits",
                            {Expr::make_call("fn:bits_to_f64",
                                             {Expr::make_u64(0x8000000000000000ULL)})})});
        // Custom-payload qNaN f64 -> u64 == 0x7ff8000000001234u64
        fn.body.push_back(Stmt::Let{
            "nan64", TelosType{TypeKind::U64},
            Expr::make_call("fn:f64_to_bits",
                            {Expr::make_call("fn:bits_to_f64",
                                             {Expr::make_u64(0x7ff8000000001234ULL)})})});
        // Custom-payload qNaN f32 -> u32 == 0x7fc01234u32
        fn.body.push_back(Stmt::Let{
            "nan32", TelosType{TypeKind::U32},
            Expr::make_call("fn:f32_to_bits",
                            {Expr::make_call("fn:bits_to_f32",
                                             {Expr::make_u32(0x7fc01234U)})})});
        fn.body.push_back(Stmt::If{
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("nz64"),
                                  Expr::make_u64(0x8000000000000000ULL)),
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(BinaryOp::Eq, Expr::make_var("nan64"),
                                      Expr::make_u64(0x7ff8000000001234ULL)),
                    Expr::make_binary(BinaryOp::Eq, Expr::make_var("nan32"),
                                      Expr::make_u32(0x7fc01234U)))),
            {Stmt::Return{Expr::make_i32(0)}},
            {Stmt::Return{Expr::make_i32(1)}},
        });
        mod.functions.push_back(std::move(fn));
    }

    const auto ver = TelosVerifier::verify(mod);
    CHECK(ver.ok && ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    // Check emitted LLVM IR contains bitcast, llvm.memcpy, and llvm.memmove
    const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
        *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
    CHECK(ir_o0.ok);
    CHECK(ir_o0.llvm_ir.find("bitcast double") != std::string::npos);
    CHECK(ir_o0.llvm_ir.find("bitcast i64") != std::string::npos);
    CHECK(ir_o0.llvm_ir.find("bitcast float") != std::string::npos);
    CHECK(ir_o0.llvm_ir.find("bitcast i32") != std::string::npos);
    CHECK(ir_o0.llvm_ir.find("llvm.memcpy.p0.p0.i64") != std::string::npos);
    CHECK(ir_o0.llvm_ir.find("llvm.memmove.p0.p0.i64") != std::string::npos);

    // ORC JIT execution check
    const JitRunResult jres = TelosLlvmBackend::run_jit(
        *ver.verified, "jit_bitcast_check", CodegenOptions{.opt_level = OptLevel::O2});
    CHECK(jres.ok);
    CHECK(jres.exit_value == 0);

    // AOT C-ABI ELF + C harness execution testing bitcast, subslice, memcpy, memmove (fwd & bwd) & nullptr len=0!
    TempDirGuard tmp("telos_v5_byte_ops_aot");
    const auto hdr_path = tmp.dir / "v5_byte_ops.h";
    const auto obj_path = tmp.dir / "v5_byte_ops.o";
    const auto harness_c = tmp.dir / "harness.c";
    const auto harness_o = tmp.dir / "harness.o";
    const auto exe_path = tmp.dir / "v5_byte_ops_exe";

    const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
    CHECK(write_text_file(hdr_path, hdr));
    CHECK(TelosLlvmBackend::emit_object(
              *ver.verified, obj_path.string(), CodegenOptions{.opt_level = OptLevel::O2})
              .ok);

    const char* c_src =
        "#include \"v5_byte_ops.h\"\n"
        "#include <inttypes.h>\n"
        "#include <stdint.h>\n"
        "#include <stdio.h>\n"
        "#include <string.h>\n"
        "static uint64_t f64_raw(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }\n"
        "static double u64_raw(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }\n"
        "static uint32_t f32_raw(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }\n"
        "static float u32_raw(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }\n"
        "int main(void) {\n"
        "    // 1. IEEE-754 bitcast f64 <-> u64 (-0.0, +0.0, pi, +Inf, -Inf, custom NaN)\n"
        "    const uint64_t u64s[6] = {\n"
        "        0x8000000000000000ULL, 0x0000000000000000ULL, 0x400921fb54442d18ULL,\n"
        "        0x7ff0000000000000ULL, 0xfff0000000000000ULL, 0x7ff8000000001234ULL\n"
        "    };\n"
        "    for (int i = 0; i < 6; ++i) {\n"
        "        double d = bits_to_f64(u64s[i]);\n"
        "        if (f64_raw(d) != u64s[i]) return 10 + i;\n"
        "        if (f64_to_bits(u64_raw(u64s[i])) != u64s[i]) return 20 + i;\n"
        "    }\n"
        "    // 2. IEEE-754 bitcast f32 <-> u32 (-0.0f, +0.0f, pi, +Inf, -Inf, custom NaN)\n"
        "    const uint32_t u32s[6] = {\n"
        "        0x80000000U, 0x00000000U, 0x40490fdbU,\n"
        "        0x7f800000U, 0xff800000U, 0x7fc01234U\n"
        "    };\n"
        "    for (int i = 0; i < 6; ++i) {\n"
        "        float f = bits_to_f32(u32s[i]);\n"
        "        if (f32_raw(f) != u32s[i]) return 30 + i;\n"
        "        if (f32_to_bits(u32_raw(u32s[i])) != u32s[i]) return 40 + i;\n"
        "    }\n"
        "    // 3. subslice exact bytes + empty nullptr safety\n"
        "    const uint8_t data[8] = {10, 20, 30, 40, 50, 60, 70, 80};\n"
        "    telos_slice_u8 sdata = {data, 8};\n"
        "    if (subslice_sum(sdata, 2, 4) != 30 + 40 + 50 + 60) return 50;\n"
        "    telos_slice_u8 snull = {NULL, 0};\n"
        "    if (subslice_sum(snull, 0, 0) != 0) return 51;\n"
        "    // 4. slice_copy non-overlapping memcpy\n"
        "    uint8_t dst[12] = {0};\n"
        "    telos_mut_slice_u8 mdst = {dst, 12};\n"
        "    copy_from_slice(mdst, 2, sdata, 1, 5);\n"
        "    const uint8_t exp_mc[12] = {0, 0, 20, 30, 40, 50, 60, 0, 0, 0, 0, 0};\n"
        "    if (memcmp(dst, exp_mc, 12) != 0) return 60;\n"
        "    // 5. slice_copy overlapping memmove: forward shift (dst_ofs > src_ofs)\n"
        "    uint8_t ov[10] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10};\n"
        "    telos_mut_slice_u8 mov = {ov, 10};\n"
        "    shift_in_place(mov, 3, 1, 6); // copy {2,3,4,5,6,7} -> ofs 3..8\n"
        "    const uint8_t exp_fwd[10] = {1, 2, 3, 2, 3, 4, 5, 6, 7, 10};\n"
        "    if (memcmp(ov, exp_fwd, 10) != 0) return 70;\n"
        "    // 6. slice_copy overlapping memmove: backward shift (dst_ofs < src_ofs)\n"
        "    uint8_t ov2[10] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10};\n"
        "    telos_mut_slice_u8 mov2 = {ov2, 10};\n"
        "    shift_in_place(mov2, 1, 4, 5); // copy {5,6,7,8,9} -> ofs 1..5\n"
        "    const uint8_t exp_bwd[10] = {1, 5, 6, 7, 8, 9, 7, 8, 9, 10};\n"
        "    if (memcmp(ov2, exp_bwd, 10) != 0) return 71;\n"
        "    // 7. slice_copy len == 0 with nullptr safety\n"
        "    telos_mut_slice_u8 mnull = {NULL, 0};\n"
        "    copy_from_slice(mnull, 0, snull, 0, 0);\n"
        "    shift_in_place(mnull, 0, 0, 0);\n"
        "    puts(\"BYTE_OPS_AOT_OK\");\n"
        "    return 0;\n"
        "}\n";
    CHECK(write_text_file(harness_c, c_src));

    const ProcResult cc = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-O2", "-c", harness_c.string(),
         "-I", tmp.dir.string(), "-o", harness_o.string()},
        true);
    CHECK(cc.spawned && cc.exit_code == 0);
    const ProcResult ld = spawn_process(
        {"cc", obj_path.string(), harness_o.string(), "-o", exe_path.string()}, true);
    CHECK(ld.spawned && ld.exit_code == 0);
    const ProcResult run = spawn_process({exe_path.string()}, false);
    CHECK(run.spawned && run.exit_code == 0);
    CHECK(run.stdout_data == "BYTE_OPS_AOT_OK\n");
}

void test_v6_monomorphized_generics_z3_jit_and_aot() {
    using namespace telos;
    // 1. Single-module Z3 verification + ORC JIT + AOT C-ABI of:
    //    - clamp_t<i32> & clamp_t<i64> with Z3-proved requires/ensures
    //    - Pair<i64, u32> & swap_pair<i64, u32>
    //    - safe_div_t<T>(a: T, b: T) -> Result<T, i32> (generic Result-returning function!)
    const std::string src = R"sexpr(
(module "generics_llvm"
  (struct "Pair" (vis public) (type_params T U)
    (field first (type_param T))
    (field second (type_param U)))

  (fn "fn:clamp_t" (name "clamp_t") (export_c false) (vis public) (type_params T)
    (params (x (type_param T)) (lo (type_param T)) (hi (type_param T)))
    (ret (type_param T)) (effects pure)
    (requires (lte (var lo) (var hi)))
    (ensures (gte (var result) (var lo)) (lte (var result) (var hi)))
    (body
      (if (lt (var x) (var lo))
        (then (ret (var lo)))
        (else
          (if (gt (var x) (var hi))
            (then (ret (var hi)))
            (else (ret (var x))))))))

  (fn "fn:swap_pair" (name "swap_pair") (export_c false) (vis public) (type_params T U)
    (params (p (type_app Pair (type_param T) (type_param U))))
    (ret (type_app Pair (type_param U) (type_param T))) (effects pure)
    (ensures
      (eq (field (var result) first) (field (var p) second))
      (eq (field (var result) second) (field (var p) first)))
    (body
      (ret (struct_init "Pair" (type_args (type_param U) (type_param T))
             (field (var p) second) (field (var p) first)))))

  (fn "fn:safe_div_t" (name "safe_div_t") (export_c false) (vis public) (type_params T)
    (params (a (type_param T)) (b (type_param T)))
    (ret (result (type_param T) i32)) (effects pure)
    (body
      (if (or (eq (var b) (cast (type_param T) (i32 0)))
              (eq (var b) (cast (type_param T) (i32 -1))))
        (then (ret (err (type_param T) i32 (i32 -1))))
        (else (ret (ok (type_param T) i32 (div (var a) (var b))))))))

  (fn "fn:clamp_i32" (name "clamp_i32") (export_c true) (vis public)
    (params (x i32) (lo i32) (hi i32)) (ret i32) (effects pure)
    (requires (lte (var lo) (var hi)))
    (ensures (gte (var result) (var lo)) (lte (var result) (var hi)))
    (body
      (ret (call "fn:clamp_t" (type_args i32) (var x) (var lo) (var hi)))))

  (fn "fn:clamp_i64" (name "clamp_i64") (export_c true) (vis public)
    (params (x i64) (lo i64) (hi i64)) (ret i64) (effects pure)
    (requires (lte (var lo) (var hi)))
    (ensures (gte (var result) (var lo)) (lte (var result) (var hi)))
    (body
      (ret (call "fn:clamp_t" (type_args i64) (var x) (var lo) (var hi)))))

  (fn "fn:pair_sum_swapped" (name "pair_sum_swapped") (export_c true) (vis public)
    (params (a i64) (b u32)) (ret i64) (effects pure)
    (requires (gte (var a) (i64 -1000000)) (lte (var a) (i64 1000000)))
    (ensures (eq (var result) (add (var a) (cast i64 (var b)))))
    (body
      (let p (type_app Pair i64 u32) (struct_init "Pair" (type_args i64 u32) (var a) (var b)))
      (let sp (type_app Pair u32 i64) (call "fn:swap_pair" (type_args i64 u32) (var p)))
      (ret (add (field (var sp) second) (cast i64 (field (var sp) first))))))

  (fn "fn:div_or_zero_i64" (name "div_or_zero_i64") (export_c true) (vis public)
    (params (a i64) (b i64)) (ret i64) (effects pure)
    (requires (gte (var a) (i64 -1000000)) (lte (var a) (i64 1000000)))
    (body
      (let r (result i64 i32) (call "fn:safe_div_t" (type_args i64) (var a) (var b)))
      (match (var r)
        (arm "Ok" v (ret (var v)))
        (arm "Err" e (ret (cast i64 (var e)))))))

  (fn "fn:run_all" (name "run_all") (export_c true) (vis public) (params) (ret i64) (effects pure)
    (body
      (let a i32 (call "fn:clamp_i32" (i32 50) (i32 0) (i32 30)))
      (let b i64 (call "fn:clamp_i64" (i64 -10) (i64 5) (i64 100)))
      (let c i64 (call "fn:pair_sum_swapped" (i64 20) (u32 7)))
      (let d i64 (call "fn:div_or_zero_i64" (i64 100) (i64 5)))
      (let e i64 (call "fn:div_or_zero_i64" (i64 100) (i64 0)))
      (ret (add (add (cast i64 (var a)) (var b)) (add (var c) (add (var d) (var e))))))))
)sexpr";

    const auto dec = decode_sexpr(src);
    CHECK(dec.ok);
    if (!dec.ok) return;

    TelosVerifyOptions vopts;
    vopts.verify_contracts = true;
    vopts.strict_overflow_checks = true;
    vopts.strict_dead_code = true;
    const auto ver = TelosVerifier::verify(dec.value, vopts);
    if (!ver.ok) {
        for (const auto& d : ver.diagnostics) {
            std::cerr << "v6_generics verify diag: " << d.code << " @ " << d.json_path
                      << ": " << d.message << "\n";
        }
    }
    CHECK(ver.ok && ver.verified.has_value());
    CHECK(ver.report.vc_checks_passed >= 6);
    CHECK(ver.report.vc_checks_failed == 0);
    if (!ver.verified.has_value()) return;

    // ORC JIT execution: 30 + 5 + 27 + 20 + (-1) = 81
    const auto jit = TelosLlvmBackend::run_jit(*ver.verified, "run_all");
    CHECK(jit.ok);
    CHECK(jit.exit_value == 81);

    // Negative Z3 test: contract violation in ONE instantiation (`clamp_t<i64>` called with lo > hi!)
    {
        TelosModule bad = dec.value;
        // Replace clamp_i64 body with an invalid call where lo (50) > hi (10)
        for (auto& fn : bad.functions) {
            if (fn.id == "fn:clamp_i64") {
                fn.requires_exprs.clear();
                fn.ensures_exprs.clear();
                fn.body = {
                    Stmt::Return{Expr::make_call(
                        "fn:clamp_t",
                        {Expr::make_var("x"), Expr::make_i64(50), Expr::make_i64(10)},
                        {TelosType{TypeKind::I64}})},
                };
            }
        }
        const auto bad_ver = TelosVerifier::verify(bad, vopts);
        CHECK(!bad_ver.ok);
        CHECK(bad_ver.report.vc_checks_failed > 0);
    }

    // AOT C-ABI compilation & C11 harness execution
    TempDirGuard tmp("telos_v6_generics_aot");
    const auto obj_path = tmp.dir / "generics.o";
    const auto hdr_path = tmp.dir / "generics.h";
    const auto c_path = tmp.dir / "harness.c";
    const auto c_obj = tmp.dir / "harness.o";
    const auto exe_path = tmp.dir / "harness";

    CodegenOptions cg_opts;
    cg_opts.opt_level = OptLevel::O2;
    const auto obj_res = TelosLlvmBackend::emit_object(*ver.verified, obj_path.string(), cg_opts);
    CHECK(obj_res.ok);
    const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
    CHECK(hdr.find("int32_t clamp_i32(int32_t x, int32_t lo, int32_t hi);") != std::string::npos);
    CHECK(hdr.find("int64_t clamp_i64(int64_t x, int64_t lo, int64_t hi);") != std::string::npos);
    CHECK(hdr.find("int64_t pair_sum_swapped(int64_t a, uint32_t b);") != std::string::npos);
    CHECK(hdr.find("int64_t div_or_zero_i64(int64_t a, int64_t b);") != std::string::npos);
    CHECK(write_text_file(hdr_path, hdr));

    const char* c_src =
        "#include \"generics.h\"\n"
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "    if (clamp_i32(-5, 0, 10) != 0) return 1;\n"
        "    if (clamp_i32(42, 0, 10) != 10) return 2;\n"
        "    if (clamp_i32(7, 0, 10) != 7) return 3;\n"
        "    if (clamp_i64(5000000000LL, 100LL, 1000000000LL) != 1000000000LL) return 4;\n"
        "    if (pair_sum_swapped(100, 23) != 123) return 5;\n"
        "    if (div_or_zero_i64(84, 2) != 42) return 6;\n"
        "    if (div_or_zero_i64(84, 0) != -1) return 7;\n"
        "    puts(\"GENERICS_AOT_OK\");\n"
        "    return 0;\n"
        "}\n";
    CHECK(write_text_file(c_path, c_src));
    const ProcResult cc = spawn_process(
        {"cc", "-std=c11", "-Wall", "-Wextra", "-O2", "-c", c_path.string(),
         "-I", tmp.dir.string(), "-o", c_obj.string()},
        true);
    CHECK(cc.spawned && cc.exit_code == 0);
    const ProcResult ld = spawn_process(
        {"cc", obj_path.string(), c_obj.string(), "-o", exe_path.string()}, true);
    CHECK(ld.spawned && ld.exit_code == 0);
    const ProcResult run = spawn_process({exe_path.string()}, false);
    CHECK(run.spawned && run.exit_code == 0);
    CHECK(run.stdout_data == "GENERICS_AOT_OK\n");

    // 2. Cross-module workspace generics: `lib` exports generic Pair<T, U> & clamp_t<T>,
    //    `app` imports `lib` and instantiates lib::Pair<i64, u32> & lib::fn:clamp_t<i64> -> Z3 + ORC JIT!
    {
        const auto lib_dec = decode_sexpr(R"sexpr(
(module "lib"
  (struct "Pair" (vis public) (type_params T U)
    (field first (type_param T))
    (field second (type_param U)))
  (fn "fn:clamp_t" (name "clamp_t") (export_c false) (vis public) (type_params T)
    (params (x (type_param T)) (lo (type_param T)) (hi (type_param T)))
    (ret (type_param T)) (effects pure)
    (requires (lte (var lo) (var hi)))
    (ensures (gte (var result) (var lo)) (lte (var result) (var hi)))
    (body
      (if (lt (var x) (var lo))
        (then (ret (var lo)))
        (else
          (if (gt (var x) (var hi))
            (then (ret (var hi)))
            (else (ret (var x)))))))))
)sexpr");
        const auto app_dec = decode_sexpr(R"sexpr(
(module "app"
  (import "lib")
  (fn "fn:run_all" (name "run_all") (export_c true) (vis public) (params) (ret i64) (effects pure)
    (body
      (let p (type_app lib::Pair i64 u32)
        (struct_init "lib::Pair" (type_args i64 u32) (i64 250) (u32 12)))
      (let c i64 (call "lib::fn:clamp_t" (type_args i64) (field (var p) first) (i64 0) (i64 100)))
      (ret (add (var c) (cast i64 (field (var p) second)))))))
)sexpr");
        CHECK(lib_dec.ok && app_dec.ok);
        const auto ws_ver = TelosVerifier::verify_workspace({lib_dec.value, app_dec.value}, vopts);
        if (!ws_ver.ok) {
            for (const auto& d : ws_ver.diagnostics) {
                std::cerr << "v6_ws_generics diag: " << d.code << " @ " << d.json_path
                          << ": " << d.message << "\n";
            }
        }
        CHECK(ws_ver.ok && ws_ver.verified.has_value());
        if (ws_ver.verified.has_value()) {
            const auto ws_jit =
                TelosLlvmBackend::run_workspace_jit(*ws_ver.verified, "app", "run_all");
            CHECK(ws_jit.ok);
            CHECK(ws_jit.exit_value == 112);  // clamp(250, 0, 100) + 12 = 112
        }
    }
}

// M6 review regressions: owner-scoped generic resolution, canonical specialization identities,
// private generic helpers and injective names — all JIT-verified end to end.
void test_v6_review_owner_scoped_generics_jit() {
    using namespace telos;
    const auto has_code = [](const std::vector<dendron::synth::RepairDiagnostic>& diags,
                             std::string_view code) {
        for (const auto& d : diags) {
            if (d.code == code) return true;
        }
        return false;
    };
    const auto dump = [](const std::vector<dendron::synth::RepairDiagnostic>& diags, const char* tag) {
        for (const auto& d : diags) {
            std::cerr << tag << " diag: " << d.code << " @ " << d.json_path << ": " << d.message << "\n";
        }
    };
    TelosVerifyOptions vopts;
    vopts.verify_contracts = false;
    vopts.strict_overflow_checks = false;
    vopts.strict_dead_code = false;

    // 1. B's public generic calling B's helper must call B's helper (JIT: 1), never A's (2);
    //    a PRIVATE helper fails closed with GenericBodyReferencesPrivateSymbol.
    const auto make_lib = [](const char* helper_vis) {
        return decode_sexpr(std::string(R"sexpr((module "lib"
  (fn "fn:helper" (name "helper") (export_c false) (vis )sexpr") + helper_vis + R"sexpr() (params) (ret i64) (effects pure)
    (body (ret (i64 1))))
  (fn "fn:f" (name "f") (export_c false) (vis public) (type_params T) (params (x (type_param T)))
    (ret i64) (effects pure) (body (ret (call "fn:helper")))))
)sexpr");
    };
    const auto app1 = decode_sexpr(R"sexpr((module "app"
  (import "lib")
  (fn "fn:helper" (name "helper") (export_c false) (vis private) (params) (ret i64) (effects pure)
    (body (ret (i64 2))))
  (fn "fn:run_all" (name "run_all") (export_c true) (vis public) (params) (ret i64) (effects pure)
    (body (ret (add (mul (call "lib::fn:f" (type_args i64) (i64 0)) (i64 10)) (call "fn:helper"))))))
)sexpr");
    {
        const auto lib_priv = make_lib("private");
        CHECK(lib_priv.ok && app1.ok);
        const auto ws = TelosVerifier::verify_workspace({lib_priv.value, app1.value}, vopts);
        CHECK(!ws.ok);
        CHECK(has_code(ws.diagnostics, "GenericBodyReferencesPrivateSymbol"));
    }
    {
        const auto lib_pub = make_lib("public");
        CHECK(lib_pub.ok);
        const auto ws = TelosVerifier::verify_workspace({lib_pub.value, app1.value}, vopts);
        if (!ws.ok) dump(ws.diagnostics, "review_owner_helper");
        CHECK(ws.ok && ws.verified.has_value());
        if (ws.verified.has_value()) {
            const auto jit = TelosLlvmBackend::run_workspace_jit(*ws.verified, "app", "run_all");
            CHECK(jit.ok);
            CHECK(jit.exit_value == 12);  // lib helper (1) * 10 + app helper (2)
        }
    }

    // 2. Canonical type identities: lib::Pair<lib::Point> reuses lib's specialization and
    //    interoperates with lib's non-generic `use_pair(Pair<Point>)`; lib::Pair<app::Point> is distinct.
    {
        const auto lib = decode_sexpr(R"sexpr((module "lib"
  (struct "Point" (vis public) (field x i64))
  (struct "Pair" (vis public) (type_params T) (field a (type_param T)) (field b (type_param T)))
  (fn "fn:use_pair" (name "use_pair") (export_c false) (vis public)
    (params (p (type_app Pair (struct "Point")))) (ret i64) (effects pure)
    (body (ret (add (field (field (var p) a) x) (field (field (var p) b) x))))))
)sexpr");
        const auto app = decode_sexpr(R"sexpr((module "app"
  (import "lib")
  (struct "Point" (vis public) (field x i64))
  (fn "fn:run_all" (name "run_all") (export_c true) (vis public) (params) (ret i64) (effects pure)
    (body
      (let mine (type_app lib::Pair (struct "Point"))
        (struct_init "lib::Pair" (type_args (struct "Point"))
          (struct_init "Point" (i64 100)) (struct_init "Point" (i64 200))))
      (let theirs (type_app lib::Pair (struct "lib::Point"))
        (struct_init "lib::Pair" (type_args (struct "lib::Point"))
          (struct_init "lib::Point" (i64 3)) (struct_init "lib::Point" (i64 4))))
      (ret (add (field (field (var mine) b) x) (call "lib::fn:use_pair" (var theirs)))))))
)sexpr");
        CHECK(lib.ok && app.ok);
        const auto ws = TelosVerifier::verify_workspace({lib.value, app.value}, vopts);
        if (!ws.ok) dump(ws.diagnostics, "review_canonical_reuse");
        CHECK(ws.ok && ws.verified.has_value());
        if (ws.verified.has_value()) {
            const auto jit = TelosLlvmBackend::run_workspace_jit(*ws.verified, "app", "run_all");
            CHECK(jit.ok);
            CHECK(jit.exit_value == 207);  // 200 + (3 + 4)
        }

        // Passing lib::Pair<app::Point> to use_pair(Pair<lib::Point>) fails closed (distinct types).
        TelosModule bad_app = app.value;
        auto& ret = std::get<Stmt::Return>(bad_app.functions[0].body[2].node);
        ret.value = Expr::make_call("lib::fn:use_pair", {Expr::make_var("mine")});
        const auto ws_bad = TelosVerifier::verify_workspace({lib.value, bad_app}, vopts);
        CHECK(!ws_bad.ok);
        CHECK(has_code(ws_bad.diagnostics, "TypeMismatch"));
    }

    // 6. Public generic -> PRIVATE generic helper in the same owner, instantiated cross-module.
    {
        const auto lib = decode_sexpr(R"sexpr((module "lib"
  (fn "fn:dbl" (name "dbl") (export_c false) (vis private) (type_params T) (params (x (type_param T)))
    (ret (type_param T)) (effects pure) (body (ret (add (var x) (var x)))))
  (fn "fn:f" (name "f") (export_c false) (vis public) (type_params T) (params (x (type_param T)))
    (ret (type_param T)) (effects pure) (body (ret (call "fn:dbl" (type_args (type_param T)) (var x))))))
)sexpr");
        const auto app = decode_sexpr(R"sexpr((module "app"
  (import "lib")
  (fn "fn:run_all" (name "run_all") (export_c true) (vis public) (params) (ret i64) (effects pure)
    (body (ret (call "lib::fn:f" (type_args i64) (i64 21))))))
)sexpr");
        CHECK(lib.ok && app.ok);
        const auto ws = TelosVerifier::verify_workspace({lib.value, app.value}, vopts);
        if (!ws.ok) dump(ws.diagnostics, "review_private_generic_helper");
        CHECK(ws.ok && ws.verified.has_value());
        if (ws.verified.has_value()) {
            const auto jit = TelosLlvmBackend::run_workspace_jit(*ws.verified, "app", "run_all");
            CHECK(jit.ok);
            CHECK(jit.exit_value == 42);
        }
        // The private generic is NOT directly importable.
        TelosModule direct = app.value;
        auto& ret = std::get<Stmt::Return>(direct.functions[0].body[0].node);
        ret.value = Expr::make_call("lib::fn:dbl", {Expr::make_i64(21)}, {TelosType{TypeKind::I64}});
        const auto ws_direct = TelosVerifier::verify_workspace({lib.value, direct}, vopts);
        CHECK(!ws_direct.ok);
    }

    // 4. Injective names: fn:a<i32,i64> and fn:a__i32<i64> coexist (JIT: 1 + 2).
    {
        const auto m = decode_sexpr(R"sexpr((module "inj"
  (fn "fn:a" (name "a") (export_c false) (vis private) (type_params T U)
    (params (x (type_param T)) (y (type_param U))) (ret i64) (effects pure) (body (ret (i64 1))))
  (fn "fn:a__i32" (name "a__i32") (export_c false) (vis private) (type_params U)
    (params (y (type_param U))) (ret i64) (effects pure) (body (ret (i64 2))))
  (fn "fn:run_all" (name "run_all") (export_c true) (vis public) (params) (ret i64) (effects pure)
    (body (ret (add (call "fn:a" (type_args i32 i64) (i32 0) (i64 0))
                    (call "fn:a__i32" (type_args i64) (i64 0)))))))
)sexpr");
        CHECK(m.ok);
        const auto ver = TelosVerifier::verify(m.value, vopts);
        if (!ver.ok) dump(ver.diagnostics, "review_injective");
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const auto jit = TelosLlvmBackend::run_jit(*ver.verified, "run_all");
            CHECK(jit.ok);
            CHECK(jit.exit_value == 3);
        }
    }
}

void test_m7_workspace_lto_cross_module_inlining_and_link() {
    using namespace telos;
    auto parse_mod = [](std::string_view src) -> TelosModule {
        auto dec = decode_sexpr(src);
        CHECK(dec.ok);
        return std::move(dec.value);
    };

    const TelosModule leaf = parse_mod(R"sexpr((module "leaf"
  (global "g:cnt" "g_cnt" (vis public) (atomic u64) (u64 40))
  (fn "fn:bump" (name "bump") (export_c false) (vis public)
    (params (delta u64)) (ret u64) (effects lock)
    (body
      (let prev u64 (atomic_fetch_add acq_rel (var g_cnt) (var delta)))
      (ret (add (var prev) (var delta)))))
))sexpr");

    const TelosModule mid = parse_mod(R"sexpr((module "mid"
  (import "leaf" (as "l"))
  (fn "fn:step" (name "step") (export_c false) (vis public)
    (params) (ret u64) (effects lock)
    (body
      (ret (call "l::fn:bump" (u64 2)))))
))sexpr");

    const TelosModule app = parse_mod(R"sexpr((module "app"
  (import "mid" (as "m"))
  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params) (ret i32) (effects lock)
    (body
      (let v u64 (call "m::fn:step"))
      (ret (cast i32 (var v)))))
))sexpr");

    TelosVerifyOptions vopts;
    auto vws = TelosVerifier::verify_workspace({leaf, mid, app}, vopts);
    CHECK(vws.ok && vws.verified.has_value());
    if (!vws.ok || !vws.verified.has_value()) {
        return;
    }

    const std::filesystem::path tmp_dir =
        std::filesystem::temp_directory_path() /
        ("telos_m7_lto_test_" + std::to_string(static_cast<long>(::getpid())));
    std::error_code ec;
    std::filesystem::remove_all(tmp_dir, ec);
    std::filesystem::create_directories(tmp_dir, ec);

    const std::string obj_path = (tmp_dir / "ws_lto.o").string();
    const std::string exe_path = (tmp_dir / "ws_lto_exe").string();

    CodegenOptions cg_opts;
    cg_opts.opt_level = OptLevel::O3;
    const auto cg = TelosLlvmBackend::emit_workspace_lto_object(*vws.verified, obj_path, cg_opts);
    CHECK(cg.ok);
    if (cg.ok) {
        // Cross-module inlining proof: non-export_c helpers in leaf & mid are internalized & inlined!
        CHECK(cg.llvm_ir.find("define i32 @main()") != std::string::npos);
        CHECK(cg.llvm_ir.find("call i64 @telos__leaf__") == std::string::npos);
        CHECK(cg.llvm_ir.find("call i64 @telos__mid__") == std::string::npos);

        const auto lr = TelosLlvmBackend::link_objects_to_executable({obj_path}, exe_path);
        CHECK(lr.ok);
        if (lr.ok) {
            const int rc = ::system(exe_path.c_str());
            CHECK(WIFEXITED(rc) && WEXITSTATUS(rc) == 42);
        }
    }

    std::filesystem::remove_all(tmp_dir, ec);
}

void test_m7_slice_le_and_inline_slice_copy() {
    using namespace telos;

    // 1. Positive Z3 round-trip proof + codec round-trip (sexpr <-> json <-> lite3) + JIT execution
    const char* src = R"sexpr((module "slice_le_mod"
  (ir_version 5)
  (fn "fn:le_roundtrip_proof" (name "le_roundtrip_proof") (export_c false) (vis public)
    (params (buf (mut_slice u8)) (ofs i64) (v32 u32) (v64 u64))
    (ret bool)
    (effects read_mem write_mem)
    (requires (and (gte (var ofs) (i64 0))
                   (and (gte (slice_len (var buf)) (i64 16))
                        (lte (var ofs) (sub (slice_len (var buf)) (i64 16))))))
    (ensures (eq (var result) (bool true)))
    (body
      (slice_store_u32_le buf (add (var ofs) (i64 1)) (var v32))
      (let r32 u32 (slice_load_u32_le (var buf) (add (var ofs) (i64 1))))
      (slice_store_u64_le buf (add (var ofs) (i64 5)) (var v64))
      (let r64 u64 (slice_load_u64_le (var buf) (add (var ofs) (i64 5))))
      (ret (and (eq (var r32) (var v32)) (eq (var r64) (var v64))))))

  (fn "fn:test_le_bytes" (name "test_le_bytes") (export_c true) (vis public)
    (params)
    (ret i32)
    (effects alloc read_mem write_mem)
    (body
      (match (buf_alloc u8 (i64 32))
        (arm "Ok" b
          (slice_store_u32_le b (i64 1) (u32 305419896))
          (let b1 u8 (slice_index (var b) (i64 1)))
          (let b2 u8 (slice_index (var b) (i64 2)))
          (let b3 u8 (slice_index (var b) (i64 3)))
          (let b4 u8 (slice_index (var b) (i64 4)))
          (let r32 u32 (slice_load_u32_le (var b) (i64 1)))
          (slice_store_u64_le b (i64 7) (u64 81985529216486895))
          (let r64 u64 (slice_load_u64_le (var b) (i64 7)))
          (let b7 u8 (slice_index (var b) (i64 7)))
          (let b14 u8 (slice_index (var b) (i64 14)))
          (if (and (eq (var r32) (u32 305419896))
              (and (eq (var b1) (cast u8 (u32 120)))
              (and (eq (var b2) (cast u8 (u32 86)))
              (and (eq (var b3) (cast u8 (u32 52)))
              (and (eq (var b4) (cast u8 (u32 18)))
              (and (eq (var r64) (u64 81985529216486895))
              (and (eq (var b7) (cast u8 (u32 239)))
                   (eq (var b14) (cast u8 (u32 1))))))))))
            (then (ret (i32 42)))
            (else (ret (i32 1)))))
        (arm "Err" _ (ret (i32 2))))))

  (fn "fn:test_overlap_copy_case" (name "test_overlap_copy_case") (export_c false) (vis private)
    (params (len i64) (src_ofs i64) (dst_ofs i64))
    (ret bool)
    (effects alloc read_mem write_mem)
    (requires (and (gte (var len) (i64 0))
              (and (lte (var len) (i64 48))
              (and (gte (var src_ofs) (i64 0))
              (and (lte (var src_ofs) (i64 16))
              (and (gte (var dst_ofs) (i64 0))
                   (lte (var dst_ofs) (i64 16))))))))
    (body
      (match (buf_alloc u8 (i64 64))
        (arm "Ok" b
          (let i i64 (i64 0))
          (while (lt (var i) (i64 64))
            (invariant (and (gte (var i) (i64 0)) (lte (var i) (i64 64))))
            (decreases (sub (i64 64) (var i)))
            (body
              (slice_set b (var i) (cast u8 (add (var i) (i64 10))))
              (set i (add (var i) (i64 1)))))
          (slice_copy (buf_as_mut_slice b) (var dst_ofs) (buf_as_mut_slice b) (var src_ofs) (var len))
          (let j i64 (i64 0))
          (let ok_flag bool (bool true))
          (while (lt (var j) (var len))
            (invariant (and (gte (var j) (i64 0)) (lte (var j) (var len))))
            (decreases (sub (var len) (var j)))
            (body
              (let got u8 (slice_index (var b) (add (var dst_ofs) (var j))))
              (let exp u8 (cast u8 (add (add (var src_ofs) (var j)) (i64 10))))
              (if (neq (var got) (var exp))
                (then (set ok_flag (bool false))))
              (set j (add (var j) (i64 1)))))
          (ret (var ok_flag)))
        (arm "Err" _ (ret (bool false))))))

  (fn "fn:test_inline_slice_copy_all" (name "test_inline_slice_copy_all") (export_c true) (vis public)
    (params)
    (ret i32)
    (effects alloc read_mem write_mem)
    (body
      (let len i64 (i64 0))
      (while (lte (var len) (i64 48))
        (invariant (and (gte (var len) (i64 0)) (lte (var len) (i64 49))))
        (decreases (sub (i64 49) (var len)))
        (body
          ; Forward overlap (dst_ofs = src_ofs + 3), backward overlap (dst_ofs = src_ofs - 3), and disjoint
          (if (not (call "fn:test_overlap_copy_case" (var len) (i64 4) (i64 7)))
            (then (ret (i32 10))))
          (if (not (call "fn:test_overlap_copy_case" (var len) (i64 7) (i64 4)))
            (then (ret (i32 20))))
          (if (not (call "fn:test_overlap_copy_case" (var len) (i64 2) (i64 2)))
            (then (ret (i32 30))))
          (set len (add (var len) (i64 1)))))
      (ret (i32 77))))
))sexpr";

    auto dec = decode_sexpr(src);
    CHECK(dec.ok);
    if (!dec.ok) return;

    // Codec round-trips: S-expr -> JSON -> Lite3 -> S-expr
    const std::string json_s = encode_json(dec.value);
    auto from_json = decode_json(json_s);
    CHECK(from_json.ok);
    CHECK(from_json.value == dec.value);

    auto l3_enc = encode_lite3(dec.value);
    CHECK(l3_enc.ok);
    if (l3_enc.ok) {
        auto from_l3 = decode_lite3(l3_enc.value);
        CHECK(from_l3.ok);
        CHECK(from_l3.value == dec.value);
    }

    const std::string sexpr_rt = encode_sexpr(dec.value);
    auto from_sexpr = decode_sexpr(sexpr_rt);
    CHECK(from_sexpr.ok);
    CHECK(from_sexpr.value == dec.value);

    // Z3 verify (proves le_roundtrip_proof postcondition + all slice bounds)
    TelosVerifyOptions vopts;
    vopts.strict_overflow_checks = false;
    const auto ver = TelosVerifier::verify(dec.value, vopts);
    CHECK(ver.ok && ver.verified.has_value());
    if (!ver.ok || !ver.verified.has_value()) return;

    // Emit LLVM IR and check unaligned load/store i32/i64 instructions exist
    const auto ir_res = TelosLlvmBackend::emit_ir(*ver.verified, CodegenOptions{.opt_level = OptLevel::O3});
    CHECK(ir_res.ok);
    CHECK(ir_res.llvm_ir.find("align 1") != std::string::npos);

    // JIT execute both LE test and exhaustive 0..48 overlap-safe SliceCopy test
    const auto jit_le = TelosLlvmBackend::run_jit(*ver.verified, "test_le_bytes");
    CHECK(jit_le.ok);
    CHECK(jit_le.exit_value == 42);

    const auto jit_cp = TelosLlvmBackend::run_jit(*ver.verified, "test_inline_slice_copy_all");
    CHECK(jit_cp.ok);
    CHECK(jit_cp.exit_value == 77);

    // 2. Negative Z3 check: OOB slice_load_u32_le (len - 3 leaves only 3 bytes)
    {
        auto bad_load = decode_sexpr(R"sexpr((module "bad_le_load"
  (ir_version 5)
  (fn "fn:f" (name "f") (export_c false) (vis public)
    (params (buf (slice u8)))
    (ret u32)
    (effects read_mem)
    (requires (gte (slice_len (var buf)) (i64 4)))
    (body
      (ret (slice_load_u32_le (var buf) (sub (slice_len (var buf)) (i64 3))))))
))sexpr");
        CHECK(bad_load.ok);
        const auto bv = TelosVerifier::verify(bad_load.value, vopts);
        CHECK(!bv.ok);
        bool saw_oob = false;
        for (const auto& d : bv.diagnostics) {
            if (d.code == "SliceOutOfBounds") saw_oob = true;
        }
        CHECK(saw_oob);
    }

    // 3. Negative Z3 check: OOB slice_store_u64_le (len - 7 leaves only 7 bytes)
    {
        auto bad_store = decode_sexpr(R"sexpr((module "bad_le_store"
  (ir_version 5)
  (fn "fn:f" (name "f") (export_c false) (vis public)
    (params (buf (mut_slice u8)) (v u64))
    (ret void)
    (effects write_mem)
    (requires (gte (slice_len (var buf)) (i64 8)))
    (body
      (slice_store_u64_le buf (sub (slice_len (var buf)) (i64 7)) (var v))
      (ret)))
))sexpr");
        CHECK(bad_store.ok);
        const auto bv = TelosVerifier::verify(bad_store.value, vopts);
        CHECK(!bv.ok);
        bool saw_oob = false;
        for (const auto& d : bv.diagnostics) {
            if (d.code == "SliceOutOfBounds") saw_oob = true;
        }
        CHECK(saw_oob);
    }

    // 4. Negative effect check: slice_store_u32_le without write_mem effect
    {
        auto bad_eff = decode_sexpr(R"sexpr((module "bad_le_eff"
  (ir_version 5)
  (fn "fn:f" (name "f") (export_c false) (vis public)
    (params (buf (mut_slice u8)))
    (ret void)
    (effects read_mem)
    (requires (gte (slice_len (var buf)) (i64 4)))
    (body
      (slice_store_u32_le buf (i64 0) (u32 1))
      (ret)))
))sexpr");
        CHECK(bad_eff.ok);
        const auto bv = TelosVerifier::verify(bad_eff.value, vopts);
        CHECK(!bv.ok);
        bool saw_eff = false;
        for (const auto& d : bv.diagnostics) {
            if (d.code == "MissingEffect") saw_eff = true;
        }
        CHECK(saw_eff);
    }
}

}  // namespace

int main() {
    test_emit_ir_and_verify_module();
    test_orc_jit_hello_world_and_math();
    test_aot_build_and_c_abi_header();
    test_clang_vs_telos_parity();
    test_proof_powered_ir_attributes();
    test_c_abi_header_v3_types();
    test_native_aot_v3_c_harness_parity();
    test_stage2_abi_and_header_regressions();
    test_v4_numerics_bitwise_mut_slice_and_raii_ir();
    test_v4_c_abi_header_c11_and_cpp20();
    test_v4_native_aot_numerics_mut_slice_and_raii_parity();
    test_v4_raii_allocation_balance_and_sse_abi();
    test_v5_multimodule_pthread_elf_and_relink();
    test_v5_static_lib_and_unified_c11_cpp20_header();
    test_v5_workspace_orc_lljit_tests_and_entry();
    test_v5_transitive_3_module_struct_abi_layout();
    test_v5_negative_cross_module_attr_propagation();
    test_v5_workspace_c_header_edge_cases_and_hygiene();
    test_v5_cross_module_atomic_and_raii_box_buf_balance();
    test_v5_symbol_isolation_and_collision_fail_closed();
    test_v5_byte_primitives_bitcast_subslice_slice_copy_jit_and_aot();
    test_v6_monomorphized_generics_z3_jit_and_aot();
    test_v6_review_owner_scoped_generics_jit();
    test_m7_workspace_lto_cross_module_inlining_and_link();
    test_m7_slice_le_and_inline_slice_copy();

    std::cout << "test_telos_llvm: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
