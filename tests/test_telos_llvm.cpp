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

}  // namespace

int main() {
    test_emit_ir_and_verify_module();
    test_orc_jit_hello_world_and_math();
    test_aot_build_and_c_abi_header();
    test_clang_vs_telos_parity();

    std::cout << "test_telos_llvm: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
