#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/verifier.hpp"

#include <cerrno>
#include <cstdint>
#include <filesystem>
#include <iostream>
#include <string>
#include <string_view>
#include <sys/types.h>
#include <sys/wait.h>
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

struct TempDirGuard {
    std::filesystem::path dir;
    explicit TempDirGuard(std::string prefix) {
        dir = std::filesystem::path("/tmp") /
              (prefix + "_" + std::to_string(static_cast<long>(getpid())));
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

std::string extract_llvm_fn_ir(const std::string& full_ir, std::string_view fn_marker) {
    const size_t start = full_ir.find(fn_marker);
    if (start == std::string::npos) {
        return {};
    }
    const size_t end = full_ir.find("\n}\n", start);
    if (end == std::string::npos) {
        return full_ir.substr(start);
    }
    return full_ir.substr(start, end - start + 3);
}

void dump_verify_diagnostics(const telos::TelosVerifyOutcome& out, std::string_view label) {
    if (!out.ok) {
        std::cerr << "[VERIFY FAIL] " << label << ":\n";
        for (const auto& d : out.diagnostics) {
            std::cerr << "  " << d.code << " at " << d.json_path << ": " << d.message << "\n";
        }
    }
}

// ============================================================================
// Test 1: 4-Thread Shared GlobalDecl mutex<i64> Stress Test (AOT + ORC JIT)
// ============================================================================

void test_4thread_global_mutex_stress() {
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 4;
    mod.module_name = "global_mutex_stress";

    mod.globals.push_back(GlobalDecl{
        "g:counter",
        "g_counter",
        TelosType::make_mutex(TelosType{TypeKind::I64}),
        Expr::make_i64(0),
    });

    // fn worker(iters: i64) -> void
    {
        FuncDecl w;
        w.id = "fn:worker";
        w.name = "worker";
        w.effects = EffectBits::Lock;
        w.params = {ParamDecl{"iters", TelosType{TypeKind::I64}}};
        w.ret_type = TelosType{TypeKind::Void};
        w.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("iters"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("iters"), Expr::make_i64(100000))));

        w.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});

        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("iters"))));

        // Inside with_lock, guard *g < 1000000000 so Z3 proves zero SignedOverflow.
        Stmt::If inc_if;
        inc_if.cond = Expr::make_binary(
            BinaryOp::Lt, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(1000000000));
        inc_if.then_body.push_back(Stmt::make_deref_assign(
            "g",
            Expr::make_binary(BinaryOp::Add, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(1))));

        std::vector<Stmt> loop_body;
        loop_body.push_back(Stmt::make_with_lock(
            Expr::make_var("g_counter"), "g", {std::move(inc_if)}));
        loop_body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        w.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("iters")),
            std::move(invs),
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("iters"), Expr::make_var("i")),
            std::move(loop_body)));
        mod.functions.push_back(std::move(w));
    }

    // fn run_stress() -> i64
    {
        FuncDecl run_fn;
        run_fn.id = "fn:run_stress";
        run_fn.name = "run_stress";
        run_fn.export_c = true;
        run_fn.effects = EffectBits::Lock | EffectBits::Thread;
        run_fn.ret_type = TelosType{TypeKind::I64};

        run_fn.body.push_back(Stmt::Let{
            "t1", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:worker", {Expr::make_i64(25000)})});
        run_fn.body.push_back(Stmt::Let{
            "t2", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:worker", {Expr::make_i64(25000)})});
        run_fn.body.push_back(Stmt::Let{
            "t3", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:worker", {Expr::make_i64(25000)})});
        run_fn.body.push_back(Stmt::Let{
            "t4", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:worker", {Expr::make_i64(25000)})});
        run_fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t1")});
        run_fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t2")});
        run_fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t3")});
        run_fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t4")});
        run_fn.body.push_back(Stmt::Let{"res", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        run_fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("g_counter"),
            "g",
            {Stmt::Assign{"res", Expr::make_deref(Expr::make_var("g"))}}));
        run_fn.body.push_back(Stmt::Return{Expr::make_var("res")});
        mod.functions.push_back(std::move(run_fn));
    }

    // fn main() -> i32  (returns 0 iff run_stress() == 100000)
    {
        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.effects = EffectBits::Lock | EffectBits::Thread;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.body.push_back(Stmt::Let{
            "total", TelosType{TypeKind::I64}, Expr::make_call("fn:run_stress")});
        Stmt::If cmp_if;
        cmp_if.cond = Expr::make_binary(BinaryOp::Eq, Expr::make_var("total"), Expr::make_i64(100000));
        cmp_if.then_body.push_back(Stmt::Return{Expr::make_i32(0)});
        main_fn.body.push_back(std::move(cmp_if));
        main_fn.body.push_back(Stmt::Return{Expr::make_i32(1)});
        mod.functions.push_back(std::move(main_fn));
    }

    const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
    dump_verify_diagnostics(ver, "test_4thread_global_mutex_stress");
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    // Verify ORC LLJIT execution (-O2)
    {
        const JitRunResult jit = TelosLlvmBackend::run_jit(
            *ver.verified, "run_stress", CodegenOptions{.opt_level = OptLevel::O2});
        if (!jit.ok) {
            std::cerr << "[JIT FAIL] global_mutex_stress: " << jit.error << "\n";
        }
        CHECK(jit.ok);
        CHECK(jit.exit_value == 100000);
    }

    // Verify AOT linked ELF binary (-O2)
    {
        TempDirGuard tmp("telos_t4_mutex");
        const std::string obj_path = (tmp.dir / "mutex_stress.o").string();
        const std::string exe_path = (tmp.dir / "mutex_stress").string();

        const CodegenResult obj = TelosLlvmBackend::emit_object(
            *ver.verified, obj_path, CodegenOptions{.opt_level = OptLevel::O2});
        if (!obj.ok) {
            std::cerr << "[OBJ FAIL] global_mutex_stress: " << obj.error << "\n";
        }
        CHECK(obj.ok);

        const LinkResult lnk = TelosLlvmBackend::link_executable(obj_path, exe_path);
        if (!lnk.ok) {
            std::cerr << "[LINK FAIL] global_mutex_stress: " << lnk.error << "\n";
        }
        CHECK(lnk.ok);

        const ProcResult run = spawn_process({exe_path}, false);
        CHECK(run.spawned);
        CHECK(run.exit_code == 0);
    }
}

// ============================================================================
// Test 2: 4-Thread Lock-Free atomic<i64> (atomic_fetch_add + atomic_cas) Stress
// ============================================================================

void test_4thread_atomic_stress_and_ir() {
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 4;
    mod.module_name = "atomic_stress";

    mod.globals.push_back(GlobalDecl{
        "g:fadd_cnt",
        "g_fadd",
        TelosType::make_atomic(TelosType{TypeKind::I64}),
        Expr::make_i64(0),
    });
    mod.globals.push_back(GlobalDecl{
        "g:cas_cnt",
        "g_cas",
        TelosType::make_atomic(TelosType{TypeKind::I64}),
        Expr::make_i64(0),
    });

    // fn fadd_worker(iters: i64) -> void
    {
        FuncDecl w;
        w.id = "fn:fadd_worker";
        w.name = "fadd_worker";
        w.effects = EffectBits::Lock;
        w.params = {ParamDecl{"iters", TelosType{TypeKind::I64}}};
        w.ret_type = TelosType{TypeKind::Void};
        w.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("iters"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("iters"), Expr::make_i64(100000))));

        w.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});

        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("iters"))));

        std::vector<Stmt> loop_body;
        loop_body.push_back(Stmt::ExprStmt{Expr::make_atomic_fetch_add(
            Expr::make_var("g_fadd"), Expr::make_i64(1), MemoryOrder::AcqRel)});
        loop_body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        w.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("iters")),
            std::move(invs),
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("iters"), Expr::make_var("i")),
            std::move(loop_body)));
        mod.functions.push_back(std::move(w));
    }

    // fn cas_worker(iters: i64) -> void
    {
        FuncDecl w;
        w.id = "fn:cas_worker";
        w.name = "cas_worker";
        w.effects = EffectBits::Lock;
        w.params = {ParamDecl{"iters", TelosType{TypeKind::I64}}};
        w.ret_type = TelosType{TypeKind::Void};
        w.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("iters"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("iters"), Expr::make_i64(100000))));

        w.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});

        std::vector<Expr> outer_invs;
        outer_invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("iters"))));

        std::vector<Stmt> outer_body;
        outer_body.push_back(Stmt::Let{"done", TelosType{TypeKind::Bool}, Expr::make_bool(false)});
        outer_body.push_back(Stmt::Let{"tries", TelosType{TypeKind::I64}, Expr::make_i64(0)});

        std::vector<Expr> inner_invs;
        inner_invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("tries")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("tries"), Expr::make_i64(10000000))));

        std::vector<Stmt> inner_body;
        inner_body.push_back(Stmt::Let{
            "cur", TelosType{TypeKind::I64},
            Expr::make_atomic_load(Expr::make_var("g_cas"), MemoryOrder::Acquire)});
        inner_body.push_back(Stmt::Let{"next", TelosType{TypeKind::I64}, Expr::make_var("cur")});
        Stmt::If bound_if;
        bound_if.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("cur"), Expr::make_i64(1000000000));
        bound_if.then_body.push_back(Stmt::Assign{
            "next", Expr::make_binary(BinaryOp::Add, Expr::make_var("cur"), Expr::make_i64(1))});
        inner_body.push_back(std::move(bound_if));
        inner_body.push_back(Stmt::Assign{
            "done",
            Expr::make_atomic_cas(
                Expr::make_var("g_cas"),
                Expr::make_var("cur"),
                Expr::make_var("next"),
                MemoryOrder::SeqCst,
                MemoryOrder::Acquire)});
        inner_body.push_back(Stmt::Assign{
            "tries", Expr::make_binary(BinaryOp::Add, Expr::make_var("tries"), Expr::make_i64(1))});

        outer_body.push_back(Stmt::make_while(
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_unary(UnaryOp::Not, Expr::make_var("done")),
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("tries"), Expr::make_i64(10000000))),
            std::move(inner_invs),
            Expr::make_binary(BinaryOp::Sub, Expr::make_i64(10000000), Expr::make_var("tries")),
            std::move(inner_body)));
        outer_body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        w.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("iters")),
            std::move(outer_invs),
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("iters"), Expr::make_var("i")),
            std::move(outer_body)));
        mod.functions.push_back(std::move(w));
    }

    // fn run_fadd() -> i64
    {
        FuncDecl fn;
        fn.id = "fn:run_fadd";
        fn.name = "run_fadd";
        fn.export_c = true;
        fn.effects = EffectBits::Lock | EffectBits::Thread;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(
            Stmt::make_atomic_store(Expr::make_var("g_fadd"), Expr::make_i64(0), MemoryOrder::SeqCst));
        fn.body.push_back(Stmt::Let{
            "t1", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:fadd_worker", {Expr::make_i64(25000)})});
        fn.body.push_back(Stmt::Let{
            "t2", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:fadd_worker", {Expr::make_i64(25000)})});
        fn.body.push_back(Stmt::Let{
            "t3", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:fadd_worker", {Expr::make_i64(25000)})});
        fn.body.push_back(Stmt::Let{
            "t4", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:fadd_worker", {Expr::make_i64(25000)})});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t1")});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t2")});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t3")});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t4")});
        fn.body.push_back(
            Stmt::Return{Expr::make_atomic_load(Expr::make_var("g_fadd"), MemoryOrder::SeqCst)});
        mod.functions.push_back(std::move(fn));
    }

    // fn run_cas() -> i64
    {
        FuncDecl fn;
        fn.id = "fn:run_cas";
        fn.name = "run_cas";
        fn.export_c = true;
        fn.effects = EffectBits::Lock | EffectBits::Thread;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(
            Stmt::make_atomic_store(Expr::make_var("g_cas"), Expr::make_i64(0), MemoryOrder::SeqCst));
        fn.body.push_back(Stmt::Let{
            "t1", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:cas_worker", {Expr::make_i64(25000)})});
        fn.body.push_back(Stmt::Let{
            "t2", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:cas_worker", {Expr::make_i64(25000)})});
        fn.body.push_back(Stmt::Let{
            "t3", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:cas_worker", {Expr::make_i64(25000)})});
        fn.body.push_back(Stmt::Let{
            "t4", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:cas_worker", {Expr::make_i64(25000)})});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t1")});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t2")});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t3")});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t4")});
        fn.body.push_back(
            Stmt::Return{Expr::make_atomic_load(Expr::make_var("g_cas"), MemoryOrder::SeqCst)});
        mod.functions.push_back(std::move(fn));
    }

    // fn main() -> i32  (returns 0 iff run_fadd() == 100000 && run_cas() == 100000)
    {
        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.effects = EffectBits::Lock | EffectBits::Thread;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.body.push_back(
            Stmt::Let{"a", TelosType{TypeKind::I64}, Expr::make_call("fn:run_fadd")});
        main_fn.body.push_back(
            Stmt::Let{"b", TelosType{TypeKind::I64}, Expr::make_call("fn:run_cas")});
        Stmt::If cmp_if;
        cmp_if.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("a"), Expr::make_i64(100000)),
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("b"), Expr::make_i64(100000)));
        cmp_if.then_body.push_back(Stmt::Return{Expr::make_i32(0)});
        main_fn.body.push_back(std::move(cmp_if));
        main_fn.body.push_back(Stmt::Return{Expr::make_i32(1)});
        mod.functions.push_back(std::move(main_fn));
    }

    const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
    dump_verify_diagnostics(ver, "test_4thread_atomic_stress_and_ir");
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    // Assert -O0 IR contains inline hardware `atomicrmw add`, `cmpxchg`, `load atomic`, `store atomic`
    {
        const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
            *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
        CHECK(ir_o0.ok);
        CHECK(ir_o0.llvm_ir.find("atomicrmw add") != std::string::npos);
        CHECK(ir_o0.llvm_ir.find("cmpxchg") != std::string::npos);
        CHECK(ir_o0.llvm_ir.find("load atomic") != std::string::npos);
        CHECK(ir_o0.llvm_ir.find("store atomic") != std::string::npos);
    }

    // ORC LLJIT checks
    {
        const JitRunResult jf = TelosLlvmBackend::run_jit(
            *ver.verified, "run_fadd", CodegenOptions{.opt_level = OptLevel::O2});
        CHECK(jf.ok);
        CHECK(jf.exit_value == 100000);

        const JitRunResult jc = TelosLlvmBackend::run_jit(
            *ver.verified, "run_cas", CodegenOptions{.opt_level = OptLevel::O2});
        CHECK(jc.ok);
        CHECK(jc.exit_value == 100000);
    }

    // AOT linked ELF binary check
    {
        TempDirGuard tmp("telos_t4_atomic");
        const std::string obj_path = (tmp.dir / "atomic_stress.o").string();
        const std::string exe_path = (tmp.dir / "atomic_stress").string();

        const CodegenResult obj = TelosLlvmBackend::emit_object(
            *ver.verified, obj_path, CodegenOptions{.opt_level = OptLevel::O2});
        CHECK(obj.ok);

        const LinkResult lnk = TelosLlvmBackend::link_executable(obj_path, exe_path);
        CHECK(lnk.ok);

        const ProcResult run = spawn_process({exe_path}, false);
        CHECK(run.spawned);
        CHECK(run.exit_code == 0);
    }
}

// ============================================================================
// Test 3: Zero-Malloc Fork-Join Parallel slice<i32> Sum (500500 exact!)
// ============================================================================

void test_zero_malloc_fork_join_slice_sum() {
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 4;
    mod.module_name = "fork_join_slice_sum";

    // fn sum_range(s: slice<i32>, lo: i64, hi: i64) -> i64
    {
        FuncDecl fn;
        fn.id = "fn:sum_range";
        fn.name = "sum_range";
        fn.effects = EffectBits::Pure;
        fn.params = {
            ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})},
            ParamDecl{"lo", TelosType{TypeKind::I64}},
            ParamDecl{"hi", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("lo")),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("lo"), Expr::make_var("hi"))),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::Lte, Expr::make_var("hi"), Expr::make_slice_len(Expr::make_var("s"))),
                Expr::make_binary(
                    BinaryOp::Lte,
                    Expr::make_binary(BinaryOp::Sub, Expr::make_var("hi"), Expr::make_var("lo")),
                    Expr::make_i64(10000)))));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("result"), Expr::make_i64(1000010000))));

        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_var("lo")});

        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("lo"), Expr::make_var("i")),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("hi"))),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("acc"), Expr::make_i64(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("acc"), Expr::make_i64(1000010000)))));

        std::vector<Stmt> body;
        body.push_back(Stmt::Let{
            "v", TelosType{TypeKind::I32},
            Expr::make_slice_index(Expr::make_var("s"), Expr::make_var("i"))});
        Stmt::If add_if;
        add_if.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("v"), Expr::make_i32(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("v"), Expr::make_i32(10000))),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("acc"), Expr::make_i64(1000000000)));
        add_if.then_body.push_back(Stmt::Assign{
            "acc",
            Expr::make_binary(
                BinaryOp::Add,
                Expr::make_var("acc"),
                Expr::make_cast(TelosType{TypeKind::I64}, Expr::make_var("v")))});
        body.push_back(std::move(add_if));
        body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("hi")),
            std::move(invs),
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("hi"), Expr::make_var("i")),
            std::move(body)));
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));
    }

    // fn parallel_sum_slice(s: slice<i32>) -> i64  (ZERO malloc calls!)
    {
        FuncDecl fn;
        fn.id = "fn:parallel_sum_slice";
        fn.name = "parallel_sum_slice";
        fn.export_c = true;
        fn.effects = EffectBits::Thread;
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(1000)));

        fn.body.push_back(Stmt::Let{
            "t1", TelosType::make_thread_handle(TelosType{TypeKind::I64}),
            Expr::make_spawn("fn:sum_range",
                             {Expr::make_var("s"), Expr::make_i64(0), Expr::make_i64(500)})});
        fn.body.push_back(Stmt::Let{
            "t2", TelosType::make_thread_handle(TelosType{TypeKind::I64}),
            Expr::make_spawn("fn:sum_range",
                             {Expr::make_var("s"), Expr::make_i64(500), Expr::make_i64(1000)})});
        fn.body.push_back(Stmt::Let{"r1", TelosType{TypeKind::I64}, Expr::make_join("t1")});
        fn.body.push_back(Stmt::Let{"r2", TelosType{TypeKind::I64}, Expr::make_join("t2")});
        Stmt::If ok_if;
        ok_if.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("r1"), Expr::make_i64(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("r1"), Expr::make_i64(100000000))),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("r2"), Expr::make_i64(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("r2"), Expr::make_i64(100000000))));
        ok_if.then_body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("r1"), Expr::make_var("r2"))});
        fn.body.push_back(std::move(ok_if));
        fn.body.push_back(Stmt::Return{Expr::make_i64(-1)});
        mod.functions.push_back(std::move(fn));
    }

    // fn run_parallel_sum() -> i64
    {
        FuncDecl fn;
        fn.id = "fn:run_parallel_sum";
        fn.name = "run_parallel_sum";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc | EffectBits::Thread;
        fn.ret_type = TelosType{TypeKind::I64};

        std::vector<Stmt> ok_body;
        ok_body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        std::vector<Expr> fill_invs;
        fill_invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_buf_len(Expr::make_var("b")))));
        std::vector<Stmt> fill_body;
        fill_body.push_back(Stmt::make_slice_set(
            "b",
            Expr::make_var("i"),
            Expr::make_cast(
                TelosType{TypeKind::I32},
                Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1)))));
        fill_body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});
        ok_body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_buf_len(Expr::make_var("b"))),
            std::move(fill_invs),
            Expr::make_binary(BinaryOp::Sub, Expr::make_buf_len(Expr::make_var("b")), Expr::make_var("i")),
            std::move(fill_body)));
        ok_body.push_back(Stmt::Return{
            Expr::make_call("fn:parallel_sum_slice", {Expr::make_buf_as_slice("b")})});

        fn.body.push_back(Stmt::make_match(
            Expr::make_buf_alloc(TelosType{TypeKind::I32}, Expr::make_i64(1000)),
            {MatchArm{"Ok", "b", std::move(ok_body)},
             MatchArm{"Err", "e", {Stmt::Return{Expr::make_i64(-2)}}}}));
        mod.functions.push_back(std::move(fn));
    }

    // fn main() -> i32
    {
        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.effects = EffectBits::Alloc | EffectBits::Thread;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.body.push_back(Stmt::Let{
            "s", TelosType{TypeKind::I64}, Expr::make_call("fn:run_parallel_sum")});
        Stmt::If ok_if;
        ok_if.cond = Expr::make_binary(BinaryOp::Eq, Expr::make_var("s"), Expr::make_i64(500500));
        ok_if.then_body.push_back(Stmt::Return{Expr::make_i32(0)});
        main_fn.body.push_back(std::move(ok_if));
        main_fn.body.push_back(Stmt::Return{Expr::make_i32(1)});
        mod.functions.push_back(std::move(main_fn));
    }

    const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
    dump_verify_diagnostics(ver, "test_zero_malloc_fork_join_slice_sum");
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    // Verify ZERO malloc calls inside `parallel_sum_slice` and its trampolines at -O0!
    {
        const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
            *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
        CHECK(ir_o0.ok);
        const std::string psum_ir = extract_llvm_fn_ir(ir_o0.llvm_ir, "@parallel_sum_slice(");
        CHECK(!psum_ir.empty());
        CHECK(psum_ir.find("malloc") == std::string::npos);
        CHECK(psum_ir.find("@pthread_create") != std::string::npos);
        CHECK(psum_ir.find("@pthread_join") != std::string::npos);
        CHECK(psum_ir.find("@llvm.trap") != std::string::npos);
        const std::string tramp0_ir = extract_llvm_fn_ir(ir_o0.llvm_ir, "@__telos_spawn_trampoline_0(");
        const std::string tramp1_ir = extract_llvm_fn_ir(ir_o0.llvm_ir, "@__telos_spawn_trampoline_1(");
        CHECK(!tramp0_ir.empty());
        CHECK(!tramp1_ir.empty());
        CHECK(tramp0_ir.find("malloc") == std::string::npos);
        CHECK(tramp1_ir.find("malloc") == std::string::npos);
    }

    // ORC LLJIT check
    {
        const JitRunResult jit = TelosLlvmBackend::run_jit(
            *ver.verified, "run_parallel_sum", CodegenOptions{.opt_level = OptLevel::O2});
        CHECK(jit.ok);
        CHECK(jit.exit_value == 500500);
    }

    // AOT linked ELF check
    {
        TempDirGuard tmp("telos_t4_forkjoin");
        const std::string obj_path = (tmp.dir / "forkjoin.o").string();
        const std::string exe_path = (tmp.dir / "forkjoin").string();
        CHECK(TelosLlvmBackend::emit_object(*ver.verified, obj_path).ok);
        CHECK(TelosLlvmBackend::link_executable(obj_path, exe_path).ok);
        const ProcResult run = spawn_process({exe_path}, false);
        CHECK(run.spawned);
        CHECK(run.exit_code == 0);
    }
}

// ============================================================================
// Test 4: Local mutex<i64> Shared via ref<mutex<i64>> + pthread_mutex_destroy
// ============================================================================

void test_local_mutex_shared_ref_and_destroy() {
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 4;
    mod.module_name = "local_mutex_ref";

    // fn inc_worker(m: ref<mutex<i64>>, iters: i64) -> void
    {
        FuncDecl w;
        w.id = "fn:inc_worker";
        w.name = "inc_worker";
        w.effects = EffectBits::Lock;
        w.params = {
            ParamDecl{"m", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))},
            ParamDecl{"iters", TelosType{TypeKind::I64}},
        };
        w.ret_type = TelosType{TypeKind::Void};
        w.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("iters"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("iters"), Expr::make_i64(50000))));

        w.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        std::vector<Expr> invs;
        invs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("iters"))));

        Stmt::If inc_if;
        inc_if.cond = Expr::make_binary(
            BinaryOp::Lt, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(1000000000));
        inc_if.then_body.push_back(Stmt::make_deref_assign(
            "g",
            Expr::make_binary(BinaryOp::Add, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(1))));

        std::vector<Stmt> loop_body;
        loop_body.push_back(Stmt::make_with_lock(Expr::make_var("m"), "g", {std::move(inc_if)}));
        loop_body.push_back(Stmt::Assign{
            "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))});

        w.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("iters")),
            std::move(invs),
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("iters"), Expr::make_var("i")),
            std::move(loop_body)));
        mod.functions.push_back(std::move(w));
    }

    // fn run_local_mutex() -> i64  (spawns 2 threads x 10,000 = 20,000, destroys local mutex!)
    {
        FuncDecl fn;
        fn.id = "fn:run_local_mutex";
        fn.name = "run_local_mutex";
        fn.export_c = true;
        fn.effects = EffectBits::Lock | EffectBits::Thread;
        fn.ret_type = TelosType{TypeKind::I64};

        fn.body.push_back(Stmt::Let{
            "local_m",
            TelosType::make_mutex(TelosType{TypeKind::I64}),
            Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0))});
        fn.body.push_back(Stmt::Let{
            "t1", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:inc_worker", {Expr::make_borrow("local_m"), Expr::make_i64(10000)})});
        fn.body.push_back(Stmt::Let{
            "t2", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:inc_worker", {Expr::make_borrow("local_m"), Expr::make_i64(10000)})});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t1")});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t2")});
        fn.body.push_back(Stmt::Let{"out", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("local_m"),
            "g",
            {Stmt::Assign{"out", Expr::make_deref(Expr::make_var("g"))}}));
        fn.body.push_back(Stmt::Return{Expr::make_var("out")});
        mod.functions.push_back(std::move(fn));
    }

    // fn main() -> i32
    {
        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.effects = EffectBits::Lock | EffectBits::Thread;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.body.push_back(Stmt::Let{
            "v", TelosType{TypeKind::I64}, Expr::make_call("fn:run_local_mutex")});
        Stmt::If ok_if;
        ok_if.cond = Expr::make_binary(BinaryOp::Eq, Expr::make_var("v"), Expr::make_i64(20000));
        ok_if.then_body.push_back(Stmt::Return{Expr::make_i32(0)});
        main_fn.body.push_back(std::move(ok_if));
        main_fn.body.push_back(Stmt::Return{Expr::make_i32(1)});
        mod.functions.push_back(std::move(main_fn));
    }

    const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
    dump_verify_diagnostics(ver, "test_local_mutex_shared_ref_and_destroy");
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    // Assert `pthread_mutex_destroy` emitted in IR for local_m!
    {
        const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
            *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
        CHECK(ir_o0.ok);
        CHECK(ir_o0.llvm_ir.find("@pthread_mutex_destroy") != std::string::npos);
        // Also ensure ref<mutex<i64>> parameter is NOT marked `readonly`!
        const std::string worker_ir =
            extract_llvm_fn_ir(ir_o0.llvm_ir, "@\"__telos_internal_fn:inc_worker\"(");
        CHECK(!worker_ir.empty());
        const size_t line_end = worker_ir.find('\n');
        const std::string sig_line =
            (line_end == std::string::npos) ? worker_ir : worker_ir.substr(0, line_end);
        CHECK(sig_line.find("readonly") == std::string::npos);
    }

    // ORC LLJIT (-O2)
    {
        const JitRunResult jit = TelosLlvmBackend::run_jit(
            *ver.verified, "run_local_mutex", CodegenOptions{.opt_level = OptLevel::O2});
        CHECK(jit.ok);
        CHECK(jit.exit_value == 20000);
    }

    // AOT linked ELF (-O2)
    {
        TempDirGuard tmp("telos_t4_local_mtx");
        const std::string obj_path = (tmp.dir / "local_mtx.o").string();
        const std::string exe_path = (tmp.dir / "local_mtx").string();
        CHECK(TelosLlvmBackend::emit_object(*ver.verified, obj_path).ok);
        CHECK(TelosLlvmBackend::link_executable(obj_path, exe_path).ok);
        const ProcResult run = spawn_process({exe_path}, false);
        CHECK(run.spawned);
        CHECK(run.exit_code == 0);
    }
}

// ============================================================================
// Test 5: Early Stmt::Return Inside Nested 2-Lock Stmt::WithLock (No Deadlock!)
// ============================================================================

void test_early_return_nested_with_lock() {
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 4;
    mod.module_name = "nested_early_return_locks";

    mod.globals.push_back(GlobalDecl{
        "g:ma", "m_a", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(10)});
    mod.globals.push_back(GlobalDecl{
        "g:mb", "m_b", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(20)});

    // fn nested_early(cond: bool) -> i64
    // Locks m_a -> locks m_b -> if (cond) { *ga = 40; *gb = 2; return 42; }
    {
        FuncDecl fn;
        fn.id = "fn:nested_early";
        fn.name = "nested_early";
        fn.effects = EffectBits::Lock;
        fn.params = {ParamDecl{"cond", TelosType{TypeKind::Bool}}};
        fn.ret_type = TelosType{TypeKind::I64};

        Stmt::If early_if;
        early_if.cond = Expr::make_var("cond");
        early_if.then_body.push_back(Stmt::make_deref_assign("ga", Expr::make_i64(40)));
        early_if.then_body.push_back(Stmt::make_deref_assign("gb", Expr::make_i64(2)));
        early_if.then_body.push_back(Stmt::Return{Expr::make_i64(42)});

        std::vector<Stmt> inner_body;
        inner_body.push_back(std::move(early_if));

        std::vector<Stmt> outer_body;
        outer_body.push_back(
            Stmt::make_with_lock(Expr::make_var("m_b"), "gb", std::move(inner_body)));

        fn.body.push_back(
            Stmt::make_with_lock(Expr::make_var("m_a"), "ga", std::move(outer_body)));
        fn.body.push_back(Stmt::Return{Expr::make_i64(99)});
        mod.functions.push_back(std::move(fn));
    }

    // fn local_early_return() -> i64
    // Local mutex locked + early return inside with_lock: must unlock BEFORE pthread_mutex_destroy!
    {
        FuncDecl fn;
        fn.id = "fn:local_early_return";
        fn.name = "local_early_return";
        fn.effects = EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Let{
            "lm", TelosType::make_mutex(TelosType{TypeKind::I64}),
            Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(7))});
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("lm"),
            "g",
            {Stmt::make_deref_assign("g", Expr::make_i64(13)),
             Stmt::Return{Expr::make_deref(Expr::make_var("g"))}}));
        mod.functions.push_back(std::move(fn));
    }

    // fn run_nested_test() -> i64
    // Calls nested_early(true), then IMMEDIATELY re-acquires m_a and m_b on same thread!
    {
        FuncDecl fn;
        fn.id = "fn:run_nested_test";
        fn.name = "run_nested_test";
        fn.export_c = true;
        fn.effects = EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::I64};

        fn.body.push_back(Stmt::Let{
            "r", TelosType{TypeKind::I64},
            Expr::make_call("fn:nested_early", {Expr::make_bool(true)})});
        fn.body.push_back(Stmt::Let{"va", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"vb", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m_a"), "ga",
            {Stmt::Assign{"va", Expr::make_deref(Expr::make_var("ga"))},
             Stmt::make_with_lock(
                 Expr::make_var("m_b"), "gb",
                 {Stmt::Assign{"vb", Expr::make_deref(Expr::make_var("gb"))}})}));
        fn.body.push_back(Stmt::Let{
            "lr", TelosType{TypeKind::I64}, Expr::make_call("fn:local_early_return")});

        Stmt::If ok_if;
        ok_if.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("r"), Expr::make_i64(42)),
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("va"), Expr::make_i64(40))),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("vb"), Expr::make_i64(2)),
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("lr"), Expr::make_i64(13))));
        ok_if.then_body.push_back(Stmt::Return{Expr::make_i64(42)});
        fn.body.push_back(std::move(ok_if));
        fn.body.push_back(Stmt::Return{Expr::make_i64(-1)});
        mod.functions.push_back(std::move(fn));
    }

    // fn main() -> i32
    {
        FuncDecl main_fn;
        main_fn.id = "fn:main";
        main_fn.name = "main";
        main_fn.export_c = true;
        main_fn.effects = EffectBits::Lock;
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.body.push_back(Stmt::Let{
            "v", TelosType{TypeKind::I64}, Expr::make_call("fn:run_nested_test")});
        Stmt::If ok_if;
        ok_if.cond = Expr::make_binary(BinaryOp::Eq, Expr::make_var("v"), Expr::make_i64(42));
        ok_if.then_body.push_back(Stmt::Return{Expr::make_i32(0)});
        main_fn.body.push_back(std::move(ok_if));
        main_fn.body.push_back(Stmt::Return{Expr::make_i32(1)});
        mod.functions.push_back(std::move(main_fn));
    }

    const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
    dump_verify_diagnostics(ver, "test_early_return_nested_with_lock");
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    // Assert local_early_return unlocks BEFORE destroy in IR!
    {
        const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
            *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
        CHECK(ir_o0.ok);
        const std::string fn_ir =
            extract_llvm_fn_ir(ir_o0.llvm_ir, "@\"__telos_internal_fn:local_early_return\"(");
        CHECK(!fn_ir.empty());
        const size_t unlock_pos = fn_ir.find("@pthread_mutex_unlock");
        const size_t destroy_pos = fn_ir.find("@pthread_mutex_destroy");
        CHECK(unlock_pos != std::string::npos);
        CHECK(destroy_pos != std::string::npos);
        CHECK(unlock_pos < destroy_pos);
    }

    // ORC LLJIT
    {
        const JitRunResult jit = TelosLlvmBackend::run_jit(
            *ver.verified, "run_nested_test", CodegenOptions{.opt_level = OptLevel::O2});
        CHECK(jit.ok);
        CHECK(jit.exit_value == 42);
    }

    // AOT linked ELF
    {
        TempDirGuard tmp("telos_t4_nested_ret");
        const std::string obj_path = (tmp.dir / "nested_ret.o").string();
        const std::string exe_path = (tmp.dir / "nested_ret").string();
        CHECK(TelosLlvmBackend::emit_object(*ver.verified, obj_path).ok);
        CHECK(TelosLlvmBackend::link_executable(obj_path, exe_path).ok);
        const ProcResult run = spawn_process({exe_path}, false);
        CHECK(run.spawned);
        CHECK(run.exit_code == 0);
    }
}

// ============================================================================
// Test 6: Fail-Closed Non-x86-64-Linux Target Triple Guard
// ============================================================================

void test_fail_closed_non_linux_target_triple() {
    using namespace telos;

    // 6a. Mutex / WithLock module
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "target_guard_mutex";
        mod.globals.push_back(GlobalDecl{
            "g:m", "g_m", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});

        FuncDecl fn;
        fn.id = "fn:touch";
        fn.name = "touch";
        fn.export_c = true;
        fn.effects = EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("g_m"), "g", {Stmt::Return{Expr::make_deref(Expr::make_var("g"))}}));
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        dump_verify_diagnostics(ver, "test_fail_closed_non_linux_target_triple (mutex)");
        CHECK(ver.ok);
        if (ver.verified.has_value()) {
            const CodegenResult darwin = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.target_triple = "aarch64-apple-darwin"});
            CHECK(!darwin.ok);
            CHECK(!darwin.error.empty());

            const CodegenResult win = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.target_triple = "x86_64-pc-windows-msvc"});
            CHECK(!win.ok);
            CHECK(!win.error.empty());

            const CodegenResult arm_linux = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.target_triple = "aarch64-unknown-linux-gnu"});
            CHECK(!arm_linux.ok);
            CHECK(!arm_linux.error.empty());

            const CodegenResult x86_linux = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.target_triple = "x86_64-unknown-linux-gnu"});
            CHECK(x86_linux.ok);
        }
    }

    // 6b. Spawn / Join module
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "target_guard_spawn";

        FuncDecl w;
        w.id = "fn:w";
        w.name = "w";
        w.ret_type = TelosType{TypeKind::I64};
        w.body.push_back(Stmt::Return{Expr::make_i64(7)});
        mod.functions.push_back(std::move(w));

        FuncDecl fn;
        fn.id = "fn:run";
        fn.name = "run";
        fn.export_c = true;
        fn.effects = EffectBits::Thread;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::I64}),
            Expr::make_spawn("fn:w")});
        fn.body.push_back(Stmt::Return{Expr::make_join("t")});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        dump_verify_diagnostics(ver, "test_fail_closed_non_linux_target_triple (spawn)");
        CHECK(ver.ok);
        if (ver.verified.has_value()) {
            const CodegenResult darwin = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.target_triple = "aarch64-apple-darwin"});
            CHECK(!darwin.ok);
            CHECK(!darwin.error.empty());

            const CodegenResult win = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.target_triple = "x86_64-pc-windows-msvc"});
            CHECK(!win.ok);
            CHECK(!win.error.empty());
        }
    }
}

// ============================================================================
// Test 7: Struct-Embedded Mutexes, atomic<bool>, Branching Spawn/Join & Const Global Struct Init
// ============================================================================

void test_advanced_concurrency_edge_cases() {
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 4;
    mod.module_name = "advanced_concurrency_edges";

    mod.structs.push_back(StructDecl{
        "CounterPair",
        {FieldDecl{"m1", TelosType::make_mutex(TelosType{TypeKind::I64})},
         FieldDecl{"m2", TelosType::make_mutex(TelosType{TypeKind::I64})}},
    });
    mod.structs.push_back(StructDecl{
        "Config",
        {FieldDecl{"a", TelosType{TypeKind::I64}},
         FieldDecl{"flag", TelosType{TypeKind::Bool}}},
    });

    // Global struct mutex with constant StructInit + Unary/Binary expressions
    mod.globals.push_back(GlobalDecl{
        "g:cfg",
        "g_cfg",
        TelosType::make_mutex(TelosType::make_struct("Config")),
        Expr::make_struct_init(
            "Config",
            {Expr::make_binary(BinaryOp::Add, Expr::make_i64(20), Expr::make_i64(22)),
             Expr::make_unary(UnaryOp::Not, Expr::make_bool(false))}),
    });

    // Global atomic<bool>
    mod.globals.push_back(GlobalDecl{
        "g:ready",
        "g_ready",
        TelosType::make_atomic(TelosType{TypeKind::Bool}),
        Expr::make_bool(false),
    });

    const TelosType ref_pair = TelosType::make_ref(TelosType::make_struct("CounterPair"));

    // fn bump_m1(p: ref<CounterPair>) -> void
    {
        FuncDecl fn;
        fn.id = "fn:bump_m1";
        fn.name = "bump_m1";
        fn.effects = EffectBits::Lock;
        fn.params = {ParamDecl{"p", ref_pair}};
        fn.ret_type = TelosType{TypeKind::Void};
        Stmt::If inc_if;
        inc_if.cond = Expr::make_binary(
            BinaryOp::Lt, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(1000));
        inc_if.then_body.push_back(Stmt::make_deref_assign(
            "g", Expr::make_binary(BinaryOp::Add, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(7))));
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_field_get(Expr::make_var("p"), "m1"), "g", {std::move(inc_if)}));
        mod.functions.push_back(std::move(fn));
    }

    // fn bump_m2(p: ref<CounterPair>) -> void
    {
        FuncDecl fn;
        fn.id = "fn:bump_m2";
        fn.name = "bump_m2";
        fn.effects = EffectBits::Lock;
        fn.params = {ParamDecl{"p", ref_pair}};
        fn.ret_type = TelosType{TypeKind::Void};
        Stmt::If inc_if;
        inc_if.cond = Expr::make_binary(
            BinaryOp::Lt, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(1000));
        inc_if.then_body.push_back(Stmt::make_deref_assign(
            "g", Expr::make_binary(BinaryOp::Add, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(13))));
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_field_get(Expr::make_var("p"), "m2"), "g", {std::move(inc_if)}));
        mod.functions.push_back(std::move(fn));
    }

    // Two workers with DIFFERENT arg counts returning i64 (tests field-0 result across If branches!)
    {
        FuncDecl w1;
        w1.id = "fn:w_one";
        w1.name = "w_one";
        w1.params = {ParamDecl{"x", TelosType{TypeKind::I64}}};
        w1.ret_type = TelosType{TypeKind::I64};
        w1.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("x"), Expr::make_i64(1000))));
        w1.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i64(10))});
        mod.functions.push_back(std::move(w1));

        FuncDecl w2;
        w2.id = "fn:w_two";
        w2.name = "w_two";
        w2.params = {
            ParamDecl{"x", TelosType{TypeKind::I64}},
            ParamDecl{"y", TelosType{TypeKind::I64}},
        };
        w2.ret_type = TelosType{TypeKind::I64};
        w2.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i64(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("x"), Expr::make_i64(1000))),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("y"), Expr::make_i64(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("y"), Expr::make_i64(1000)))));
        w2.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_var("y"))});
        mod.functions.push_back(std::move(w2));
    }

    // fn run_edges() -> i64
    // Expected: cfg.a (42) + (cfg.flag ? 1 : 0) (1) + (cas_ok ? 10 : 0) (10) +
    //           (ready_now ? 5 : 0) (5) + m1 (7) + m2 (13) + branch_join (30) = 108
    {
        FuncDecl fn;
        fn.id = "fn:run_edges";
        fn.name = "run_edges";
        fn.export_c = true;
        fn.effects = EffectBits::Lock | EffectBits::Thread;
        fn.ret_type = TelosType{TypeKind::I64};

        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I64}, Expr::make_i64(0)});

        // 1. Read g_cfg struct fields initialized via constant StructInit
        {
            Stmt::If add_a;
            add_a.cond = Expr::make_binary(
                BinaryOp::Eq, Expr::make_field_get(Expr::make_var("g"), "a"), Expr::make_i64(42));
            add_a.then_body.push_back(Stmt::Assign{"acc", Expr::make_i64(42)});
            Stmt::If add_f;
            add_f.cond = Expr::make_field_get(Expr::make_var("g"), "flag");
            add_f.then_body.push_back(Stmt::Assign{
                "acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i64(1))});
            fn.body.push_back(Stmt::make_with_lock(
                Expr::make_var("g_cfg"), "g", {std::move(add_a), std::move(add_f)}));
        }

        // 2. Test atomic<bool> CAS (false -> true) + atomic_load
        fn.body.push_back(Stmt::Let{
            "cas_ok", TelosType{TypeKind::Bool},
            Expr::make_atomic_cas(
                Expr::make_var("g_ready"),
                Expr::make_bool(false),
                Expr::make_bool(true),
                MemoryOrder::SeqCst,
                MemoryOrder::Acquire)});
        {
            Stmt::If c1;
            c1.cond = Expr::make_var("cas_ok");
            c1.then_body.push_back(Stmt::Assign{
                "acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i64(10))});
            fn.body.push_back(std::move(c1));
        }
        {
            Stmt::If c2;
            c2.cond = Expr::make_atomic_load(Expr::make_var("g_ready"), MemoryOrder::Acquire);
            c2.then_body.push_back(Stmt::Assign{
                "acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i64(5))});
            fn.body.push_back(std::move(c2));
        }

        // 3. Struct-embedded mutexes shared via ref<CounterPair> across 2 spawned threads
        fn.body.push_back(Stmt::Let{
            "pair", TelosType::make_struct("CounterPair"),
            Expr::make_struct_init(
                "CounterPair",
                {Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0)),
                 Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0))})});
        fn.body.push_back(Stmt::Let{
            "tp1", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:bump_m1", {Expr::make_borrow("pair")})});
        fn.body.push_back(Stmt::Let{
            "tp2", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:bump_m2", {Expr::make_borrow("pair")})});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("tp1")});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("tp2")});

        fn.body.push_back(Stmt::Let{"v1", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::Let{"v2", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_field_get(Expr::make_var("pair"), "m1"),
            "g1",
            {Stmt::Assign{"v1", Expr::make_deref(Expr::make_var("g1"))}}));
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_field_get(Expr::make_var("pair"), "m2"),
            "g2",
            {Stmt::Assign{"v2", Expr::make_deref(Expr::make_var("g2"))}}));

        // 4. Branching Spawn with different arg counts -> unified Join via field-0 offset!
        fn.body.push_back(Stmt::Let{
            "tb", TelosType::make_thread_handle(TelosType{TypeKind::I64}), std::nullopt});
        {
            Stmt::If br;
            br.cond = Expr::make_var("cas_ok");
            br.then_body.push_back(Stmt::Assign{
                "tb", Expr::make_spawn("fn:w_two", {Expr::make_i64(11), Expr::make_i64(19)})});
            br.else_body.push_back(Stmt::Assign{
                "tb", Expr::make_spawn("fn:w_one", {Expr::make_i64(5)})});
            fn.body.push_back(std::move(br));
        }
        fn.body.push_back(Stmt::Let{"jb", TelosType{TypeKind::I64}, Expr::make_join("tb")});

        Stmt::If fin;
        fin.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("v1"), Expr::make_i64(7)),
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("v2"), Expr::make_i64(13))),
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("jb"), Expr::make_i64(30)));
        fin.then_body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i64(50))});
        fn.body.push_back(std::move(fin));
        fn.body.push_back(Stmt::Return{Expr::make_i64(-1)});
        mod.functions.push_back(std::move(fn));
    }

    const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
    dump_verify_diagnostics(ver, "test_advanced_concurrency_edge_cases");
    CHECK(ver.ok);
    CHECK(ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const JitRunResult jit = TelosLlvmBackend::run_jit(
        *ver.verified, "run_edges", CodegenOptions{.opt_level = OptLevel::O2});
    if (!jit.ok) {
        std::cerr << "[JIT FAIL] test_advanced_concurrency_edge_cases: " << jit.error << "\n";
    }
    CHECK(jit.ok);
    CHECK(jit.exit_value == 108);
}

// ============================================================================
// Test 8: Stage-2 Review Regressions (No Racy Place Loads, Trap, Pure Attrs,
//         Temp Drops, SRet/Box Spawn/Join, While Spawn/Join, Const Init & C ABI)
// ============================================================================

void test_review_regressions() {
    using namespace telos;

    // 8a. slice_index on buf<atomic<i64>> and buf<mutex<i64>>:
    //     ZERO non-atomic load of atomic<i64> or pthread_mutex_t in -O0 IR, + 2-thread execution!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "slice_index_sync_places";

        // fn bump_atomic_elem(s: slice<atomic<i64>>) -> void
        {
            FuncDecl fn;
            fn.id = "fn:bump_atomic_elem";
            fn.name = "bump_atomic_elem";
            fn.effects = EffectBits::Lock;
            fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType::make_atomic(TelosType{TypeKind::I64}))}};
            fn.ret_type = TelosType{TypeKind::Void};
            fn.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::Gte, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(2)));
            fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
            std::vector<Expr> invs{Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_i64(5000)))};
            std::vector<Stmt> body{
                Stmt::ExprStmt{Expr::make_atomic_fetch_add(
                    Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0)),
                    Expr::make_i64(1),
                    MemoryOrder::AcqRel)},
                Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))},
            };
            fn.body.push_back(Stmt::make_while(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_i64(5000)),
                std::move(invs),
                Expr::make_binary(BinaryOp::Sub, Expr::make_i64(5000), Expr::make_var("i")),
                std::move(body)));
            mod.functions.push_back(std::move(fn));
        }

        // fn bump_mutex_elem(s: slice<mutex<i64>>) -> void
        {
            FuncDecl fn;
            fn.id = "fn:bump_mutex_elem";
            fn.name = "bump_mutex_elem";
            fn.effects = EffectBits::Lock;
            fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType::make_mutex(TelosType{TypeKind::I64}))}};
            fn.ret_type = TelosType{TypeKind::Void};
            fn.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::Gte, Expr::make_slice_len(Expr::make_var("s")), Expr::make_i64(2)));
            fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
            std::vector<Expr> invs{Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_i64(5000)))};
            Stmt::If inc_if;
            inc_if.cond = Expr::make_binary(
                BinaryOp::Lt, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(1000000));
            inc_if.then_body.push_back(Stmt::make_deref_assign(
                "g", Expr::make_binary(BinaryOp::Add, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(1))));
            std::vector<Stmt> body{
                Stmt::make_with_lock(
                    Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(1)),
                    "g",
                    {std::move(inc_if)}),
                Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))},
            };
            fn.body.push_back(Stmt::make_while(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_i64(5000)),
                std::move(invs),
                Expr::make_binary(BinaryOp::Sub, Expr::make_i64(5000), Expr::make_var("i")),
                std::move(body)));
            mod.functions.push_back(std::move(fn));
        }

        // fn run_slice_sync() -> i64  (returns 10000 + 10000 = 20000)
        {
            FuncDecl fn;
            fn.id = "fn:run_slice_sync";
            fn.name = "run_slice_sync";
            fn.export_c = true;
            fn.effects = EffectBits::Alloc | EffectBits::Lock | EffectBits::Thread;
            fn.ret_type = TelosType{TypeKind::I64};

            std::vector<Stmt> inner_ok;
            inner_ok.push_back(Stmt::make_slice_set(
                "bm", Expr::make_i64(0), Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0))));
            inner_ok.push_back(Stmt::make_slice_set(
                "bm", Expr::make_i64(1), Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0))));
            inner_ok.push_back(Stmt::make_slice_set(
                "ba", Expr::make_i64(0), Expr::make_atomic_new(TelosType{TypeKind::I64}, Expr::make_i64(0))));
            inner_ok.push_back(Stmt::make_slice_set(
                "ba", Expr::make_i64(1), Expr::make_atomic_new(TelosType{TypeKind::I64}, Expr::make_i64(0))));

            inner_ok.push_back(Stmt::Let{
                "ta1", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
                Expr::make_spawn("fn:bump_atomic_elem", {Expr::make_buf_as_slice("ba")})});
            inner_ok.push_back(Stmt::Let{
                "ta2", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
                Expr::make_spawn("fn:bump_atomic_elem", {Expr::make_buf_as_slice("ba")})});
            inner_ok.push_back(Stmt::Let{
                "tm1", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
                Expr::make_spawn("fn:bump_mutex_elem", {Expr::make_buf_as_slice("bm")})});
            inner_ok.push_back(Stmt::Let{
                "tm2", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
                Expr::make_spawn("fn:bump_mutex_elem", {Expr::make_buf_as_slice("bm")})});
            inner_ok.push_back(Stmt::ExprStmt{Expr::make_join("ta1")});
            inner_ok.push_back(Stmt::ExprStmt{Expr::make_join("ta2")});
            inner_ok.push_back(Stmt::ExprStmt{Expr::make_join("tm1")});
            inner_ok.push_back(Stmt::ExprStmt{Expr::make_join("tm2")});

            inner_ok.push_back(Stmt::Let{
                "va", TelosType{TypeKind::I64},
                Expr::make_atomic_load(
                    Expr::make_slice_index(Expr::make_var("ba"), Expr::make_i64(0)),
                    MemoryOrder::SeqCst)});
            inner_ok.push_back(Stmt::Let{"vm", TelosType{TypeKind::I64}, Expr::make_i64(0)});
            inner_ok.push_back(Stmt::make_with_lock(
                Expr::make_slice_index(Expr::make_var("bm"), Expr::make_i64(1)),
                "g",
                {Stmt::Assign{"vm", Expr::make_deref(Expr::make_var("g"))}}));
            Stmt::If ok_if;
            ok_if.cond = Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("va"), Expr::make_i64(10000)),
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("vm"), Expr::make_i64(10000)));
            ok_if.then_body.push_back(Stmt::Return{
                Expr::make_binary(BinaryOp::Add, Expr::make_var("va"), Expr::make_var("vm"))});
            inner_ok.push_back(std::move(ok_if));
            inner_ok.push_back(Stmt::Return{Expr::make_i64(-1)});

            std::vector<Stmt> outer_ok;
            outer_ok.push_back(Stmt::make_match(
                Expr::make_buf_alloc(TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(2)),
                {MatchArm{"Ok", "bm", std::move(inner_ok)},
                 MatchArm{"Err", "e2", {Stmt::Return{Expr::make_i64(-2)}}}}));

            fn.body.push_back(Stmt::make_match(
                Expr::make_buf_alloc(TelosType::make_atomic(TelosType{TypeKind::I64}), Expr::make_i64(2)),
                {MatchArm{"Ok", "ba", std::move(outer_ok)},
                 MatchArm{"Err", "e1", {Stmt::Return{Expr::make_i64(-3)}}}}));
            mod.functions.push_back(std::move(fn));
        }

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        dump_verify_diagnostics(ver, "test_review_regressions 8a");
        CHECK(ver.ok);
        if (ver.verified.has_value()) {
            const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
            CHECK(ir_o0.ok);
            const std::string a_ir =
                extract_llvm_fn_ir(ir_o0.llvm_ir, "@\"__telos_internal_fn:bump_atomic_elem\"(");
            const std::string m_ir =
                extract_llvm_fn_ir(ir_o0.llvm_ir, "@\"__telos_internal_fn:bump_mutex_elem\"(");
            CHECK(!a_ir.empty());
            CHECK(!m_ir.empty());
            // Must NOT emit non-atomic load of the slice element!
            CHECK(a_ir.find("slice.elem = load") == std::string::npos);
            CHECK(m_ir.find("load %telos.mutex.i64") == std::string::npos);
            CHECK(a_ir.find("atomicrmw add") != std::string::npos);

            const JitRunResult jit = TelosLlvmBackend::run_jit(
                *ver.verified, "run_slice_sync", CodegenOptions{.opt_level = OptLevel::O2});
            CHECK(jit.ok);
            CHECK(jit.exit_value == 20000);
        }
    }

    // 8b. Concurrent sibling FieldGet (`s.id`) on struct Shared { m: mutex<i64>; id: i64; }
    //     while a child thread locks `s.m`: ZERO whole-struct `load %struct.Shared` in -O0 IR!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "sibling_field_get_no_whole_load";
        mod.structs.push_back(StructDecl{
            "Shared",
            {FieldDecl{"m", TelosType::make_mutex(TelosType{TypeKind::I64})},
             FieldDecl{"id", TelosType{TypeKind::I64}}},
        });

        const TelosType ref_shared = TelosType::make_ref(TelosType::make_struct("Shared"));

        FuncDecl locker;
        locker.id = "fn:locker";
        locker.name = "locker";
        locker.effects = EffectBits::Lock;
        locker.params = {ParamDecl{"s", ref_shared}};
        locker.ret_type = TelosType{TypeKind::Void};
        locker.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        std::vector<Expr> invs{Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_i64(5000)))};
        Stmt::If inc_if;
        inc_if.cond = Expr::make_binary(
            BinaryOp::Lt, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(1000000));
        inc_if.then_body.push_back(Stmt::make_deref_assign(
            "g", Expr::make_binary(BinaryOp::Add, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(1))));
        locker.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_i64(5000)),
            std::move(invs),
            Expr::make_binary(BinaryOp::Sub, Expr::make_i64(5000), Expr::make_var("i")),
            {Stmt::make_with_lock(
                 Expr::make_field_get(Expr::make_var("s"), "m"), "g", {std::move(inc_if)}),
             Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))}}));
        mod.functions.push_back(std::move(locker));

        FuncDecl reader;
        reader.id = "fn:read_id";
        reader.name = "read_id";
        reader.params = {ParamDecl{"s", ref_shared}};
        reader.ret_type = TelosType{TypeKind::I64};
        reader.body.push_back(Stmt::Return{Expr::make_field_get(Expr::make_var("s"), "id")});
        mod.functions.push_back(std::move(reader));

        FuncDecl run_fn;
        run_fn.id = "fn:run_sibling";
        run_fn.name = "run_sibling";
        run_fn.export_c = true;
        run_fn.effects = EffectBits::Lock | EffectBits::Thread;
        run_fn.ret_type = TelosType{TypeKind::I64};
        run_fn.body.push_back(Stmt::Let{
            "sh", TelosType::make_struct("Shared"),
            Expr::make_struct_init(
                "Shared",
                {Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0)),
                 Expr::make_i64(777)})});
        run_fn.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:locker", {Expr::make_borrow("sh")})});
        // Read sibling field `sh.id` directly AND via `read_id(borrow(sh))` while child locks `sh.m`!
        run_fn.body.push_back(Stmt::Let{
            "id1", TelosType{TypeKind::I64}, Expr::make_field_get(Expr::make_var("sh"), "id")});
        run_fn.body.push_back(Stmt::Let{
            "id2", TelosType{TypeKind::I64},
            Expr::make_call("fn:read_id", {Expr::make_borrow("sh")})});
        run_fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t")});
        run_fn.body.push_back(Stmt::Let{"cnt", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        run_fn.body.push_back(Stmt::make_with_lock(
            Expr::make_field_get(Expr::make_var("sh"), "m"),
            "g",
            {Stmt::Assign{"cnt", Expr::make_deref(Expr::make_var("g"))}}));
        Stmt::If ok_if;
        ok_if.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("id1"), Expr::make_i64(777)),
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("id2"), Expr::make_i64(777))),
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("cnt"), Expr::make_i64(5000)));
        ok_if.then_body.push_back(Stmt::Return{Expr::make_i64(5777)});
        run_fn.body.push_back(std::move(ok_if));
        run_fn.body.push_back(Stmt::Return{Expr::make_i64(-1)});
        mod.functions.push_back(std::move(run_fn));

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        dump_verify_diagnostics(ver, "test_review_regressions 8b");
        CHECK(ver.ok);
        if (ver.verified.has_value()) {
            const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
            CHECK(ir_o0.ok);
            const std::string read_ir =
                extract_llvm_fn_ir(ir_o0.llvm_ir, "@\"__telos_internal_fn:read_id\"(");
            const std::string run_ir = extract_llvm_fn_ir(ir_o0.llvm_ir, "@run_sibling(");
            CHECK(!read_ir.empty());
            CHECK(!run_ir.empty());
            CHECK(read_ir.find("load %struct.Shared") == std::string::npos);
            // `run_sibling` has only the single StructInit load into `sh`, NEVER a FieldGet load of %struct.Shared!
            const size_t first_load = run_ir.find("load %struct.Shared");
            const size_t second_load =
                (first_load == std::string::npos)
                    ? std::string::npos
                    : run_ir.find("load %struct.Shared", first_load + 1);
            CHECK(second_load == std::string::npos);

            const JitRunResult jit = TelosLlvmBackend::run_jit(
                *ver.verified, "run_sibling", CodegenOptions{.opt_level = OptLevel::O2});
            CHECK(jit.ok);
            CHECK(jit.exit_value == 5777);
        }
    }

    // 8c. Spawn/Join moving Box<i64> in, returning Box<i64>, returning >16B SRet struct,
    //     discarding droppable join(t) in ExprStmt, AND 8d. Spawn+Join inside a While loop (8 iters)
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "spawn_box_sret_and_while";
        mod.structs.push_back(StructDecl{
            "Big4",
            {FieldDecl{"a", TelosType{TypeKind::I64}},
             FieldDecl{"b", TelosType{TypeKind::I64}},
             FieldDecl{"c", TelosType{TypeKind::I64}},
             FieldDecl{"d", TelosType{TypeKind::I64}}},
        });

        // fn double_box(bx: box<i64>) -> box<i64>
        {
            FuncDecl fn;
            fn.id = "fn:double_box";
            fn.name = "double_box";
            fn.params = {ParamDecl{"bx", TelosType::make_box(TelosType{TypeKind::I64})}};
            fn.ret_type = TelosType::make_box(TelosType{TypeKind::I64});
            Stmt::If bound;
            bound.cond = Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_deref(Expr::make_var("bx")), Expr::make_i64(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_deref(Expr::make_var("bx")), Expr::make_i64(1000)));
            bound.then_body.push_back(Stmt::make_deref_assign(
                "bx", Expr::make_binary(BinaryOp::Mul, Expr::make_deref(Expr::make_var("bx")), Expr::make_i64(2))));
            fn.body.push_back(std::move(bound));
            fn.body.push_back(Stmt::Return{Expr::make_var("bx")});
            mod.functions.push_back(std::move(fn));
        }

        // fn make_big4(x: i64) -> Big4  (32 bytes -> SRet!)
        {
            FuncDecl fn;
            fn.id = "fn:make_big4";
            fn.name = "make_big4";
            fn.params = {ParamDecl{"x", TelosType{TypeKind::I64}}};
            fn.ret_type = TelosType::make_struct("Big4");
            fn.requires_exprs.push_back(Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i64(0)),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("x"), Expr::make_i64(100))));
            fn.body.push_back(Stmt::Return{Expr::make_struct_init(
                "Big4",
                {Expr::make_var("x"),
                 Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i64(1)),
                 Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i64(2)),
                 Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i64(3))})});
            mod.functions.push_back(std::move(fn));
        }

        // fn id_worker(x: i64) -> i64
        {
            FuncDecl fn;
            fn.id = "fn:id_worker";
            fn.name = "id_worker";
            fn.params = {ParamDecl{"x", TelosType{TypeKind::I64}}};
            fn.ret_type = TelosType{TypeKind::I64};
            fn.body.push_back(Stmt::Return{Expr::make_var("x")});
            mod.functions.push_back(std::move(fn));
        }

        // fn run_box_sret_while() -> i64
        // box: 21*2=42, big4(10): 10+11+12+13=46, while(0..8): 0+..+7=28 -> total = 116!
        {
            FuncDecl fn;
            fn.id = "fn:run_box_sret_while";
            fn.name = "run_box_sret_while";
            fn.export_c = true;
            fn.effects = EffectBits::Alloc | EffectBits::Thread;
            fn.ret_type = TelosType{TypeKind::I64};

            std::vector<Stmt> ok2_body;
            // Move b1 into child thread and receive returned box b_out
            ok2_body.push_back(Stmt::Let{
                "tb1", TelosType::make_thread_handle(TelosType::make_box(TelosType{TypeKind::I64})),
                Expr::make_spawn("fn:double_box", {Expr::make_var("b1")})});
            // Move b2 into child thread and DISCARD returned box via ExprStmt (must free cleanly!)
            ok2_body.push_back(Stmt::Let{
                "tb2", TelosType::make_thread_handle(TelosType::make_box(TelosType{TypeKind::I64})),
                Expr::make_spawn("fn:double_box", {Expr::make_var("b2")})});
            // Spawn SRet 32-byte Big4 worker
            ok2_body.push_back(Stmt::Let{
                "tsret", TelosType::make_thread_handle(TelosType::make_struct("Big4")),
                Expr::make_spawn("fn:make_big4", {Expr::make_i64(10)})});
            ok2_body.push_back(Stmt::Let{
                "b_out", TelosType::make_box(TelosType{TypeKind::I64}), Expr::make_join("tb1")});
            ok2_body.push_back(Stmt::ExprStmt{Expr::make_join("tb2")});
            ok2_body.push_back(Stmt::Let{
                "big", TelosType::make_struct("Big4"), Expr::make_join("tsret")});

            // 8d. While loop with spawn + join reusing stack packet across 8 iterations
            ok2_body.push_back(Stmt::Let{"loop_sum", TelosType{TypeKind::I64}, Expr::make_i64(0)});
            ok2_body.push_back(Stmt::Let{"k", TelosType{TypeKind::I64}, Expr::make_i64(0)});
            std::vector<Expr> w_invs{Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("k")),
                    Expr::make_binary(BinaryOp::Lte, Expr::make_var("k"), Expr::make_i64(8))),
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(BinaryOp::Gte, Expr::make_var("loop_sum"), Expr::make_i64(0)),
                    Expr::make_binary(BinaryOp::Lte, Expr::make_var("loop_sum"), Expr::make_i64(1000))))};
            Stmt::If add_w;
            add_w.cond = Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(BinaryOp::Gte, Expr::make_var("rv"), Expr::make_i64(0)),
                    Expr::make_binary(BinaryOp::Lte, Expr::make_var("rv"), Expr::make_i64(100))),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("loop_sum"), Expr::make_i64(900)));
            add_w.then_body.push_back(Stmt::Assign{
                "loop_sum",
                Expr::make_binary(BinaryOp::Add, Expr::make_var("loop_sum"), Expr::make_var("rv"))});
            ok2_body.push_back(Stmt::make_while(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("k"), Expr::make_i64(8)),
                std::move(w_invs),
                Expr::make_binary(BinaryOp::Sub, Expr::make_i64(8), Expr::make_var("k")),
                {Stmt::Let{
                     "tw", TelosType::make_thread_handle(TelosType{TypeKind::I64}),
                     Expr::make_spawn("fn:id_worker", {Expr::make_var("k")})},
                 Stmt::Let{"rv", TelosType{TypeKind::I64}, Expr::make_join("tw")},
                 std::move(add_w),
                 Stmt::Assign{"k", Expr::make_binary(BinaryOp::Add, Expr::make_var("k"), Expr::make_i64(1))}}));

            ok2_body.push_back(Stmt::Let{
                "vb", TelosType{TypeKind::I64}, Expr::make_deref(Expr::make_var("b_out"))});
            Stmt::If ok_all;
            ok_all.cond = Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(BinaryOp::Eq, Expr::make_var("vb"), Expr::make_i64(42)),
                    Expr::make_binary(BinaryOp::Eq, Expr::make_var("loop_sum"), Expr::make_i64(28))),
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(
                        BinaryOp::And,
                        Expr::make_binary(BinaryOp::Eq, Expr::make_field_get(Expr::make_var("big"), "a"), Expr::make_i64(10)),
                        Expr::make_binary(BinaryOp::Eq, Expr::make_field_get(Expr::make_var("big"), "b"), Expr::make_i64(11))),
                    Expr::make_binary(
                        BinaryOp::And,
                        Expr::make_binary(BinaryOp::Eq, Expr::make_field_get(Expr::make_var("big"), "c"), Expr::make_i64(12)),
                        Expr::make_binary(BinaryOp::Eq, Expr::make_field_get(Expr::make_var("big"), "d"), Expr::make_i64(13)))));
            ok_all.then_body.push_back(Stmt::Return{Expr::make_i64(116)});
            ok2_body.push_back(std::move(ok_all));
            ok2_body.push_back(Stmt::Return{Expr::make_i64(-1)});

            std::vector<Stmt> ok1_body;
            ok1_body.push_back(Stmt::make_match(
                Expr::make_box_new(TelosType{TypeKind::I64}, Expr::make_i64(99)),
                {MatchArm{"Ok", "b2", std::move(ok2_body)},
                 MatchArm{"Err", "e2", {Stmt::Return{Expr::make_i64(-2)}}}}));

            fn.body.push_back(Stmt::make_match(
                Expr::make_box_new(TelosType{TypeKind::I64}, Expr::make_i64(21)),
                {MatchArm{"Ok", "b1", std::move(ok1_body)},
                 MatchArm{"Err", "e1", {Stmt::Return{Expr::make_i64(-3)}}}}));
            mod.functions.push_back(std::move(fn));
        }

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        dump_verify_diagnostics(ver, "test_review_regressions 8c/8d");
        CHECK(ver.ok);
        if (ver.verified.has_value()) {
            const JitRunResult jit = TelosLlvmBackend::run_jit(
                *ver.verified, "run_box_sret_while", CodegenOptions{.opt_level = OptLevel::O2});
            CHECK(jit.ok);
            CHECK(jit.exit_value == 116);
        }
    }

    // 8e. Early Return inside with_lock(mutex_new(42), g):
    //     unlock MUST precede destroy in IR, and executes returning 42!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "temp_mutex_early_return";

        FuncDecl fn;
        fn.id = "fn:temp_mtx_ret";
        fn.name = "temp_mtx_ret";
        fn.export_c = true;
        fn.effects = EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(42)),
            "g",
            {Stmt::Return{Expr::make_deref(Expr::make_var("g"))}}));
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        dump_verify_diagnostics(ver, "test_review_regressions 8e");
        CHECK(ver.ok);
        if (ver.verified.has_value()) {
            const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
            CHECK(ir_o0.ok);
            const std::string fn_ir = extract_llvm_fn_ir(ir_o0.llvm_ir, "@temp_mtx_ret(");
            CHECK(!fn_ir.empty());
            const size_t unlock_pos = fn_ir.find("@pthread_mutex_unlock");
            const size_t destroy_pos = fn_ir.find("@pthread_mutex_destroy");
            CHECK(unlock_pos != std::string::npos);
            CHECK(destroy_pos != std::string::npos);
            CHECK(unlock_pos < destroy_pos);

            const JitRunResult jit = TelosLlvmBackend::run_jit(
                *ver.verified, "temp_mtx_ret", CodegenOptions{.opt_level = OptLevel::O2});
            CHECK(jit.ok);
            CHECK(jit.exit_value == 42);
        }
    }

    // 8f. Pure function creating & dropping local mutex<i64> MUST NOT get memory(none)/memory(read)!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "pure_local_mutex_no_readonly_attr";

        FuncDecl helper;
        helper.id = "fn:pure_mk_mtx";
        helper.name = "pure_mk_mtx";
        helper.export_c = true;
        helper.effects = EffectBits::Pure;
        helper.ret_type = TelosType{TypeKind::I64};
        helper.body.push_back(Stmt::Let{
            "m", TelosType::make_mutex(TelosType{TypeKind::I64}),
            Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(1))});
        helper.body.push_back(Stmt::Return{Expr::make_i64(7)});
        mod.functions.push_back(std::move(helper));

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        dump_verify_diagnostics(ver, "test_review_regressions 8f");
        CHECK(ver.ok);
        if (ver.verified.has_value()) {
            const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
            CHECK(ir_o0.ok);
            CHECK(ir_o0.llvm_ir.find("memory(none)") == std::string::npos);
            CHECK(ir_o0.llvm_ir.find("memory(read)") == std::string::npos);
            const JitRunResult jit = TelosLlvmBackend::run_jit(
                *ver.verified, "pure_mk_mtx", CodegenOptions{.opt_level = OptLevel::O2});
            CHECK(jit.ok);
            CHECK(jit.exit_value == 7);
        }
    }

    // 8g. GlobalDecl const init: Cast/float/OkExpr succeeds; INT32_MAX+1 & INT32_MIN/-1 fail closed!
    {
        // Valid: Cast + float + OkExpr
        TelosModule ok_mod;
        ok_mod.ir_version = 4;
        ok_mod.module_name = "const_init_valid";
        ok_mod.globals.push_back(GlobalDecl{
            "g:res",
            "g_res",
            TelosType::make_mutex(TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32})),
            Expr::make_ok(
                TelosType{TypeKind::I64},
                TelosType{TypeKind::I32},
                Expr::make_cast(
                    TelosType{TypeKind::I64},
                    Expr::make_binary(BinaryOp::Add, Expr::make_f64(40.5), Expr::make_f64(1.5))))});
        FuncDecl fn;
        fn.id = "fn:read_res";
        fn.name = "read_res";
        fn.export_c = true;
        fn.effects = EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("g_res"),
            "g",
            {Stmt::make_match(
                Expr::make_deref(Expr::make_var("g")),
                {MatchArm{"Ok", "v", {Stmt::Return{Expr::make_var("v")}}},
                 MatchArm{"Err", "e", {Stmt::Return{Expr::make_i64(-1)}}}})}));
        ok_mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome ok_ver = TelosVerifier::verify(ok_mod);
        dump_verify_diagnostics(ok_ver, "test_review_regressions 8g valid");
        CHECK(ok_ver.ok);
        if (ok_ver.verified.has_value()) {
            const JitRunResult jit = TelosLlvmBackend::run_jit(
                *ok_ver.verified, "read_res", CodegenOptions{.opt_level = OptLevel::O2});
            CHECK(jit.ok);
            CHECK(jit.exit_value == 42);
        }

        // Invalid: INT32_MAX + 1 signed overflow -> emit_ir fails closed!
        {
            TelosModule ovf_mod;
            ovf_mod.ir_version = 4;
            ovf_mod.module_name = "const_init_signed_ovf";
            ovf_mod.globals.push_back(GlobalDecl{
                "g:bad_add",
                "g_bad_add",
                TelosType::make_atomic(TelosType{TypeKind::I32}),
                Expr::make_binary(BinaryOp::Add, Expr::make_i32(2147483647), Expr::make_i32(1))});
            FuncDecl f;
            f.id = "fn:dummy";
            f.name = "dummy";
            f.export_c = true;
            f.ret_type = TelosType{TypeKind::I32};
            f.body.push_back(Stmt::Return{Expr::make_i32(0)});
            ovf_mod.functions.push_back(std::move(f));

            const TelosVerifyOutcome v = TelosVerifier::verify(ovf_mod);
            CHECK(v.ok);
            if (v.verified.has_value()) {
                const CodegenResult r = TelosLlvmBackend::emit_ir(*v.verified);
                CHECK(!r.ok);
                CHECK(!r.error.empty());
            }
        }

        // Invalid: INT32_MIN / -1 signed division overflow -> emit_ir fails closed!
        {
            TelosModule div_mod;
            div_mod.ir_version = 4;
            div_mod.module_name = "const_init_div_ovf";
            div_mod.globals.push_back(GlobalDecl{
                "g:bad_div",
                "g_bad_div",
                TelosType::make_atomic(TelosType{TypeKind::I32}),
                Expr::make_binary(
                    BinaryOp::Div,
                    Expr::make_i32(static_cast<int32_t>(-2147483647 - 1)),
                    Expr::make_i32(-1))});
            FuncDecl f;
            f.id = "fn:dummy";
            f.name = "dummy";
            f.export_c = true;
            f.ret_type = TelosType{TypeKind::I32};
            f.body.push_back(Stmt::Return{Expr::make_i32(0)});
            div_mod.functions.push_back(std::move(f));

            const TelosVerifyOutcome v = TelosVerifier::verify(div_mod);
            CHECK(v.ok);
            if (v.verified.has_value()) {
                const CodegenResult r = TelosLlvmBackend::emit_ir(*v.verified);
                CHECK(!r.ok);
                CHECK(!r.error.empty());
            }
        }
    }

    // 8h. Local mutex<box<i64>> drops inner box (@free) + destroys mutex (@pthread_mutex_destroy),
    //     AND export_c by-value Mutex/Atomic fails closed cleanly!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "mutex_box_drop";
        FuncDecl fn;
        fn.id = "fn:drop_mtx_box";
        fn.name = "drop_mtx_box";
        fn.export_c = true;
        fn.effects = EffectBits::Alloc | EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::make_match(
            Expr::make_box_new(TelosType{TypeKind::I64}, Expr::make_i64(55)),
            {MatchArm{
                 "Ok",
                 "bx",
                 {Stmt::Let{
                      "mb",
                      TelosType::make_mutex(TelosType::make_box(TelosType{TypeKind::I64})),
                      Expr::make_mutex_new(
                          TelosType::make_box(TelosType{TypeKind::I64}), Expr::make_var("bx"))},
                  Stmt::Let{"val", TelosType{TypeKind::I64}, Expr::make_i64(0)},
                  Stmt::make_with_lock(
                      Expr::make_var("mb"),
                      "g",
                      {Stmt::Assign{"val", Expr::make_deref(Expr::make_deref(Expr::make_var("g")))}}),
                  Stmt::Return{Expr::make_var("val")}}},
             MatchArm{"Err", "e", {Stmt::Return{Expr::make_i64(-1)}}}}));
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        dump_verify_diagnostics(ver, "test_review_regressions 8h mutex<box>");
        CHECK(ver.ok);
        if (ver.verified.has_value()) {
            const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
            CHECK(ir_o0.ok);
            const std::string fn_ir = extract_llvm_fn_ir(ir_o0.llvm_ir, "@drop_mtx_box(");
            CHECK(fn_ir.find("@free") != std::string::npos);
            CHECK(fn_ir.find("@pthread_mutex_destroy") != std::string::npos);
            const JitRunResult jit = TelosLlvmBackend::run_jit(
                *ver.verified, "drop_mtx_box", CodegenOptions{.opt_level = OptLevel::O2});
            CHECK(jit.ok);
            CHECK(jit.exit_value == 55);
        }

        // export_c returning Mutex<i64> by value fails closed!
        TelosModule bad_abi;
        bad_abi.ir_version = 4;
        bad_abi.module_name = "export_c_byval_mutex";
        FuncDecl bf;
        bf.id = "fn:mk_mtx";
        bf.name = "mk_mtx";
        bf.export_c = true;
        bf.ret_type = TelosType::make_mutex(TelosType{TypeKind::I64});
        bf.body.push_back(Stmt::Return{
            Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0))});
        bad_abi.functions.push_back(std::move(bf));

        const TelosVerifyOutcome bad_v = TelosVerifier::verify(bad_abi);
        CHECK(bad_v.ok);
        if (bad_v.verified.has_value()) {
            const CodegenResult r = TelosLlvmBackend::emit_ir(*bad_v.verified);
            CHECK(!r.ok);
            CHECK(!r.error.empty());
        }
    }

    // 8i. Rvalue nested projections & Box rvalue place_ptr ordering:
    //     `make_outer().inner.a`, `(*make_box_point()).x`, and `with_lock(*make_box_mutex(), g)`!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "rvalue_nested_and_box_place";
        mod.structs.push_back(StructDecl{
            "Inner",
            {FieldDecl{"a", TelosType{TypeKind::I64}}, FieldDecl{"b", TelosType{TypeKind::I64}}},
        });
        mod.structs.push_back(StructDecl{
            "Outer",
            {FieldDecl{"inner", TelosType::make_struct("Inner")}},
        });

        FuncDecl mk_outer;
        mk_outer.id = "fn:make_outer";
        mk_outer.name = "make_outer";
        mk_outer.ret_type = TelosType::make_struct("Outer");
        mk_outer.body.push_back(Stmt::Return{Expr::make_struct_init(
            "Outer",
            {Expr::make_struct_init("Inner", {Expr::make_i64(17), Expr::make_i64(3)})})});
        mod.functions.push_back(std::move(mk_outer));

        FuncDecl id_box_pt;
        id_box_pt.id = "fn:id_box_pt";
        id_box_pt.name = "id_box_pt";
        id_box_pt.params = {ParamDecl{"b", TelosType::make_box(TelosType::make_struct("Inner"))}};
        id_box_pt.ret_type = TelosType::make_box(TelosType::make_struct("Inner"));
        id_box_pt.body.push_back(Stmt::Return{Expr::make_var("b")});
        mod.functions.push_back(std::move(id_box_pt));

        FuncDecl id_box_mtx;
        id_box_mtx.id = "fn:id_box_mtx";
        id_box_mtx.name = "id_box_mtx";
        id_box_mtx.params = {
            ParamDecl{"bm", TelosType::make_box(TelosType::make_mutex(TelosType{TypeKind::I64}))}};
        id_box_mtx.ret_type = TelosType::make_box(TelosType::make_mutex(TelosType{TypeKind::I64}));
        id_box_mtx.body.push_back(Stmt::Return{Expr::make_var("bm")});
        mod.functions.push_back(std::move(id_box_mtx));

        // fn run_rvalue_places() -> i64: 17 + 25 + 58 = 100!
        FuncDecl run_fn;
        run_fn.id = "fn:run_rvalue_places";
        run_fn.name = "run_rvalue_places";
        run_fn.export_c = true;
        run_fn.effects = EffectBits::Alloc | EffectBits::Lock;
        run_fn.ret_type = TelosType{TypeKind::I64};

        // 1) make_outer().inner.a == 17
        run_fn.body.push_back(Stmt::Let{
            "v1",
            TelosType{TypeKind::I64},
            Expr::make_field_get(
                Expr::make_field_get(Expr::make_call("fn:make_outer"), "inner"), "a")});

        // 2) (*id_box_pt(b)).a == 25, 3) with_lock(*id_box_mtx(bm), g) { return 100; }
        Stmt::If ok_if;
        ok_if.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("v1"), Expr::make_i64(17)),
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("v2"), Expr::make_i64(25))),
            Expr::make_binary(BinaryOp::Eq, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(58)));
        ok_if.then_body.push_back(Stmt::Return{Expr::make_i64(100)});

        std::vector<Stmt> ok_bm;
        ok_bm.push_back(Stmt::make_with_lock(
            Expr::make_deref(Expr::make_call("fn:id_box_mtx", {Expr::make_var("bm")})),
            "g",
            {std::move(ok_if)}));
        ok_bm.push_back(Stmt::Return{Expr::make_i64(-1)});

        std::vector<Stmt> ok_b;
        ok_b.push_back(Stmt::Let{
            "v2",
            TelosType{TypeKind::I64},
            Expr::make_field_get(
                Expr::make_deref(Expr::make_call("fn:id_box_pt", {Expr::make_var("b")})), "a")});
        ok_b.push_back(Stmt::make_match(
            Expr::make_box_new(
                TelosType::make_mutex(TelosType{TypeKind::I64}),
                Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(58))),
            {MatchArm{"Ok", "bm", std::move(ok_bm)},
             MatchArm{"Err", "e2", {Stmt::Return{Expr::make_i64(-2)}}}}));

        run_fn.body.push_back(Stmt::make_match(
            Expr::make_box_new(
                TelosType::make_struct("Inner"),
                Expr::make_struct_init("Inner", {Expr::make_i64(25), Expr::make_i64(9)})),
            {MatchArm{"Ok", "b", std::move(ok_b)},
             MatchArm{"Err", "e1", {Stmt::Return{Expr::make_i64(-3)}}}}));
        mod.functions.push_back(std::move(run_fn));

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        dump_verify_diagnostics(ver, "test_review_regressions 8i");
        CHECK(ver.ok);
        if (ver.verified.has_value()) {
            const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
                *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
            CHECK(ir_o0.ok);
            const std::string fn_ir = extract_llvm_fn_ir(ir_o0.llvm_ir, "@run_rvalue_places(");
            CHECK(!fn_ir.empty());
            CHECK(fn_ir.find("@pthread_mutex_unlock") != std::string::npos);
            CHECK(fn_ir.find("@pthread_mutex_destroy") != std::string::npos);
            CHECK(fn_ir.find("@free") != std::string::npos);

            const JitRunResult jit = TelosLlvmBackend::run_jit(
                *ver.verified, "run_rvalue_places", CodegenOptions{.opt_level = OptLevel::O2});
            CHECK(jit.ok);
            CHECK(jit.exit_value == 100);
        }
    }
}

// ============================================================================
// Test 9: Short-Circuit Constant && / || in GlobalDecl Initializers
// ============================================================================

void test_const_global_short_circuit_and_or() {
    using namespace telos;

    auto make_div0_eq0 = []() {
        return Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_binary(
                BinaryOp::Div,
                Expr::make_i64(1),
                Expr::make_binary(BinaryOp::Sub, Expr::make_i64(1), Expr::make_i64(1))),
            Expr::make_i64(0));
    };

    // Part 1: Full truth table + short-circuiting RHS traps
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "const_short_circuit_globals";

        // g:flag1 = false && (1 / (1 - 1) == 0)  -> short-circuits to false
        mod.globals.push_back(GlobalDecl{
            "g:flag1",
            "g_flag1",
            TelosType::make_mutex(TelosType{TypeKind::Bool}),
            Expr::make_binary(BinaryOp::And, Expr::make_bool(false), make_div0_eq0()),
        });

        // g:flag2 = true || (1 / (1 - 1) == 0)   -> short-circuits to true
        mod.globals.push_back(GlobalDecl{
            "g:flag2",
            "g_flag2",
            TelosType::make_mutex(TelosType{TypeKind::Bool}),
            Expr::make_binary(BinaryOp::Or, Expr::make_bool(true), make_div0_eq0()),
        });

        // g:flag3 = true && false                -> evaluates RHS, yields false
        mod.globals.push_back(GlobalDecl{
            "g:flag3",
            "g_flag3",
            TelosType::make_mutex(TelosType{TypeKind::Bool}),
            Expr::make_binary(BinaryOp::And, Expr::make_bool(true), Expr::make_bool(false)),
        });

        // g:flag4 = false || true                -> evaluates RHS, yields true
        mod.globals.push_back(GlobalDecl{
            "g:flag4",
            "g_flag4",
            TelosType::make_mutex(TelosType{TypeKind::Bool}),
            Expr::make_binary(BinaryOp::Or, Expr::make_bool(false), Expr::make_bool(true)),
        });

        FuncDecl fn;
        fn.id = "fn:check_flags";
        fn.name = "check_flags";
        fn.export_c = true;
        fn.effects = EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::I64};

        fn.body.push_back(Stmt::Let{"f1", TelosType{TypeKind::Bool}, Expr::make_bool(true)});
        fn.body.push_back(Stmt::Let{"f2", TelosType{TypeKind::Bool}, Expr::make_bool(false)});
        fn.body.push_back(Stmt::Let{"f3", TelosType{TypeKind::Bool}, Expr::make_bool(true)});
        fn.body.push_back(Stmt::Let{"f4", TelosType{TypeKind::Bool}, Expr::make_bool(false)});
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("g_flag1"),
            "guard1",
            {Stmt::Assign{"f1", Expr::make_deref(Expr::make_var("guard1"))}}));
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("g_flag2"),
            "guard2",
            {Stmt::Assign{"f2", Expr::make_deref(Expr::make_var("guard2"))}}));
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("g_flag3"),
            "guard3",
            {Stmt::Assign{"f3", Expr::make_deref(Expr::make_var("guard3"))}}));
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("g_flag4"),
            "guard4",
            {Stmt::Assign{"f4", Expr::make_deref(Expr::make_var("guard4"))}}));

        Stmt::If ok_if;
        ok_if.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_unary(UnaryOp::Not, Expr::make_var("f1")),
                Expr::make_var("f2")),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_unary(UnaryOp::Not, Expr::make_var("f3")),
                Expr::make_var("f4")));
        ok_if.then_body.push_back(Stmt::Return{Expr::make_i64(1)});
        fn.body.push_back(std::move(ok_if));
        fn.body.push_back(Stmt::Return{Expr::make_i64(0)});
        mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        dump_verify_diagnostics(ver, "test_const_global_short_circuit_and_or");
        CHECK(ver.ok);
        CHECK(ver.verified.has_value());
        if (ver.verified.has_value()) {
            const JitRunResult jit = TelosLlvmBackend::run_jit(
                *ver.verified, "check_flags", CodegenOptions{.opt_level = OptLevel::O2});
            CHECK(jit.ok);
            CHECK(jit.exit_value == 1);
        }
    }

    // Part 2: Non-short-circuiting traps MUST fail closed in TelosLlvmBackend::emit_ir
    auto check_trap_fails_closed = [&](const char* mod_name, BinaryOp op, bool lhs_val) {
        TelosModule trap_mod;
        trap_mod.ir_version = 4;
        trap_mod.module_name = mod_name;
        trap_mod.globals.push_back(GlobalDecl{
            "g:trap",
            "g_trap",
            TelosType::make_mutex(TelosType{TypeKind::Bool}),
            Expr::make_binary(op, Expr::make_bool(lhs_val), make_div0_eq0()),
        });
        FuncDecl fn;
        fn.id = "fn:read_trap";
        fn.name = "read_trap";
        fn.export_c = true;
        fn.effects = EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::Bool};
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("g_trap"),
            "g",
            {Stmt::Return{Expr::make_deref(Expr::make_var("g"))}}));
        trap_mod.functions.push_back(std::move(fn));

        const TelosVerifyOutcome ver = TelosVerifier::verify(trap_mod);
        CHECK(ver.ok);
        CHECK(ver.verified.has_value());
        if (ver.verified.has_value()) {
            const CodegenResult ir = TelosLlvmBackend::emit_ir(*ver.verified);
            CHECK(!ir.ok);
            CHECK(ir.error.find("Division by zero") != std::string::npos);
        }
    };

    // true && (1 / (1 - 1) == 0) MUST evaluate RHS and fail closed
    check_trap_fails_closed("const_trap_true_and", BinaryOp::And, true);
    // false || (1 / (1 - 1) == 0) MUST evaluate RHS and fail closed
    check_trap_fails_closed("const_trap_false_or", BinaryOp::Or, false);
}

}  // namespace

int main() {
    test_4thread_global_mutex_stress();
    test_4thread_atomic_stress_and_ir();
    test_zero_malloc_fork_join_slice_sum();
    test_local_mutex_shared_ref_and_destroy();
    test_early_return_nested_with_lock();
    test_fail_closed_non_linux_target_triple();
    test_advanced_concurrency_edge_cases();
    test_review_regressions();
    test_const_global_short_circuit_and_or();

    std::cout << "test_telos_threads: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
