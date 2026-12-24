#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/verifier.hpp"

#include <cerrno>
#include <cstdint>
#include <filesystem>
#include <fstream>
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
    if (pipe(out_pipe) != 0) return res;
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
        if (errno != EINTR) break;
    }
    if (WIFEXITED(status)) {
        res.exit_code = WEXITSTATUS(status);
    } else if (WIFSIGNALED(status)) {
        res.exit_code = 128 + WTERMSIG(status);
    }
    return res;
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
// Test 1: FnPtr + C-ABI Vtable Interop (AOT object + emitted C header + C driver)
// ============================================================================

void test_fn_ptr_c_abi_vtable() {
    std::cout << "  [1] test_fn_ptr_c_abi_vtable...\n";
    using namespace telos;

    const TelosType cb_ty = TelosType::make_fn_ptr(
        {TelosType::make_handle("Ctx"), TelosType{TypeKind::I64}},
        TelosType{TypeKind::I64},
        EffectBits::Ffi);

    TelosModule mod;
    mod.ir_version = 8;
    mod.module_name = "m9_fn_ptr_vtable";

    StructDecl vt;
    vt.name = "SinkVtable";
    vt.visibility = Visibility::Public;
    vt.fields = {
        FieldDecl{"ctx", TelosType::make_handle("Ctx")},
        FieldDecl{"on_value", cb_ty},
    };
    mod.structs.push_back(std::move(vt));

    // fn telos_triple(ctx: handle<Ctx>, x: i64) -> i64
    {
        FuncDecl fn;
        fn.id = "fn:telos_triple";
        fn.name = "telos_triple";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::Pure;
        fn.params = {
            ParamDecl{"ctx", TelosType::make_handle("Ctx")},
            ParamDecl{"x", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i64(-1000000)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("x"), Expr::make_i64(1000000))));
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Mul, Expr::make_var("x"), Expr::make_i64(3))});
        mod.functions.push_back(std::move(fn));
    }

    // fn invoke_vtable(vt: ref<SinkVtable>, x: i64) -> i64
    {
        FuncDecl fn;
        fn.id = "fn:invoke_vtable";
        fn.name = "invoke_vtable";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::Ffi | EffectBits::ReadMem;
        fn.params = {
            ParamDecl{"vt", TelosType::make_struct("SinkVtable")},
            ParamDecl{"x", TelosType{TypeKind::I64}},
        };
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Let{
            "cb", cb_ty, Expr::make_field_get(Expr::make_var("vt"), "on_value")});
        fn.body.push_back(Stmt::Let{
            "ctx", TelosType::make_handle("Ctx"), Expr::make_field_get(Expr::make_var("vt"), "ctx")});
        {
            Stmt::If guard;
            guard.cond = Expr::make_unary(
                UnaryOp::Not, Expr::make_fn_ptr_is_null(Expr::make_var("cb")));
            guard.then_body.push_back(Stmt::Return{
                Expr::make_call_indirect(
                    Expr::make_var("cb"), {Expr::make_var("ctx"), Expr::make_var("x")})});
            fn.body.push_back(std::move(guard));
        }
        fn.body.push_back(Stmt::Return{Expr::make_i64(-999)});
        mod.functions.push_back(std::move(fn));
    }

    // fn run_internal_fn_addr(ctx: handle<Ctx>) -> i64  (returns 42 via fn_addr + call_indirect)
    {
        FuncDecl fn;
        fn.id = "fn:run_internal_fn_addr";
        fn.name = "run_internal_fn_addr";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::Ffi;
        fn.params = {ParamDecl{"ctx", TelosType::make_handle("Ctx")}};
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Let{"f", cb_ty, Expr::make_fn_addr("fn:telos_triple")});
        fn.body.push_back(Stmt::Return{
            Expr::make_call_indirect(Expr::make_var("f"), {Expr::make_var("ctx"), Expr::make_i64(14)})});
        mod.functions.push_back(std::move(fn));
    }

    const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
    dump_verify_diagnostics(ver, "test_fn_ptr_c_abi_vtable");
    CHECK(ver.ok);
    if (!ver.verified.has_value()) return;

    TempDirGuard tmp("telos_m9_vtable");
    const auto obj_path = tmp.dir / "vtable.o";
    const auto hdr_path = tmp.dir / "vtable.h";
    const auto c_path = tmp.dir / "driver.c";
    const auto bin_path = tmp.dir / "driver";

    const CodegenResult obj = TelosLlvmBackend::emit_object(
        *ver.verified, obj_path.string(), CodegenOptions{.opt_level = OptLevel::O2});
    if (!obj.ok) std::cerr << "[OBJ FAIL] " << obj.error << "\n";
    CHECK(obj.ok);

    const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
    CHECK(hdr.find("typedef int64_t (*telos_fn_") != std::string::npos);
    {
        std::ofstream ofs(hdr_path);
        ofs << hdr;
    }
    {
        std::ofstream ofs(c_path);
        ofs << "#include \"vtable.h\"\n"
            << "#include <stdint.h>\n"
            << "#include <stddef.h>\n"
            << "static int64_t c_add_offset(Ctx ctx, int64_t x) {\n"
            << "    int64_t off = *(const int64_t*)ctx;\n"
            << "    return off + x;\n"
            << "}\n"
            << "int main(void) {\n"
            << "    int64_t base = 100;\n"
            << "    SinkVtable vt_c = { &base, c_add_offset };\n"
            << "    if (invoke_vtable(vt_c, 7) != 107) return 1;\n"
            << "    SinkVtable vt_null = { NULL, NULL };\n"
            << "    if (invoke_vtable(vt_null, 7) != -999) return 2;\n"
            << "    if (run_internal_fn_addr(&base) != 42) return 3;\n"
            << "    return 0;\n"
            << "}\n";
    }
    const ProcResult cc = spawn_process(
        {"cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
         "-I" + tmp.dir.string(), c_path.string(), obj_path.string(),
         "-o", bin_path.string()},
        /*use_path=*/true);
    if (!cc.spawned || cc.exit_code != 0) {
        std::cerr << "[CC FAIL] " << cc.stderr_data << "\n";
    }
    CHECK(cc.spawned && cc.exit_code == 0);

    const ProcResult run = spawn_process({bin_path.string()}, /*use_path=*/false);
    CHECK(run.spawned && run.exit_code == 0);
}

// ============================================================================
// Test 2: Arc<Mutex<State>> + Arc<CondVar> Producer/Consumer & Wait Timeout
// ============================================================================

void test_arc_condvar_producer_consumer_and_timeout() {
    std::cout << "  [2] test_arc_condvar_producer_consumer_and_timeout...\n";
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 8;
    mod.module_name = "m9_arc_condvar";

    StructDecl state_sd;
    state_sd.name = "PipeState";
    state_sd.fields = {
        FieldDecl{"ready", TelosType{TypeKind::Bool}},
        FieldDecl{"value", TelosType{TypeKind::I64}},
    };
    mod.structs.push_back(std::move(state_sd));

    const TelosType mtx_state_ty = TelosType::make_mutex(TelosType::make_struct("PipeState"));
    const TelosType arc_mtx_ty = TelosType::make_arc(mtx_state_ty);
    const TelosType arc_cv_ty = TelosType::make_arc(TelosType::make_condvar());

    // fn producer(m: arc<mutex<PipeState>>, cv: arc<condvar>) -> void
    {
        FuncDecl fn;
        fn.id = "fn:producer";
        fn.name = "producer";
        fn.effects = EffectBits::Lock | EffectBits::Alloc | EffectBits::ReadMem;
        fn.params = {ParamDecl{"m", arc_mtx_ty}, ParamDecl{"cv", arc_cv_ty}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_arc_deref(Expr::make_var("m")), "st",
            {Stmt::make_field_set("st", "value", Expr::make_i64(777)),
             Stmt::make_field_set("st", "ready", Expr::make_bool(true)),
             Stmt::make_condvar_notify(Expr::make_arc_deref(Expr::make_var("cv")), false)}));
        mod.functions.push_back(std::move(fn));
    }

    // fn run_condvar_test() -> i64
    //   1. Tests condvar_wait_timeout on quiet condvar (5ms) -> must return false (timed out)
    //   2. Spawns producer with Arc clones, waits via condvar_wait_timeout (2s) in bounded loop
    //   3. Verifies strong_count returns to 1 after join -> returns 777
    {
        FuncDecl fn;
        fn.id = "fn:run_condvar_test";
        fn.name = "run_condvar_test";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::Lock | EffectBits::Alloc | EffectBits::Thread | EffectBits::Io | EffectBits::ReadMem;
        fn.ret_type = TelosType{TypeKind::I64};

        fn.body.push_back(Stmt::Let{
            "m_res",
            TelosType::make_result(arc_mtx_ty, TelosType{TypeKind::I32}),
            Expr::make_arc_new(
                mtx_state_ty,
                Expr::make_mutex_new(
                    TelosType::make_struct("PipeState"),
                    Expr::make_struct_init("PipeState", {Expr::make_bool(false), Expr::make_i64(0)})))});

        std::vector<Stmt> ok_m_body;
        ok_m_body.push_back(Stmt::Let{
            "cv_res",
            TelosType::make_result(arc_cv_ty, TelosType{TypeKind::I32}),
            Expr::make_arc_new(TelosType::make_condvar(), Expr::make_condvar_new())});

        std::vector<Stmt> ok_cv_body;
        // Phase A: timeout check (5_000_000 ns = 5 ms) on quiet condvar -> must return false
        ok_cv_body.push_back(Stmt::Let{"t0", TelosType{TypeKind::I64}, Expr::make_clock_monotonic_ns()});
        ok_cv_body.push_back(Stmt::Let{"woke_early", TelosType{TypeKind::Bool}, Expr::make_bool(true)});
        ok_cv_body.push_back(Stmt::make_with_lock(
            Expr::make_arc_deref(Expr::make_var("m")), "st",
            {Stmt::Assign{
                "woke_early",
                Expr::make_condvar_wait_timeout(
                    Expr::make_arc_deref(Expr::make_var("cv")),
                    Expr::make_arc_deref(Expr::make_var("m")),
                    Expr::make_i64(5000000))}}));
        ok_cv_body.push_back(Stmt::Let{"t1", TelosType{TypeKind::I64}, Expr::make_clock_monotonic_ns()});
        {
            Stmt::If bad_timeout;
            bad_timeout.cond = Expr::make_var("woke_early");
            bad_timeout.then_body.push_back(Stmt::Return{Expr::make_i64(-1)});
            ok_cv_body.push_back(std::move(bad_timeout));
        }
        {
            Stmt::If bad_clock;
            bad_clock.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("t1"), Expr::make_var("t0"));
            bad_clock.then_body.push_back(Stmt::Return{Expr::make_i64(-2)});
            ok_cv_body.push_back(std::move(bad_clock));
        }

        // Phase B: clone Arcs and spawn producer
        ok_cv_body.push_back(Stmt::Let{"m2", arc_mtx_ty, Expr::make_arc_clone(Expr::make_var("m"))});
        ok_cv_body.push_back(Stmt::Let{"cv2", arc_cv_ty, Expr::make_arc_clone(Expr::make_var("cv"))});
        {
            Stmt::If bad_cnt;
            bad_cnt.cond = Expr::make_binary(
                BinaryOp::Neq, Expr::make_arc_strong_count(Expr::make_var("m")), Expr::make_i64(2));
            bad_cnt.then_body.push_back(Stmt::Return{Expr::make_i64(-3)});
            ok_cv_body.push_back(std::move(bad_cnt));
        }
        ok_cv_body.push_back(Stmt::Let{
            "th", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:producer", {Expr::make_var("m2"), Expr::make_var("cv2")})});

        // Wait until ready == true (bounded retries)
        ok_cv_body.push_back(Stmt::Let{"got", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        ok_cv_body.push_back(Stmt::Let{"tries", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        ok_cv_body.push_back(Stmt::make_with_lock(
            Expr::make_arc_deref(Expr::make_var("m")), "st",
            {Stmt::make_while(
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_unary(UnaryOp::Not, Expr::make_field_get(Expr::make_var("st"), "ready")),
                    Expr::make_binary(BinaryOp::Lt, Expr::make_var("tries"), Expr::make_i64(10))),
                {Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(BinaryOp::Gte, Expr::make_var("tries"), Expr::make_i64(0)),
                    Expr::make_binary(BinaryOp::Lte, Expr::make_var("tries"), Expr::make_i64(10)))},
                Expr::make_binary(BinaryOp::Sub, Expr::make_i64(10), Expr::make_var("tries")),
                {Stmt::ExprStmt{Expr::make_condvar_wait_timeout(
                     Expr::make_arc_deref(Expr::make_var("cv")),
                     Expr::make_arc_deref(Expr::make_var("m")),
                     Expr::make_i64(2000000000))},
                 Stmt::Assign{
                     "tries",
                     Expr::make_binary(BinaryOp::Add, Expr::make_var("tries"), Expr::make_i64(1))}}),
             Stmt::Assign{"got", Expr::make_field_get(Expr::make_var("st"), "value")}}));

        ok_cv_body.push_back(Stmt::ExprStmt{Expr::make_join("th")});
        // After join, producer dropped m2 -> strong_count(m) MUST be back to 1!
        {
            Stmt::If bad_cnt_after;
            bad_cnt_after.cond = Expr::make_binary(
                BinaryOp::Neq, Expr::make_arc_strong_count(Expr::make_var("m")), Expr::make_i64(1));
            bad_cnt_after.then_body.push_back(Stmt::Return{Expr::make_i64(-4)});
            ok_cv_body.push_back(std::move(bad_cnt_after));
        }
        ok_cv_body.push_back(Stmt::Return{Expr::make_var("got")});

        ok_m_body.push_back(Stmt::Match{
            Expr::make_var("cv_res"),
            {
                MatchArm{"Ok", std::string("cv"), std::move(ok_cv_body)},
                MatchArm{"Err", std::nullopt, {Stmt::Return{Expr::make_i64(-10)}}},
            },
        });

        fn.body.push_back(Stmt::Match{
            Expr::make_var("m_res"),
            {
                MatchArm{"Ok", std::string("m"), std::move(ok_m_body)},
                MatchArm{"Err", std::nullopt, {Stmt::Return{Expr::make_i64(-11)}}},
            },
        });
        mod.functions.push_back(std::move(fn));
    }

    const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
    dump_verify_diagnostics(ver, "test_arc_condvar_producer_consumer_and_timeout");
    CHECK(ver.ok);
    if (!ver.verified.has_value()) return;

    const JitRunResult jit = TelosLlvmBackend::run_jit(
        *ver.verified, "run_condvar_test", CodegenOptions{.opt_level = OptLevel::O2});
    if (!jit.ok) std::cerr << "[JIT FAIL] " << jit.error << "\n";
    CHECK(jit.ok);
    CHECK(jit.exit_value == 777);
}

// ============================================================================
// Test 3: RwLock 4-Reader / 1-Writer + Early-Return Automatic Unlock
// ============================================================================

void test_rwlock_concurrent_and_early_return() {
    std::cout << "  [3] test_rwlock_concurrent_and_early_return...\n";
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 8;
    mod.module_name = "m9_rwlock_stress";

    mod.globals.push_back(GlobalDecl{
        "g:rw", "g_rw", TelosType::make_rwlock(TelosType{TypeKind::I64}), Expr::make_i64(0)});

    // fn writer(iters: i64) -> void
    {
        FuncDecl w;
        w.id = "fn:writer";
        w.name = "writer";
        w.effects = EffectBits::Lock;
        w.params = {ParamDecl{"iters", TelosType{TypeKind::I64}}};
        w.ret_type = TelosType{TypeKind::Void};
        w.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("iters"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("iters"), Expr::make_i64(50000))));
        w.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});

        Stmt::If inc_if;
        inc_if.cond = Expr::make_binary(
            BinaryOp::Lt, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(1000000));
        inc_if.then_body.push_back(Stmt::make_deref_assign(
            "g", Expr::make_binary(BinaryOp::Add, Expr::make_deref(Expr::make_var("g")), Expr::make_i64(1))));

        w.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("iters")),
            {Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("iters")))},
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("iters"), Expr::make_var("i")),
            {Stmt::make_with_write_lock(Expr::make_var("g_rw"), "g", {std::move(inc_if)}),
             Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))}}));
        mod.functions.push_back(std::move(w));
    }

    // fn reader(iters: i64) -> i64  (checks monotonicity under read lock)
    {
        FuncDecl r;
        r.id = "fn:reader";
        r.name = "reader";
        r.effects = EffectBits::Lock;
        r.params = {ParamDecl{"iters", TelosType{TypeKind::I64}}};
        r.ret_type = TelosType{TypeKind::I64};
        r.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("iters"), Expr::make_i64(0)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("iters"), Expr::make_i64(50000))));
        r.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        r.body.push_back(Stmt::Let{"last", TelosType{TypeKind::I64}, Expr::make_i64(0)});
        r.body.push_back(Stmt::Let{"ok", TelosType{TypeKind::I64}, Expr::make_i64(1)});

        Stmt::If mono_chk;
        mono_chk.cond = Expr::make_binary(
            BinaryOp::Lt, Expr::make_deref(Expr::make_var("g")), Expr::make_var("last"));
        mono_chk.then_body.push_back(Stmt::Assign{"ok", Expr::make_i64(0)});

        r.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("iters")),
            {Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i64(0), Expr::make_var("i")),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("iters")))},
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("iters"), Expr::make_var("i")),
            {Stmt::make_with_read_lock(
                 Expr::make_var("g_rw"), "g",
                 {std::move(mono_chk),
                  Stmt::Assign{"last", Expr::make_deref(Expr::make_var("g"))}}),
             Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i64(1))}}));
        r.body.push_back(Stmt::Return{Expr::make_var("ok")});
        mod.functions.push_back(std::move(r));
    }

    // fn early_return_read() -> i64
    {
        FuncDecl fn;
        fn.id = "fn:early_return_read";
        fn.name = "early_return_read";
        fn.effects = EffectBits::Lock;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::make_with_read_lock(
            Expr::make_var("g_rw"), "g", {Stmt::Return{Expr::make_deref(Expr::make_var("g"))}}));
        fn.body.push_back(Stmt::Return{Expr::make_i64(-1)});
        mod.functions.push_back(std::move(fn));
    }

    // fn run_rwlock_test() -> i64
    {
        FuncDecl fn;
        fn.id = "fn:run_rwlock_test";
        fn.name = "run_rwlock_test";
        fn.export_c = true;
        fn.visibility = Visibility::Public;
        fn.effects = EffectBits::Lock | EffectBits::Thread;
        fn.ret_type = TelosType{TypeKind::I64};
        fn.body.push_back(Stmt::Let{
            "tw", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:writer", {Expr::make_i64(5000)})});
        fn.body.push_back(Stmt::Let{
            "tr1", TelosType::make_thread_handle(TelosType{TypeKind::I64}),
            Expr::make_spawn("fn:reader", {Expr::make_i64(5000)})});
        fn.body.push_back(Stmt::Let{
            "tr2", TelosType::make_thread_handle(TelosType{TypeKind::I64}),
            Expr::make_spawn("fn:reader", {Expr::make_i64(5000)})});
        fn.body.push_back(Stmt::Let{
            "tr3", TelosType::make_thread_handle(TelosType{TypeKind::I64}),
            Expr::make_spawn("fn:reader", {Expr::make_i64(5000)})});
        fn.body.push_back(Stmt::Let{
            "tr4", TelosType::make_thread_handle(TelosType{TypeKind::I64}),
            Expr::make_spawn("fn:reader", {Expr::make_i64(5000)})});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_join("tw")});
        fn.body.push_back(Stmt::Let{"o1", TelosType{TypeKind::I64}, Expr::make_join("tr1")});
        fn.body.push_back(Stmt::Let{"o2", TelosType{TypeKind::I64}, Expr::make_join("tr2")});
        fn.body.push_back(Stmt::Let{"o3", TelosType{TypeKind::I64}, Expr::make_join("tr3")});
        fn.body.push_back(Stmt::Let{"o4", TelosType{TypeKind::I64}, Expr::make_join("tr4")});
        // Call early_return_read, then acquire write lock -> proves early return unlocked cleanly!
        fn.body.push_back(Stmt::Let{"v", TelosType{TypeKind::I64}, Expr::make_call("fn:early_return_read")});
        fn.body.push_back(Stmt::make_with_write_lock(
            Expr::make_var("g_rw"), "g", {Stmt::make_deref_assign("g", Expr::make_i64(9999))}));
        {
            Stmt::If ok_all;
            ok_all.cond = Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("v"), Expr::make_i64(5000)),
                Expr::make_binary(
                    BinaryOp::And,
                    Expr::make_binary(BinaryOp::Eq, Expr::make_var("o1"), Expr::make_i64(1)),
                    Expr::make_binary(
                        BinaryOp::And,
                        Expr::make_binary(BinaryOp::Eq, Expr::make_var("o2"), Expr::make_i64(1)),
                        Expr::make_binary(
                            BinaryOp::And,
                            Expr::make_binary(BinaryOp::Eq, Expr::make_var("o3"), Expr::make_i64(1)),
                            Expr::make_binary(BinaryOp::Eq, Expr::make_var("o4"), Expr::make_i64(1))))));
            ok_all.then_body.push_back(Stmt::Return{Expr::make_i64(5000)});
            fn.body.push_back(std::move(ok_all));
        }
        fn.body.push_back(Stmt::Return{Expr::make_i64(-1)});
        mod.functions.push_back(std::move(fn));
    }

    const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
    dump_verify_diagnostics(ver, "test_rwlock_concurrent_and_early_return");
    CHECK(ver.ok);
    if (!ver.verified.has_value()) return;

    const JitRunResult jit = TelosLlvmBackend::run_jit(
        *ver.verified, "run_rwlock_test", CodegenOptions{.opt_level = OptLevel::O2});
    if (!jit.ok) std::cerr << "[JIT FAIL] " << jit.error << "\n";
    CHECK(jit.ok);
    CHECK(jit.exit_value == 5000);
}

// ============================================================================
// Test 4: Arc<Aligned64> Cache-Line Alignment (posix_memalign) + Clocks
// ============================================================================

void test_arc_aligned64_and_clocks() {
    std::cout << "  [4] test_arc_aligned64_and_clocks...\n";
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 8;
    mod.module_name = "m9_arc_aligned64_clocks";

    StructDecl sd;
    sd.name = "CacheLine";
    sd.visibility = Visibility::Public;
    sd.align_bytes = 64;
    sd.fields = {FieldDecl{"tag", TelosType{TypeKind::I64}}};
    mod.structs.push_back(std::move(sd));

    ExternFuncDecl ext;
    ext.id = "ext:check_align64";
    ext.c_name = "check_align64";
    ext.effects = EffectBits::Ffi;
    ext.params = {ParamDecl{"p", TelosType::make_ref(TelosType::make_struct("CacheLine"))}};
    ext.ret_type = TelosType{TypeKind::I64};
    mod.externs.push_back(std::move(ext));

    FuncDecl fn;
    fn.id = "fn:run_aligned_and_clocks";
    fn.name = "run_aligned_and_clocks";
    fn.export_c = true;
    fn.visibility = Visibility::Public;
    fn.effects = EffectBits::Alloc | EffectBits::Ffi | EffectBits::Io | EffectBits::ReadMem | EffectBits::Lock;
    fn.ret_type = TelosType{TypeKind::I64};

    const TelosType cl_ty = TelosType::make_struct("CacheLine");
    const TelosType arc_cl_ty = TelosType::make_arc(cl_ty);

    fn.body.push_back(Stmt::Let{"m1", TelosType{TypeKind::I64}, Expr::make_clock_monotonic_ns()});
    fn.body.push_back(Stmt::Let{"m2", TelosType{TypeKind::I64}, Expr::make_clock_monotonic_ns()});
    fn.body.push_back(Stmt::Let{"rt", TelosType{TypeKind::I64}, Expr::make_clock_realtime_ns()});
    {
        Stmt::If bad_clk;
        bad_clk.cond = Expr::make_binary(
            BinaryOp::Or,
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("m1"), Expr::make_i64(0)),
            Expr::make_binary(
                BinaryOp::Or,
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("m2"), Expr::make_var("m1")),
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("rt"), Expr::make_i64(1700000000000000000LL))));
        bad_clk.then_body.push_back(Stmt::Return{Expr::make_i64(-1)});
        fn.body.push_back(std::move(bad_clk));
    }

    fn.body.push_back(Stmt::Let{
        "res",
        TelosType::make_result(arc_cl_ty, TelosType{TypeKind::I32}),
        Expr::make_arc_new(cl_ty, Expr::make_struct_init("CacheLine", {Expr::make_i64(1234)}))});

    std::vector<Stmt> ok_body;
    ok_body.push_back(Stmt::Let{"a2", arc_cl_ty, Expr::make_arc_clone(Expr::make_var("a"))});
    ok_body.push_back(Stmt::Let{"a3", arc_cl_ty, Expr::make_arc_clone(Expr::make_var("a2"))});
    ok_body.push_back(Stmt::Let{"cnt", TelosType{TypeKind::I64}, Expr::make_arc_strong_count(Expr::make_var("a3"))});
    ok_body.push_back(Stmt::Let{
        "aligned", TelosType{TypeKind::I64},
        Expr::make_call("ext:check_align64", {Expr::make_arc_deref(Expr::make_var("a"))})});
    ok_body.push_back(Stmt::Let{
        "tag_val", TelosType{TypeKind::I64},
        Expr::make_field_get(Expr::make_arc_deref(Expr::make_var("a3")), "tag")});
    {
        Stmt::If chk;
        chk.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Eq, Expr::make_var("cnt"), Expr::make_i64(3)),
            Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("aligned"), Expr::make_i64(1)),
                Expr::make_binary(BinaryOp::Eq, Expr::make_var("tag_val"), Expr::make_i64(1234))));
        chk.then_body.push_back(Stmt::Return{Expr::make_i64(0)});
        ok_body.push_back(std::move(chk));
    }
    ok_body.push_back(Stmt::Return{Expr::make_i64(-2)});

    fn.body.push_back(Stmt::Match{
        Expr::make_var("res"),
        {
            MatchArm{"Ok", std::string("a"), std::move(ok_body)},
            MatchArm{"Err", std::nullopt, {Stmt::Return{Expr::make_i64(-3)}}},
        },
    });
    mod.functions.push_back(std::move(fn));

    const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
    dump_verify_diagnostics(ver, "test_arc_aligned64_and_clocks");
    CHECK(ver.ok);
    if (!ver.verified.has_value()) return;

    TempDirGuard tmp("telos_m9_aligned64");
    const auto obj_path = tmp.dir / "aligned64.o";
    const auto hdr_path = tmp.dir / "aligned64.h";
    const auto c_path = tmp.dir / "driver.c";
    const auto bin_path = tmp.dir / "driver";

    const CodegenResult obj = TelosLlvmBackend::emit_object(
        *ver.verified, obj_path.string(), CodegenOptions{.opt_level = OptLevel::O2});
    if (!obj.ok) std::cerr << "[OBJ FAIL] " << obj.error << "\n";
    CHECK(obj.ok);

    {
        std::ofstream ofs(hdr_path);
        ofs << TelosLlvmBackend::emit_c_header(*ver.verified);
    }
    {
        std::ofstream ofs(c_path);
        ofs << "#include \"aligned64.h\"\n"
            << "#include <stdint.h>\n"
            << "int64_t check_align64(const CacheLine* p) {\n"
            << "    return (((uintptr_t)p & 63u) == 0u) ? 1 : 0;\n"
            << "}\n"
            << "int main(void) {\n"
            << "    return (run_aligned_and_clocks() == 0) ? 0 : 1;\n"
            << "}\n";
    }
    const ProcResult cc = spawn_process(
        {"cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
         "-I" + tmp.dir.string(), c_path.string(), obj_path.string(),
         "-o", bin_path.string()},
        /*use_path=*/true);
    if (!cc.spawned || cc.exit_code != 0) {
        std::cerr << "[CC FAIL] " << cc.stderr_data << "\n";
    }
    CHECK(cc.spawned && cc.exit_code == 0);

    const ProcResult run = spawn_process({bin_path.string()}, /*use_path=*/false);
    CHECK(run.spawned && run.exit_code == 0);
}

}  // namespace

int main() {
    std::cout << "Running Milestone 9a IR v8 runtime tests...\n";
    test_fn_ptr_c_abi_vtable();
    test_arc_condvar_producer_consumer_and_timeout();
    test_rwlock_concurrent_and_early_return();
    test_arc_aligned64_and_clocks();

    std::cout << "test_telos_m9_runtime: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
