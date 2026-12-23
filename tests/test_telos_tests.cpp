#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/test_engine.hpp"
#include "telos/verifier.hpp"

#include "dendron/synth.hpp"

#include <nlohmann/json.hpp>

#include <cerrno>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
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

// Type-enforced barrier compile-time checks: run_tests_jit & synthesize_tests_jit ONLY accept VerifiedTelosModule.
template <typename T, typename = void>
struct CanCallRunTestsJit : std::false_type {};

template <typename T>
struct CanCallRunTestsJit<
    T,
    std::void_t<decltype(telos::TelosLlvmBackend::run_tests_jit(std::declval<const T&>()))>>
    : std::true_type {};

template <typename T, typename = void>
struct CanCallSynthesizeTestsJit : std::false_type {};

template <typename T>
struct CanCallSynthesizeTestsJit<
    T,
    std::void_t<decltype(telos::TelosLlvmBackend::synthesize_tests_jit(std::declval<const T&>()))>>
    : std::true_type {};

static_assert(CanCallRunTestsJit<telos::VerifiedTelosModule>::value);
static_assert(!CanCallRunTestsJit<telos::TelosModule>::value);
static_assert(CanCallSynthesizeTestsJit<telos::VerifiedTelosModule>::value);
static_assert(!CanCallSynthesizeTestsJit<telos::TelosModule>::value);

const dendron::synth::RepairDiagnostic* find_diag(
    const std::vector<dendron::synth::RepairDiagnostic>& diags,
    std::string_view code) {
    for (const auto& d : diags) {
        if (d.code == code) {
            return &d;
        }
    }
    return nullptr;
}

size_t count_diags(const std::vector<dendron::synth::RepairDiagnostic>& diags,
                   std::string_view code) {
    size_t n = 0;
    for (const auto& d : diags) {
        if (d.code == code) {
            ++n;
        }
    }
    return n;
}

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
        while (dup2(out_pipe[1], STDOUT_FILENO) < 0 && errno == EINTR) {}
        while (dup2(err_pipe[1], STDERR_FILENO) < 0 && errno == EINTR) {}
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

telos::FuncDecl make_clamp_fn() {
    using namespace telos;
    FuncDecl fn;
    fn.id = "fn:clamp";
    fn.name = "clamp";
    fn.export_c = true;
    fn.params = {
        ParamDecl{"x", TelosType{TypeKind::I32}},
        ParamDecl{"lo", TelosType{TypeKind::I32}},
        ParamDecl{"hi", TelosType{TypeKind::I32}},
    };
    fn.ret_type = TelosType{TypeKind::I32};
    fn.requires_exprs.push_back(
        Expr::make_binary(BinaryOp::Lte, Expr::make_var("lo"), Expr::make_var("hi")));
    fn.ensures_exprs.push_back(Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_var("lo")),
        Expr::make_binary(BinaryOp::Lte, Expr::make_var("result"), Expr::make_var("hi"))));

    Stmt::If if_lo;
    if_lo.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_var("lo"));
    if_lo.then_body.push_back(Stmt::Return{Expr::make_var("lo")});

    Stmt::If if_hi;
    if_hi.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_var("hi"));
    if_hi.then_body.push_back(Stmt::Return{Expr::make_var("hi")});
    if_hi.else_body.push_back(Stmt::Return{Expr::make_var("x")});

    if_lo.else_body.push_back(std::move(if_hi));
    fn.body.push_back(std::move(if_lo));
    return fn;
}

telos::FuncDecl make_sum_to_fn() {
    using namespace telos;
    FuncDecl fn;
    fn.id = "fn:sum_to";
    fn.name = "sum_to";
    fn.export_c = true;
    fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
    fn.ret_type = TelosType{TypeKind::I32};

    fn.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(BinaryOp::Lte, Expr::make_i32(0), Expr::make_var("n")),
        Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i32(1000))));

    fn.ensures_exprs.push_back(Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_binary(BinaryOp::Mul, Expr::make_i32(2), Expr::make_var("result")),
            Expr::make_binary(
                BinaryOp::Mul,
                Expr::make_var("n"),
                Expr::make_binary(BinaryOp::Add, Expr::make_var("n"), Expr::make_i32(1)))),
        Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(0))));

    fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
    fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});

    std::vector<Expr> invs;
    invs.push_back(Expr::make_binary(
        BinaryOp::And,
        Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i32(0), Expr::make_var("i")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("n"))),
        Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i32(0), Expr::make_var("acc")),
            Expr::make_binary(
                BinaryOp::Eq,
                Expr::make_binary(BinaryOp::Mul, Expr::make_i32(2), Expr::make_var("acc")),
                Expr::make_binary(
                    BinaryOp::Mul,
                    Expr::make_var("i"),
                    Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1)))))));

    std::vector<Stmt> body;
    body.push_back(Stmt::Assign{
        "i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1))});
    body.push_back(Stmt::Assign{
        "acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_var("i"))});

    fn.body.push_back(Stmt::make_while(
        Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
        std::move(invs),
        Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
        std::move(body)));
    fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
    return fn;
}

telos::TelosModule make_mod_with_fn(telos::FuncDecl fn) {
    telos::TelosModule mod;
    mod.ir_version = 2;
    mod.module_name = "test_engine_mod";
    mod.functions.push_back(std::move(fn));
    return mod;
}

// ============================================================================
// Test 1: T |= S Contract Audit & Runtime Catch of Contract-Consistent Wrong Test
// ============================================================================

void test_t_models_s_contract_audit() {
    using namespace telos;
    using dendron::synth::SynthStage;

    // 1a. clamp(5, 10, 2) violates precondition lo <= hi -> TestViolatesPrecondition at $.tests[0]
    {
        TelosModule mod = make_mod_with_fn(make_clamp_fn());
        mod.tests.push_back(TestDecl{
            "test:bad_pre",
            "fn:clamp",
            {Expr::make_i32(5), Expr::make_i32(10), Expr::make_i32(2)},
            Expr::make_i32(5),
            false,
        });

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        CHECK(!ver.ok);
        CHECK(!ver.verified.has_value());
        CHECK(ver.report.tests_audited == 1);
        const auto* d = find_diag(ver.diagnostics, "TestViolatesPrecondition");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            CHECK(d->json_path == "$.tests[0]");
        }
    }

    // 1b. clamp(5, 0, 10) expecting 99 contradicts ensures result <= hi -> TestContradictsPostcondition
    {
        TelosModule mod = make_mod_with_fn(make_clamp_fn());
        mod.tests.push_back(TestDecl{
            "test:bad_post",
            "fn:clamp",
            {Expr::make_i32(5), Expr::make_i32(0), Expr::make_i32(10)},
            Expr::make_i32(99),
            false,
        });

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        CHECK(!ver.ok);
        CHECK(!ver.verified.has_value());
        CHECK(ver.report.tests_audited == 1);
        const auto* d = find_diag(ver.diagnostics, "TestContradictsPostcondition");
        CHECK(d != nullptr);
        if (d != nullptr) {
            CHECK(d->stage == SynthStage::FormalProof);
            CHECK(d->json_path == "$.tests[0]");
        }
    }

    // 1c. Valid tests (including Unary::Neg literal) pass T |= S AND pass run_tests_jit!
    {
        TelosModule mod = make_mod_with_fn(make_clamp_fn());
        mod.tests.push_back(TestDecl{
            "test:clamp_low",
            "fn:clamp",
            {Expr::make_unary(UnaryOp::Neg, Expr::make_i32(5)), Expr::make_i32(0), Expr::make_i32(10)},
            Expr::make_i32(0),
            false,
        });
        mod.tests.push_back(TestDecl{
            "test:clamp_high",
            "fn:clamp",
            {Expr::make_i32(25), Expr::make_i32(0), Expr::make_i32(10)},
            Expr::make_i32(10),
            false,
        });
        mod.tests.push_back(TestDecl{
            "test:clamp_mid",
            "fn:clamp",
            {Expr::make_i32(5), Expr::make_i32(0), Expr::make_i32(10)},
            Expr::make_i32(5),
            false,
        });

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        CHECK(ver.ok);
        CHECK(ver.verified.has_value());
        CHECK(ver.report.tests_audited == 3);
        CHECK(ver.report.feasible_paths == 3);
        CHECK(ver.report.covered_paths == 3);

        if (ver.verified.has_value()) {
            const TestSuiteRunResult run = TelosLlvmBackend::run_tests_jit(*ver.verified);
            CHECK(run.ok);
            CHECK(run.passed_tests == 3);
            CHECK(run.failed_tests == 0);
            CHECK(run.results.size() == 3);
            CHECK(run.coverage.total_feasible_paths == 3);
            CHECK(run.coverage.covered_paths == 3);
            CHECK(std::fabs(run.coverage.coverage_pct - 100.0) < 1e-9);
            for (const auto& r : run.results) {
                CHECK(r.passed);
                CHECK(r.expected_str == r.actual_str);
            }
        }
    }

    // 1d. Contract-consistent wrong test: clamp(5, 0, 10) expecting 7 passes Z3 T |= S
    //     (since 0 <= 7 <= 10 satisfies ensures), then is caught at runtime by run_tests_jit!
    {
        TelosModule mod = make_mod_with_fn(make_clamp_fn());
        mod.tests.push_back(TestDecl{
            "test:wrong_expected_but_in_range",
            "fn:clamp",
            {Expr::make_i32(5), Expr::make_i32(0), Expr::make_i32(10)},
            Expr::make_i32(7),
            false,
        });

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        CHECK(ver.ok);
        CHECK(ver.verified.has_value());
        if (ver.verified.has_value()) {
            const TestSuiteRunResult run = TelosLlvmBackend::run_tests_jit(*ver.verified);
            CHECK(!run.ok);
            CHECK(run.passed_tests == 0);
            CHECK(run.failed_tests == 1);
            CHECK(run.results.size() == 1);
            if (run.results.size() == 1) {
                CHECK(!run.results[0].passed);
                CHECK(run.results[0].expected_str == "7");
                CHECK(run.results[0].actual_str == "5");
            }
        }
    }

    // 1e. Safe INT32_MIN unary negation literal + multi-type JIT thunks (Bool, I64, StrZ, Void)
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "multi_type_thunks";

        // I32 identity with INT32_MIN unary neg literal
        FuncDecl id_i32;
        id_i32.id = "fn:id_i32";
        id_i32.name = "id_i32";
        id_i32.export_c = true;
        id_i32.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        id_i32.ret_type = TelosType{TypeKind::I32};
        id_i32.body.push_back(Stmt::Return{Expr::make_var("x")});
        mod.functions.push_back(std::move(id_i32));

        // Bool function
        FuncDecl is_pos;
        is_pos.id = "fn:is_pos";
        is_pos.name = "is_pos";
        is_pos.export_c = true;
        is_pos.params = {ParamDecl{"v", TelosType{TypeKind::I64}}};
        is_pos.ret_type = TelosType{TypeKind::Bool};
        is_pos.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Gt, Expr::make_var("v"), Expr::make_i64(0))});
        mod.functions.push_back(std::move(is_pos));

        // StrZ function
        FuncDecl greet;
        greet.id = "fn:pick_str";
        greet.name = "pick_str";
        greet.export_c = true;
        greet.params = {
            ParamDecl{"flag", TelosType{TypeKind::Bool}},
            ParamDecl{"s", TelosType{TypeKind::StrZ}},
        };
        greet.ret_type = TelosType{TypeKind::StrZ};
        Stmt::If if_flag;
        if_flag.cond = Expr::make_var("flag");
        if_flag.then_body.push_back(Stmt::Return{Expr::make_var("s")});
        if_flag.else_body.push_back(Stmt::Return{Expr::make_str_z("fallback")});
        greet.body.push_back(std::move(if_flag));
        mod.functions.push_back(std::move(greet));

        // Void function
        FuncDecl noop;
        noop.id = "fn:noop";
        noop.name = "noop";
        noop.export_c = true;
        noop.ret_type = TelosType{TypeKind::Void};
        noop.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(noop));

        const int32_t i32_min = std::numeric_limits<int32_t>::min();
        mod.tests.push_back(TestDecl{
            "test:neg_min",
            "fn:id_i32",
            {Expr::make_unary(UnaryOp::Neg, Expr::make_i32(i32_min))},
            Expr::make_i32(i32_min),
            false,
        });
        mod.tests.push_back(TestDecl{
            "test:bool_true",
            "fn:is_pos",
            {Expr::make_i64(4200000000LL)},
            Expr::make_bool(true),
            false,
        });
        mod.tests.push_back(TestDecl{
            "test:strz_t",
            "fn:pick_str",
            {Expr::make_bool(true), Expr::make_str_z("hello_telos")},
            Expr::make_str_z("hello_telos"),
            false,
        });
        mod.tests.push_back(TestDecl{
            "test:strz_f",
            "fn:pick_str",
            {Expr::make_bool(false), Expr::make_str_z("ignored")},
            Expr::make_str_z("fallback"),
            false,
        });
        mod.tests.push_back(TestDecl{
            "test:void_noop",
            "fn:noop",
            {},
            std::nullopt,
            false,
        });

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const TestSuiteRunResult run = TelosLlvmBackend::run_tests_jit(*ver.verified);
            CHECK(run.ok);
            CHECK(run.passed_tests == 5);
            CHECK(run.failed_tests == 0);
        }
    }
}

// ============================================================================
// Test 2: Path-Completeness Gate & Z3 + ORC JIT Synthesis for clamp
// ============================================================================

void test_path_completeness_and_synthesis_clamp() {
    using namespace telos;
    using dendron::synth::SynthStage;

    const TelosModule base = make_mod_with_fn(make_clamp_fn());

    // 2a. 0 tests + require_path_complete_tests = true -> fails with 3 UncoveredFeasiblePath witnesses
    {
        TelosVerifyOptions strict_opts;
        strict_opts.require_path_complete_tests = true;
        const TelosVerifyOutcome ver = TelosVerifier::verify(base, strict_opts);
        CHECK(!ver.ok);
        CHECK(!ver.verified.has_value());
        CHECK(ver.report.feasible_paths == 3);
        CHECK(ver.report.covered_paths == 0);
        CHECK(count_diags(ver.diagnostics, "UncoveredFeasiblePath") == 3);

        for (const auto& d : ver.diagnostics) {
            if (d.code == "UncoveredFeasiblePath") {
                CHECK(d.stage == SynthStage::FormalProof);
                CHECK(d.json_path == "$.functions[0]");
                CHECK(!d.witness_json.empty());
                const auto w = nlohmann::json::parse(d.witness_json, nullptr, false);
                CHECK(!w.is_discarded());
                CHECK(w.contains("x") && w.contains("lo") && w.contains("hi"));
                if (w.contains("lo") && w.contains("hi")) {
                    CHECK(w["lo"].get<int64_t>() <= w["hi"].get<int64_t>());
                }
            }
        }
    }

    // 2b. Verify without require_path_complete_tests, synthesize 3 tests via Z3 + ORC JIT,
    //     patch them in via apply_and_verify_patch(..., {.require_path_complete_tests = true}) -> PASS!
    {
        const TelosVerifyOutcome base_ver = TelosVerifier::verify(base);
        CHECK(base_ver.ok && base_ver.verified.has_value());
        if (!base_ver.verified.has_value()) {
            return;
        }

        const TestSynthesisResult synth = TelosLlvmBackend::synthesize_tests_jit(*base_ver.verified);
        CHECK(synth.ok);
        CHECK(synth.error.empty());
        CHECK(synth.synthesized_tests.size() == 3);
        CHECK(synth.before_coverage.total_feasible_paths == 3);
        CHECK(synth.before_coverage.covered_paths == 0);
        CHECK(synth.after_coverage.total_feasible_paths == 3);
        CHECK(synth.after_coverage.covered_paths == 3);
        CHECK(std::fabs(synth.after_coverage.coverage_pct - 100.0) < 1e-9);

        for (const auto& t : synth.synthesized_tests) {
            CHECK(t.synthesized == true);
            CHECK(t.target_fn_id == "fn:clamp");
            CHECK(t.args.size() == 3);
            CHECK(t.expected_ret.has_value());
        }

        TelosPatch patch;
        patch.upsert_tests = synth.synthesized_tests;

        TelosVerifyOptions strict_opts;
        strict_opts.require_path_complete_tests = true;
        const PatchOutcome patched = TelosVerifier::apply_and_verify_patch(base, patch, strict_opts);
        CHECK(patched.ok);
        CHECK(patched.diagnostics.empty());
        CHECK(patched.verified.has_value());

        if (patched.verified.has_value()) {
            CHECK(patched.verified->report().tests_audited == 3);
            CHECK(patched.verified->report().feasible_paths == 3);
            CHECK(patched.verified->report().covered_paths == 3);

            const TestSuiteRunResult run = TelosLlvmBackend::run_tests_jit(*patched.verified);
            CHECK(run.ok);
            CHECK(run.passed_tests == 3);
            CHECK(run.failed_tests == 0);
            CHECK(std::fabs(run.coverage.coverage_pct - 100.0) < 1e-9);
        }
    }

    // 2c. fn_filter narrows synthesis to the selected function only
    {
        TelosModule two_fn_mod;
        two_fn_mod.ir_version = 2;
        two_fn_mod.module_name = "filter_mod";
        two_fn_mod.functions.push_back(make_clamp_fn());
        two_fn_mod.functions.push_back(make_sum_to_fn());

        const TelosVerifyOutcome ver = TelosVerifier::verify(two_fn_mod);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const TestSynthesisResult synth =
                TelosLlvmBackend::synthesize_tests_jit(*ver.verified, "fn:sum_to");
            CHECK(synth.ok);
            CHECK(synth.synthesized_tests.size() == 2);
            for (const auto& t : synth.synthesized_tests) {
                CHECK(t.target_fn_id == "fn:sum_to");
            }
        }
    }
}

// ============================================================================
// Test 3: Stmt::While LLVM Lowering (-O0 & -O2), ORC JIT & Synthesis for sum_to
// ============================================================================

void test_while_llvm_jit_and_synthesis_sum_to() {
    using namespace telos;

    // 3a. sum_to lowers to LLVM 18 at -O0 and -O2, passes llvm::verifyModule, runs accurately via JIT
    {
        TelosModule mod = make_mod_with_fn(make_sum_to_fn());
        mod.tests.push_back(TestDecl{"test:sum_0", "fn:sum_to", {Expr::make_i32(0)}, Expr::make_i32(0), false});
        mod.tests.push_back(TestDecl{"test:sum_10", "fn:sum_to", {Expr::make_i32(10)}, Expr::make_i32(55), false});
        mod.tests.push_back(TestDecl{"test:sum_100", "fn:sum_to", {Expr::make_i32(100)}, Expr::make_i32(5050), false});

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        CHECK(ver.ok);
        CHECK(ver.verified.has_value());
        CHECK(ver.report.loops_proved == 1);
        if (!ver.verified.has_value()) {
            return;
        }

        const CodegenResult ir_o0 = TelosLlvmBackend::emit_ir(
            *ver.verified, CodegenOptions{.opt_level = OptLevel::O0, .emit_node_metadata = true});
        CHECK(ir_o0.ok);
        CHECK(ir_o0.llvm_ir.find("while.cond") != std::string::npos);
        CHECK(ir_o0.llvm_ir.find("while.body") != std::string::npos);
        CHECK(ir_o0.llvm_ir.find("while.end") != std::string::npos);
        CHECK(ir_o0.llvm_ir.find("!telos.node_id") != std::string::npos);

        const CodegenResult ir_o2 = TelosLlvmBackend::emit_ir(
            *ver.verified, CodegenOptions{.opt_level = OptLevel::O2, .emit_node_metadata = false});
        CHECK(ir_o2.ok);

        const TestSuiteRunResult run_o0 = TelosLlvmBackend::run_tests_jit(
            *ver.verified, CodegenOptions{.opt_level = OptLevel::O0});
        CHECK(run_o0.ok);
        CHECK(run_o0.passed_tests == 3);
        CHECK(run_o0.failed_tests == 0);

        const TestSuiteRunResult run_o2 = TelosLlvmBackend::run_tests_jit(
            *ver.verified, CodegenOptions{.opt_level = OptLevel::O2});
        CHECK(run_o2.ok);
        CHECK(run_o2.passed_tests == 3);
        CHECK(run_o2.failed_tests == 0);
        CHECK(std::fabs(run_o2.coverage.coverage_pct - 100.0) < 1e-9);
    }

    // 3b. Synthesize L0 (n == 0) & L1 (n > 0) tests for sum_to -> 100% coverage & all pass JIT
    {
        const TelosModule base = make_mod_with_fn(make_sum_to_fn());
        const TelosVerifyOutcome ver = TelosVerifier::verify(base);
        CHECK(ver.ok && ver.verified.has_value());
        if (!ver.verified.has_value()) {
            return;
        }

        const TestSynthesisResult synth = TelosLlvmBackend::synthesize_tests_jit(*ver.verified);
        CHECK(synth.ok);
        CHECK(synth.synthesized_tests.size() == 2);
        CHECK(synth.before_coverage.total_feasible_paths == 2);
        CHECK(synth.before_coverage.covered_paths == 0);
        CHECK(synth.after_coverage.total_feasible_paths == 2);
        CHECK(synth.after_coverage.covered_paths == 2);
        CHECK(std::fabs(synth.after_coverage.coverage_pct - 100.0) < 1e-9);

        bool saw_zero = false;
        bool saw_pos = false;
        for (const auto& t : synth.synthesized_tests) {
            CHECK(t.synthesized);
            CHECK(t.args.size() == 1);
            CHECK(t.expected_ret.has_value());
            if (const auto* n_lit = std::get_if<Expr::LitI32>(&t.args[0].node)) {
                if (n_lit->value == 0) {
                    saw_zero = true;
                } else if (n_lit->value > 0) {
                    saw_pos = true;
                }
            }
        }
        CHECK(saw_zero);
        CHECK(saw_pos);

        TelosPatch patch;
        patch.upsert_tests = synth.synthesized_tests;
        TelosVerifyOptions strict_opts;
        strict_opts.require_path_complete_tests = true;
        const PatchOutcome patched = TelosVerifier::apply_and_verify_patch(base, patch, strict_opts);
        CHECK(patched.ok);
        CHECK(patched.verified.has_value());
        if (patched.verified.has_value()) {
            const TestSuiteRunResult run = TelosLlvmBackend::run_tests_jit(*patched.verified);
            CHECK(run.ok);
            CHECK(run.passed_tests == 2);
            CHECK(run.failed_tests == 0);
        }
    }
}

// ============================================================================
// Test 4: Stmt::While AOT C ABI Parity vs clang-18 -O2
// ============================================================================

void test_while_aot_c_abi_parity_with_clang() {
    using namespace telos;

    TempDirGuard tmp("telos_while_parity");

    const TelosModule mod = make_mod_with_fn(make_sum_to_fn());
    const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
    CHECK(ver.ok && ver.verified.has_value());
    if (!ver.verified.has_value()) {
        return;
    }

    const auto telos_o = tmp.dir / "sum_to.o";
    const auto telos_h = tmp.dir / "sum_to.h";
    const auto harness_c = tmp.dir / "harness.c";
    const auto telos_exe = tmp.dir / "sum_to_telos";

    const auto clang_cpp = tmp.dir / "sum_to_ref.cpp";
    const auto clang_o = tmp.dir / "sum_to_ref.o";
    const auto clang_exe = tmp.dir / "sum_to_clang";

    const CodegenResult obj_res = TelosLlvmBackend::emit_object(
        *ver.verified, telos_o.string(), CodegenOptions{.opt_level = OptLevel::O2});
    if (!obj_res.ok) {
        std::cerr << "emit_object error: " << obj_res.error << "\n";
    }
    CHECK(obj_res.ok);

    const std::string hdr = TelosLlvmBackend::emit_c_header(*ver.verified);
    CHECK(hdr.find("int32_t sum_to(int32_t n);") != std::string::npos);
    CHECK(write_text_file(telos_h, hdr));

    const char* harness_src =
        "#include \"sum_to.h\"\n"
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "    const int32_t inputs[] = {0, 1, 5, 10, 100, 1000};\n"
        "    for (size_t i = 0; i < sizeof(inputs) / sizeof(inputs[0]); ++i) {\n"
        "        printf(\"%d:%d\\n\", (int)inputs[i], (int)sum_to(inputs[i]));\n"
        "    }\n"
        "    return 0;\n"
        "}\n";
    CHECK(write_text_file(harness_c, harness_src));

    const char* clang_ref_src =
        "#include <stdint.h>\n"
        "extern \"C\" int32_t sum_to(int32_t n) {\n"
        "    int32_t i = 0;\n"
        "    int32_t acc = 0;\n"
        "    while (i < n) {\n"
        "        i = i + 1;\n"
        "        acc = acc + i;\n"
        "    }\n"
        "    return acc;\n"
        "}\n";
    CHECK(write_text_file(clang_cpp, clang_ref_src));

    // Compile Telos C harness against sum_to.o
    const ProcResult telos_build = spawn_process(
        {
            "cc",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            harness_c.string(),
            telos_o.string(),
            "-o",
            telos_exe.string(),
        },
        true);
    if (telos_build.exit_code != 0) {
        std::cerr << "telos harness build stderr: " << telos_build.stderr_data << "\n";
    }
    CHECK(telos_build.spawned && telos_build.exit_code == 0);

    // Compile reference clang-18 -O2 C++ sum_to implementation + link with the same C harness
    const ProcResult clang_compile = spawn_process(
        {
            "clang-18",
            "-O2",
            "-fPIC",
            "-fno-exceptions",
            "-fno-rtti",
            "-c",
            clang_cpp.string(),
            "-o",
            clang_o.string(),
        },
        true);
    if (clang_compile.exit_code != 0) {
        std::cerr << "clang-18 compile stderr: " << clang_compile.stderr_data << "\n";
    }
    CHECK(clang_compile.spawned && clang_compile.exit_code == 0);

    const ProcResult clang_build = spawn_process(
        {
            "cc",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            harness_c.string(),
            clang_o.string(),
            "-o",
            clang_exe.string(),
        },
        true);
    if (clang_build.exit_code != 0) {
        std::cerr << "clang harness build stderr: " << clang_build.stderr_data << "\n";
    }
    CHECK(clang_build.spawned && clang_build.exit_code == 0);

    const ProcResult run_telos = spawn_process({telos_exe.string()}, false);
    const ProcResult run_clang = spawn_process({clang_exe.string()}, false);

    CHECK(run_telos.spawned && run_clang.spawned);
    CHECK(run_telos.exit_code == 0);
    CHECK(run_clang.exit_code == 0);
    CHECK(run_telos.stderr_data.empty());
    CHECK(run_clang.stderr_data.empty());

    const std::string expected_stdout =
        "0:0\n"
        "1:1\n"
        "5:15\n"
        "10:55\n"
        "100:5050\n"
        "1000:500500\n";
    CHECK(run_telos.stdout_data == expected_stdout);
    CHECK(run_clang.stdout_data == expected_stdout);
    CHECK(run_telos.stdout_data == run_clang.stdout_data);
}

// ============================================================================
// Test 5: Expanded Edge Cases (U8, While+If, Internal Fn, INT64_MIN, >64 Paths, Safe Div)
// ============================================================================

void test_expanded_edge_cases() {
    using namespace telos;

    // 5a. End-to-end U8 function (verify -> synthesize -> patch -> run_tests_jit)
    //     + out-of-range U8 test literal rejection (256, -1, Unary::Neg)
    {
        FuncDecl fn;
        fn.id = "fn:pick_u8";
        fn.name = "pick_u8";
        fn.export_c = true;
        fn.params = {
            ParamDecl{"take_a", TelosType{TypeKind::Bool}},
            ParamDecl{"a", TelosType{TypeKind::U8}},
            ParamDecl{"b", TelosType{TypeKind::U8}},
        };
        fn.ret_type = TelosType{TypeKind::U8};

        Stmt::If if_s;
        if_s.cond = Expr::make_var("take_a");
        if_s.then_body.push_back(Stmt::Return{Expr::make_var("a")});
        if_s.else_body.push_back(Stmt::Return{Expr::make_var("b")});
        fn.body.push_back(std::move(if_s));

        const TelosModule base = make_mod_with_fn(std::move(fn));
        const TelosVerifyOutcome ver = TelosVerifier::verify(base);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const TestSynthesisResult synth = TelosLlvmBackend::synthesize_tests_jit(*ver.verified);
            CHECK(synth.ok);
            CHECK(synth.synthesized_tests.size() == 2);
            CHECK(std::fabs(synth.after_coverage.coverage_pct - 100.0) < 1e-9);

            TelosPatch patch;
            patch.upsert_tests = synth.synthesized_tests;
            TelosVerifyOptions strict_opts;
            strict_opts.require_path_complete_tests = true;
            const PatchOutcome patched = TelosVerifier::apply_and_verify_patch(base, patch, strict_opts);
            CHECK(patched.ok && patched.verified.has_value());
            if (patched.verified.has_value()) {
                const TestSuiteRunResult run = TelosLlvmBackend::run_tests_jit(*patched.verified);
                CHECK(run.ok);
                CHECK(run.passed_tests == 2);
                CHECK(run.failed_tests == 0);
            }
        }

        // Out-of-range U8 test literals must be rejected by typecheck
        {
            TelosModule bad = base;
            bad.tests.push_back(TestDecl{
                "test:u8_too_high",
                "fn:pick_u8",
                {Expr::make_bool(true), Expr::make_i32(256), Expr::make_i32(0)},
                Expr::make_i32(0),
                false,
            });
            const TelosVerifyOutcome bad_ver = TelosVerifier::verify(bad);
            CHECK(!bad_ver.ok);
            CHECK(find_diag(bad_ver.diagnostics, "OutOfRange") != nullptr);
        }
        {
            TelosModule bad = base;
            bad.tests.push_back(TestDecl{
                "test:u8_neg",
                "fn:pick_u8",
                {Expr::make_bool(true), Expr::make_i32(-1), Expr::make_i32(0)},
                Expr::make_i32(0),
                false,
            });
            const TelosVerifyOutcome bad_ver = TelosVerifier::verify(bad);
            CHECK(!bad_ver.ok);
            CHECK(find_diag(bad_ver.diagnostics, "OutOfRange") != nullptr);
        }
        {
            TelosModule bad = base;
            bad.tests.push_back(TestDecl{
                "test:u8_unary_neg",
                "fn:pick_u8",
                {Expr::make_bool(true), Expr::make_unary(UnaryOp::Neg, Expr::make_i32(1)), Expr::make_i32(0)},
                Expr::make_i32(0),
                false,
            });
            const TelosVerifyOutcome bad_ver = TelosVerifier::verify(bad);
            CHECK(!bad_ver.ok);
            CHECK(find_diag(bad_ver.diagnostics, "TypeMismatch") != nullptr);
        }
        {
            TelosModule bad = base;
            bad.tests.push_back(TestDecl{
                "test:u8_ret_too_high",
                "fn:pick_u8",
                {Expr::make_bool(true), Expr::make_i32(10), Expr::make_i32(20)},
                Expr::make_i32(256),
                false,
            });
            const TelosVerifyOutcome bad_ver = TelosVerifier::verify(bad);
            CHECK(!bad_ver.ok);
            CHECK(find_diag(bad_ver.diagnostics, "OutOfRange") != nullptr);
        }
    }

    // 5b. While-followed-by-If exercising post-loop invariant summary & downstream branch synthesis
    {
        FuncDecl fn;
        fn.id = "fn:count_classify";
        fn.name = "count_classify";
        fn.export_c = true;
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};

        fn.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Lte, Expr::make_i32(0), Expr::make_var("n")),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("n"), Expr::make_i32(20))));
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(1)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("result"), Expr::make_i32(2))));

        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            {Expr::make_binary(
                BinaryOp::And,
                Expr::make_binary(BinaryOp::Lte, Expr::make_i32(0), Expr::make_var("i")),
                Expr::make_binary(BinaryOp::Lte, Expr::make_var("i"), Expr::make_var("n")))},
            Expr::make_binary(BinaryOp::Sub, Expr::make_var("n"), Expr::make_var("i")),
            {Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1))}}));

        Stmt::If post_if;
        post_if.cond = Expr::make_binary(BinaryOp::Gt, Expr::make_var("i"), Expr::make_i32(5));
        post_if.then_body.push_back(Stmt::Return{Expr::make_i32(2)});
        post_if.else_body.push_back(Stmt::Return{Expr::make_i32(1)});
        fn.body.push_back(std::move(post_if));

        const TelosModule base = make_mod_with_fn(std::move(fn));
        const TelosVerifyOutcome ver = TelosVerifier::verify(base);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const TestSynthesisResult synth = TelosLlvmBackend::synthesize_tests_jit(*ver.verified);
            CHECK(synth.ok);
            // 3 feasible paths: L0F (n==0), L1T (n>5 -> ret 2), L1F (1<=n<=5 -> ret 1)
            CHECK(synth.synthesized_tests.size() == 3);
            CHECK(std::fabs(synth.after_coverage.coverage_pct - 100.0) < 1e-9);

            bool saw_ret_1 = false;
            bool saw_ret_2 = false;
            for (const auto& t : synth.synthesized_tests) {
                if (t.expected_ret == Expr::make_i32(1)) {
                    saw_ret_1 = true;
                } else if (t.expected_ret == Expr::make_i32(2)) {
                    saw_ret_2 = true;
                }
            }
            CHECK(saw_ret_1 && saw_ret_2);

            TelosPatch patch;
            patch.upsert_tests = synth.synthesized_tests;
            TelosVerifyOptions strict_opts;
            strict_opts.require_path_complete_tests = true;
            const PatchOutcome patched = TelosVerifier::apply_and_verify_patch(base, patch, strict_opts);
            CHECK(patched.ok && patched.verified.has_value());
            if (patched.verified.has_value()) {
                const TestSuiteRunResult run = TelosLlvmBackend::run_tests_jit(*patched.verified);
                CHECK(run.ok);
                CHECK(run.passed_tests == 3);
                CHECK(run.failed_tests == 0);
            }
        }
    }

    // 5c. Internal (export_c = false) function tested directly via run_tests_jit
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "internal_fn_test_mod";

        FuncDecl helper;
        helper.id = "fn:internal_double";
        helper.name = "internal_double";
        helper.export_c = false;
        helper.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        helper.ret_type = TelosType{TypeKind::I32};
        helper.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i32(-1000)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("x"), Expr::make_i32(1000))));
        helper.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_var("result"),
            Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_var("x"))));
        helper.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_var("x"))});
        mod.functions.push_back(std::move(helper));

        FuncDecl wrapper;
        wrapper.id = "fn:exported_wrap";
        wrapper.name = "exported_wrap";
        wrapper.export_c = true;
        wrapper.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        wrapper.ret_type = TelosType{TypeKind::I32};
        wrapper.requires_exprs.push_back(Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("x"), Expr::make_i32(-1000)),
            Expr::make_binary(BinaryOp::Lte, Expr::make_var("x"), Expr::make_i32(1000))));
        wrapper.body.push_back(Stmt::Return{
            Expr::make_call("fn:internal_double", {Expr::make_var("x")})});
        mod.functions.push_back(std::move(wrapper));

        mod.tests.push_back(TestDecl{
            "test:internal_21",
            "fn:internal_double",
            {Expr::make_i32(21)},
            Expr::make_i32(42),
            false,
        });

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const TestSuiteRunResult run = TelosLlvmBackend::run_tests_jit(*ver.verified);
            CHECK(run.ok);
            CHECK(run.passed_tests == 1);
            CHECK(run.failed_tests == 0);
        }
    }

    // 5d. INT64_MIN unary negation literal + direct check_ensures_for_concrete_io checks
    {
        FuncDecl id64;
        id64.id = "fn:id_i64";
        id64.name = "id_i64";
        id64.export_c = true;
        id64.params = {ParamDecl{"x", TelosType{TypeKind::I64}}};
        id64.ret_type = TelosType{TypeKind::I64};
        id64.body.push_back(Stmt::Return{Expr::make_var("x")});

        TelosModule mod = make_mod_with_fn(std::move(id64));
        const int64_t i64_min = std::numeric_limits<int64_t>::min();
        mod.tests.push_back(TestDecl{
            "test:neg_i64_min",
            "fn:id_i64",
            {Expr::make_unary(UnaryOp::Neg, Expr::make_i64(i64_min))},
            Expr::make_i64(i64_min),
            false,
        });

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const TestSuiteRunResult run = TelosLlvmBackend::run_tests_jit(*ver.verified);
            CHECK(run.ok);
            CHECK(run.passed_tests == 1);
            CHECK(run.failed_tests == 0);
        }

        const TelosModule clamp_mod = make_mod_with_fn(make_clamp_fn());
        CHECK(TelosTestEngine::check_ensures_for_concrete_io(
            clamp_mod,
            "fn:clamp",
            {Expr::make_i32(5), Expr::make_i32(0), Expr::make_i32(10)},
            Expr::make_i32(5)));
        CHECK(!TelosTestEngine::check_ensures_for_concrete_io(
            clamp_mod,
            "fn:clamp",
            {Expr::make_i32(5), Expr::make_i32(0), Expr::make_i32(10)},
            Expr::make_i32(99)));
        CHECK(!TelosTestEngine::check_ensures_for_concrete_io(
            clamp_mod,
            "fn:clamp",
            {Expr::make_i32(5), Expr::make_i32(0), Expr::make_i32(10)},
            std::nullopt));
        CHECK(!TelosTestEngine::check_ensures_for_concrete_io(
            clamp_mod,
            "fn:does_not_exist",
            {Expr::make_i32(5)},
            Expr::make_i32(5)));
    }

    // 5e. >64-path function (7 sequential independent ifs = 128 paths) respects kMaxSynthPathsPerFn
    {
        FuncDecl fn;
        fn.id = "fn:seven_ifs";
        fn.name = "seven_ifs";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        for (int k = 0; k < 7; ++k) {
            fn.params.push_back(ParamDecl{"b" + std::to_string(k), TelosType{TypeKind::Bool}});
        }
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        for (int k = 0; k < 7; ++k) {
            Stmt::If if_k;
            if_k.cond = Expr::make_var("b" + std::to_string(k));
            if_k.then_body.push_back(Stmt::Assign{
                "acc",
                Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i32(1 << k)),
            });
            fn.body.push_back(std::move(if_k));
        }
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});

        const TelosModule base = make_mod_with_fn(std::move(fn));
        const TestAuditResult audit =
            TelosTestEngine::audit_and_measure_coverage(base, /*require_path_complete=*/false);
        CHECK(audit.coverage.total_feasible_paths == kMaxSynthPathsPerFn);
        CHECK(audit.coverage.total_feasible_paths <= 64);

        const TelosVerifyOutcome ver = TelosVerifier::verify(base);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const TestSynthesisResult synth = TelosLlvmBackend::synthesize_tests_jit(*ver.verified);
            CHECK(synth.ok);
            CHECK(synth.synthesized_tests.size() == kMaxSynthPathsPerFn);
            CHECK(std::fabs(synth.after_coverage.coverage_pct - 100.0) < 1e-9);
        }
    }

    // 5f. Guarded & short-circuit Div synthesis never triggers SIGFPE (b != 0 && !(a==INT_MIN && b==-1))
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "safe_div_synth_mod";

        // Uncontracted guarded-zero div where a == INT32_MIN is forced on the then branch:
        // Without bvsdiv_no_overflow(a, b) in test_engine, Z3 could pick b == -1 and SIGFPE!
        FuncDecl min_div;
        min_div.id = "fn:min_div";
        min_div.name = "min_div";
        min_div.export_c = true;
        min_div.params = {ParamDecl{"b", TelosType{TypeKind::I32}}};
        min_div.ret_type = TelosType{TypeKind::I32};
        Stmt::If if_nz;
        if_nz.cond = Expr::make_binary(BinaryOp::Neq, Expr::make_var("b"), Expr::make_i32(0));
        if_nz.then_body.push_back(Stmt::Return{Expr::make_binary(
            BinaryOp::Div,
            Expr::make_i32(std::numeric_limits<int32_t>::min()),
            Expr::make_var("b"))});
        if_nz.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        min_div.body.push_back(std::move(if_nz));
        mod.functions.push_back(std::move(min_div));

        // Short-circuit guarded div: (b != 0) && (100 / b > 5)
        FuncDecl sc_div;
        sc_div.id = "fn:short_circuit_div";
        sc_div.name = "short_circuit_div";
        sc_div.export_c = true;
        sc_div.params = {ParamDecl{"b", TelosType{TypeKind::I32}}};
        sc_div.ret_type = TelosType{TypeKind::I32};
        Stmt::If if_sc;
        if_sc.cond = Expr::make_binary(
            BinaryOp::And,
            Expr::make_binary(BinaryOp::Neq, Expr::make_var("b"), Expr::make_i32(0)),
            Expr::make_binary(
                BinaryOp::Gt,
                Expr::make_binary(BinaryOp::Div, Expr::make_i32(100), Expr::make_var("b")),
                Expr::make_i32(5)));
        if_sc.then_body.push_back(Stmt::Return{Expr::make_i32(1)});
        if_sc.else_body.push_back(Stmt::Return{Expr::make_i32(0)});
        sc_div.body.push_back(std::move(if_sc));
        mod.functions.push_back(std::move(sc_div));

        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const TestSynthesisResult synth = TelosLlvmBackend::synthesize_tests_jit(*ver.verified);
            CHECK(synth.ok);
            CHECK(synth.synthesized_tests.size() == 4);
            CHECK(std::fabs(synth.after_coverage.coverage_pct - 100.0) < 1e-9);

            TelosPatch patch;
            patch.upsert_tests = synth.synthesized_tests;
            TelosVerifyOptions strict_opts;
            strict_opts.require_path_complete_tests = true;
            const PatchOutcome patched = TelosVerifier::apply_and_verify_patch(mod, patch, strict_opts);
            CHECK(patched.ok && patched.verified.has_value());
            if (patched.verified.has_value()) {
                const TestSuiteRunResult run = TelosLlvmBackend::run_tests_jit(*patched.verified);
                CHECK(run.ok);
                CHECK(run.passed_tests == 4);
                CHECK(run.failed_tests == 0);
            }
        }
    }
}

void test_path_coverage_truncated_flag() {
    using namespace telos;

    // 1. Single-variable linear ordering (8 feasible paths <= 64): truncated == false
    {
        TelosModule mod;
        mod.ir_version = 2;
        mod.module_name = "trunc_linear";

        FuncDecl fn;
        fn.id = "fn:linear_paths";
        fn.name = "linear_paths";
        fn.export_c = true;
        fn.params = {{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        for (int i = 0; i < 7; ++i) {
            fn.body.push_back(Stmt::If{
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(i * 10)),
                {Stmt::Assign{
                    "acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i32(1))}},
                {},
            });
        }
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod.functions.push_back(std::move(fn));

        const auto audit = TelosTestEngine::audit_and_measure_coverage(mod, false, 5000);
        CHECK(!audit.coverage.truncated);
        CHECK(audit.coverage.total_feasible_paths == 8);
    }

    // 2. Exact cap boundary: 6 independent bool params -> 2^6 = 64 feasible paths (<= 64 -> truncated == false)
    {
        TelosModule mod_exact;
        mod_exact.ir_version = 2;
        mod_exact.module_name = "trunc_exact_64";

        FuncDecl fn;
        fn.id = "fn:six_bools";
        fn.name = "six_bools";
        fn.export_c = true;
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        for (int i = 0; i < 6; ++i) {
            const std::string p = "b" + std::to_string(i);
            fn.params.push_back({p, TelosType{TypeKind::Bool}});
            fn.body.push_back(Stmt::If{
                Expr::make_var(p),
                {Stmt::Assign{
                    "acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i32(1))}},
                {},
            });
        }
        fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod_exact.functions.push_back(std::move(fn));

        const auto audit = TelosTestEngine::audit_and_measure_coverage(mod_exact, false, 5000);
        CHECK(!audit.coverage.truncated);
        CHECK(audit.coverage.total_feasible_paths == kMaxSynthPathsPerFn);
    }

    // 3. Exceeds cap: 7 independent bool params -> 2^7 = 128 feasible paths (> 64 -> truncated == true)
    {
        TelosModule mod2;
        mod2.ir_version = 2;
        mod2.module_name = "trunc_bools";

        FuncDecl fn2;
        fn2.id = "fn:seven_bools";
        fn2.name = "seven_bools";
        fn2.export_c = true;
        fn2.ret_type = TelosType{TypeKind::I32};
        fn2.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        for (int i = 0; i < 7; ++i) {
            const std::string p = "b" + std::to_string(i);
            fn2.params.push_back({p, TelosType{TypeKind::Bool}});
            fn2.body.push_back(Stmt::If{
                Expr::make_var(p),
                {Stmt::Assign{
                    "acc", Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"), Expr::make_i32(1))}},
                {},
            });
        }
        fn2.body.push_back(Stmt::Return{Expr::make_var("acc")});
        mod2.functions.push_back(std::move(fn2));

        const auto audit2 = TelosTestEngine::audit_and_measure_coverage(mod2, false, 5000);
        CHECK(audit2.coverage.truncated);
        CHECK(audit2.coverage.total_feasible_paths == kMaxSynthPathsPerFn);
    }
}

void test_bitnot_postcondition_audit() {
    using namespace telos;

    auto make_bitnot_base = []() {
        FuncDecl fn;
        fn.id = "fn:bitnot_i32";
        fn.name = "bitnot_i32";
        fn.export_c = true;
        fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Pure;
        fn.ensures_exprs.push_back(Expr::make_binary(
            BinaryOp::Eq,
            Expr::make_var("result"),
            Expr::make_unary(UnaryOp::BitNot, Expr::make_var("x"))));
        fn.body.push_back(Stmt::Return{Expr::make_unary(UnaryOp::BitNot, Expr::make_var("x"))});
        return make_mod_with_fn(std::move(fn));
    };

    // Valid test: ~5 == -6 -> TelosVerifier::verify PASSES and JIT execution PASSES
    {
        TelosModule mod = make_bitnot_base();
        mod.tests.push_back(TestDecl{
            "test:bitnot_valid",
            "fn:bitnot_i32",
            {Expr::make_i32(5)},
            Expr::make_i32(-6),
            false,
        });
        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        CHECK(ver.ok && ver.verified.has_value());
        CHECK(find_diag(ver.diagnostics, "TestContradictsPostcondition") == nullptr);
        CHECK(TelosTestEngine::check_ensures_for_concrete_io(
            mod, "fn:bitnot_i32", {Expr::make_i32(5)}, Expr::make_i32(-6)));
        CHECK(!TelosTestEngine::check_ensures_for_concrete_io(
            mod, "fn:bitnot_i32", {Expr::make_i32(5)}, Expr::make_i32(-5)));
        if (ver.verified.has_value()) {
            const TestSuiteRunResult run = TelosLlvmBackend::run_tests_jit(*ver.verified);
            CHECK(run.ok);
            CHECK(run.passed_tests == 1);
            CHECK(run.failed_tests == 0);
        }
    }

    // Contradictory test: expected=-5 (-x instead of ~x) -> FAILS with TestContradictsPostcondition
    {
        TelosModule mod = make_bitnot_base();
        mod.tests.push_back(TestDecl{
            "test:bitnot_wrong_neg",
            "fn:bitnot_i32",
            {Expr::make_i32(5)},
            Expr::make_i32(-5),
            false,
        });
        const TelosVerifyOutcome ver = TelosVerifier::verify(mod);
        CHECK(!ver.ok);
        CHECK(!ver.verified.has_value());
        CHECK(find_diag(ver.diagnostics, "TestContradictsPostcondition") != nullptr);
    }
}

void test_require_path_complete_skips_non_scalar_param_fns() {
    using namespace telos;

    TelosModule base;
    base.ir_version = 5;
    base.module_name = "slice_path_complete";

    // Function taking slice<u8> (non-scalar literal parameter)
    FuncDecl slice_fn;
    slice_fn.id = "fn:slice_len_u64";
    slice_fn.name = "slice_len_u64";
    slice_fn.visibility = Visibility::Public;
    slice_fn.export_c = true;
    slice_fn.params = {ParamDecl{"buf", TelosType::make_slice(TelosType{TypeKind::U8})}};
    slice_fn.ret_type = TelosType{TypeKind::I64};
    slice_fn.body.push_back(Stmt::Return{Expr::make_slice_len(Expr::make_var("buf"))});
    base.functions.push_back(std::move(slice_fn));

    // Function taking scalar param but returning non-scalar result<i64, i32>
    FuncDecl res_fn;
    res_fn.id = "fn:checked_pos";
    res_fn.name = "checked_pos";
    res_fn.visibility = Visibility::Public;
    res_fn.export_c = true;
    res_fn.params = {ParamDecl{"x", TelosType{TypeKind::I64}}};
    res_fn.ret_type = TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
    {
        Stmt::If if_s;
        if_s.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i64(0));
        if_s.then_body.push_back(Stmt::Return{Expr::make_err(
            TelosType{TypeKind::I64}, TelosType{TypeKind::I32}, Expr::make_i32(-1))});
        if_s.else_body.push_back(Stmt::Return{Expr::make_ok(
            TelosType{TypeKind::I64}, TelosType{TypeKind::I32}, Expr::make_var("x"))});
        res_fn.body.push_back(std::move(if_s));
    }
    base.functions.push_back(std::move(res_fn));

    // Scalar helper function with 2 feasible paths
    FuncDecl scalar_fn;
    scalar_fn.id = "fn:clamp_pos";
    scalar_fn.name = "clamp_pos";
    scalar_fn.visibility = Visibility::Public;
    scalar_fn.export_c = true;
    scalar_fn.params = {ParamDecl{"x", TelosType{TypeKind::I32}}};
    scalar_fn.ret_type = TelosType{TypeKind::I32};
    {
        Stmt::If if_s;
        if_s.cond = Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(0));
        if_s.then_body.push_back(Stmt::Return{Expr::make_i32(0)});
        if_s.else_body.push_back(Stmt::Return{Expr::make_var("x")});
        scalar_fn.body.push_back(std::move(if_s));
    }
    base.functions.push_back(std::move(scalar_fn));

    TelosVerifyOptions strict_opts;
    strict_opts.require_path_complete_tests = true;

    // Without tests: scalar helper is uncovered (2 UncoveredFeasiblePath),
    // and BOTH slice<u8>-param and result<i64, i32>-return functions are cleanly skipped!
    {
        const TelosVerifyOutcome ver = TelosVerifier::verify(base, strict_opts);
        CHECK(!ver.ok);
        CHECK(find_diag(ver.diagnostics, "ProofTimeout") == nullptr);
        CHECK(count_diags(ver.diagnostics, "UncoveredFeasiblePath") == 2);
    }

    // synthesize_tests_jit cleanly synthesizes the 2 scalar tests without failing on result<i64,i32> or slice<u8>
    {
        const TelosVerifyOutcome ver = TelosVerifier::verify(base);
        CHECK(ver.ok && ver.verified.has_value());
        if (ver.verified.has_value()) {
            const TestSynthesisResult synth = TelosLlvmBackend::synthesize_tests_jit(*ver.verified);
            CHECK(synth.ok);
            CHECK(synth.synthesized_tests.size() == 2);
            CHECK(std::fabs(synth.after_coverage.coverage_pct - 100.0) < 1e-9);
        }
    }

    // With tests covering both paths of scalar helper: strict require_path_complete PASSES 100%!
    {
        TelosModule covered = base;
        covered.tests.push_back(TestDecl{
            "test:clamp_neg", "fn:clamp_pos", {Expr::make_i32(-5)}, Expr::make_i32(0), false});
        covered.tests.push_back(TestDecl{
            "test:clamp_pos", "fn:clamp_pos", {Expr::make_i32(7)}, Expr::make_i32(7), false});
        const TelosVerifyOutcome ver = TelosVerifier::verify(covered, strict_opts);
        CHECK(ver.ok && ver.verified.has_value());
        CHECK(find_diag(ver.diagnostics, "ProofTimeout") == nullptr);
        CHECK(ver.report.feasible_paths == 2);
        CHECK(ver.report.covered_paths == 2);
    }
}

}  // namespace

int main() {
    test_t_models_s_contract_audit();
    test_path_completeness_and_synthesis_clamp();
    test_while_llvm_jit_and_synthesis_sum_to();
    test_while_aot_c_abi_parity_with_clang();
    test_expanded_edge_cases();
    test_path_coverage_truncated_flag();
    test_bitnot_postcondition_audit();
    test_require_path_complete_skips_non_scalar_param_fns();

    std::cout << "test_telos_tests: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
