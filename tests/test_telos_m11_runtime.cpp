#include "telos/codec.hpp"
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
    if (args.empty()) return res;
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
        for (const auto& a : args) argv.push_back(const_cast<char*>(a.c_str()));
        argv.push_back(nullptr);
        if (use_path) execvp(argv[0], argv.data());
        else execv(argv[0], argv.data());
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
    if (WIFEXITED(status)) res.exit_code = WEXITSTATUS(status);
    else if (WIFSIGNALED(status)) res.exit_code = 128 + WTERMSIG(status);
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

void dump_codec_diagnostics(const std::vector<dendron::synth::RepairDiagnostic>& diags,
                            std::string_view label) {
    for (const auto& d : diags) {
        std::cerr << "  [" << label << "] " << d.code << " at " << d.json_path
                  << ": " << d.message << "\n";
    }
}

bool compile_and_run_c_harness(const telos::TelosModule& mod,
                               const std::string& c_harness_src,
                               const std::string& label,
                               ProcResult& run_out) {
    using namespace telos;
    const auto vres = TelosVerifier::verify(mod);
    dump_verify_diagnostics(vres, label);
    CHECK(vres.ok);
    if (!vres.ok || !vres.verified.has_value()) return false;

    TempDirGuard tmp("telos_m11_" + label);
    const auto obj_path = tmp.dir / (label + ".o");
    const auto hdr_path = tmp.dir / (label + ".h");
    const auto c_path = tmp.dir / "harness.c";
    const auto bin_path = tmp.dir / "harness_bin";

    const auto cres = TelosLlvmBackend::emit_object(
        *vres.verified, obj_path.string(), CodegenOptions{.opt_level = OptLevel::O2});
    if (!cres.ok) {
        std::cerr << "[CODEGEN FAIL] " << label << ": " << cres.error << "\n";
    }
    CHECK(cres.ok);
    if (!cres.ok) return false;

    const std::string hdr = TelosLlvmBackend::emit_c_header(*vres.verified);
    {
        std::ofstream hf(hdr_path);
        hf << hdr;
    }
    {
        std::ofstream cf(c_path);
        cf << "#include \"" << hdr_path.filename().string() << "\"\n" << c_harness_src;
    }

    const ProcResult cc = spawn_process(
        {"cc", "-O2", "-Wall", "-Wextra", "-I", tmp.dir.string(),
         c_path.string(), obj_path.string(), "-o", bin_path.string(), "-lpthread"},
        /*use_path=*/true);
    if (!cc.spawned || cc.exit_code != 0) {
        std::cerr << "[CC FAIL] " << label << ":\n" << cc.stderr_data << "\n";
    }
    CHECK(cc.spawned && cc.exit_code == 0);
    if (!cc.spawned || cc.exit_code != 0) return false;

    run_out = spawn_process({bin_path.string()}, /*use_path=*/false);
    if (!run_out.spawned || run_out.exit_code != 0) {
        std::cerr << "[RUN FAIL] " << label << " exit=" << run_out.exit_code
                  << "\nstdout: " << run_out.stdout_data
                  << "\nstderr: " << run_out.stderr_data << "\n";
    }
    return run_out.spawned;
}

// ============================================================================
// Test 1: Tri-format codec round-trip (S-expr <-> JSON <-> Lite3) for IR v10
// ============================================================================

void test_ir_v10_tri_format_roundtrip() {
    std::cout << "  [1] test_ir_v10_tri_format_roundtrip...\n";
    using namespace telos;

    const std::string src = R"SEXPR(
(module "m11_roundtrip"
  (ir_version 10)
  (fn "fn:fact" (name "fact") (export_c false)
    (params (n i64))
    (ret i64)
    (effects)
    (requires (gte (var n) (i64 0)) (lte (var n) (i64 12)))
    (ensures (gte (var result) (i64 1)))
    (decreases (var n))
    (body
      (if (lte (var n) (i64 1))
        (then (ret (i64 1)))
        (else
          (let prev i64 (call "fn:fact" (sub (var n) (i64 1))))
          (ret (var prev))))))
  (fn "fn:exercise_v10" (name "exercise_v10") (export_c false)
    (params (x u32) (y u64))
    (ret i64)
    (effects read_mem write_mem alloc thread)
    (body
      (let a (slice u8) (strz_as_slice (str_z "alpha")))
      (let b (slice u8) (strz_as_slice (str_z "beta")))
      (let c i32 (slice_cmp (var a) (var b)))
      (let e bool (slice_eq (var a) (var b)))
      (let f i64 (slice_find_byte (var a) (cast u8 (i32 112))))
      (let v (vec u8) (vec_new u8))
      (let r0 (result i64 i32) (vec_reserve (var v) (i64 32)))
      (let r1 (result i64 i32) (vec_extend_slice (var v) (var a)))
      (let ms (mut_slice u8) (vec_as_mut_slice (var v)))
      (slice_fill (var ms) (cast u8 (i32 65)))
      (vec_truncate (var v) (i64 2))
      (let buf (stack_buf u8 16) (stack_buf_zero u8 16))
      (slice_store_u16_le buf (i64 0) (u32 4660))
      (slice_store_u16_be buf (i64 2) (u32 4660))
      (slice_store_u32_be buf (i64 4) (u32 305419896))
      (slice_store_u64_be buf (i64 8) (u64 81985529216486895))
      (let u16l u32 (slice_load_u16_le (var buf) (i64 0)))
      (let u16b u32 (slice_load_u16_be (var buf) (i64 2)))
      (let u32b u32 (slice_load_u32_be (var buf) (i64 4)))
      (let u64b u64 (slice_load_u64_be (var buf) (i64 8)))
      (let z1 u32 (bit_ctz (var x)))
      (let z2 u32 (bit_clz (var x)))
      (let z3 u32 (bit_popcnt (var x)))
      (let z4 u32 (bit_bswap (var x)))
      (let z5 u64 (bit_popcnt (var y)))
      (thread_sleep_ns (i64 0))
      (ret (var f)))))
)SEXPR";

    auto dec1 = decode_sexpr(src);
    if (!dec1.ok) dump_codec_diagnostics(dec1.diagnostics, "SEXPR");
    CHECK(dec1.ok);
    if (!dec1.ok) return;
    CHECK(dec1.value.ir_version == 10);
    CHECK(uses_v10_features(dec1.value));

    const std::string json = encode_json(dec1.value);
    auto dec_json = decode_json(json);
    if (!dec_json.ok) dump_codec_diagnostics(dec_json.diagnostics, "JSON");
    CHECK(dec_json.ok);
    CHECK(dec_json.value == dec1.value);

    const auto enc_l3 = encode_lite3(dec1.value);
    CHECK(enc_l3.ok);
    if (enc_l3.ok) {
        auto dec_l3 = decode_lite3(enc_l3.value);
        if (!dec_l3.ok) dump_codec_diagnostics(dec_l3.diagnostics, "LITE3");
        CHECK(dec_l3.ok);
        CHECK(dec_l3.value == dec1.value);
    }

    const std::string sexpr2 = encode_sexpr(dec1.value);
    auto dec2 = decode_sexpr(sexpr2);
    if (!dec2.ok) dump_codec_diagnostics(dec2.diagnostics, "SEXPR2");
    CHECK(dec2.ok);
    CHECK(dec2.value == dec1.value);
}

// ============================================================================
// Test 2: Byte strings, slice ops, bulk Vec ops, endian & bit intrinsics, sleep
// ============================================================================

void test_ir_v10_runtime_primitives() {
    std::cout << "  [2] test_ir_v10_runtime_primitives...\n";
    using namespace telos;

    const std::string src = R"SEXPR(
(module "m11_prims"
  (ir_version 10)
  (fn "fn:test_bytes_and_vec" (name "test_bytes_and_vec") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects read_mem write_mem alloc)
    (body
      (if (neq (slice_len (strz_as_slice (str_z "abc"))) (i64 3)) (then (ret (i64 -1))) (else))
      (if (neq (slice_len (strz_as_slice (str_z ""))) (i64 0)) (then (ret (i64 -2))) (else))
      (if (neq (slice_cmp (strz_as_slice (str_z "abc")) (strz_as_slice (str_z "abd"))) (i32 -1)) (then (ret (i64 -3))) (else))
      (if (neq (slice_cmp (strz_as_slice (str_z "abd")) (strz_as_slice (str_z "abc"))) (i32 1)) (then (ret (i64 -4))) (else))
      (if (neq (slice_cmp (strz_as_slice (str_z "abc")) (strz_as_slice (str_z "abc"))) (i32 0)) (then (ret (i64 -5))) (else))
      (if (neq (slice_cmp (strz_as_slice (str_z "ab")) (strz_as_slice (str_z "abc"))) (i32 -1)) (then (ret (i64 -6))) (else))
      (if (neq (slice_cmp (strz_as_slice (str_z "")) (strz_as_slice (str_z ""))) (i32 0)) (then (ret (i64 -7))) (else))
      (if (not (slice_eq (strz_as_slice (str_z "abc")) (strz_as_slice (str_z "abc")))) (then (ret (i64 -8))) (else))
      (if (slice_eq (strz_as_slice (str_z "abc")) (strz_as_slice (str_z "abd"))) (then (ret (i64 -9))) (else))
      (if (not (slice_eq (strz_as_slice (str_z "")) (strz_as_slice (str_z "")))) (then (ret (i64 -10))) (else))
      (if (neq (slice_find_byte (strz_as_slice (str_z "abc")) (cast u8 (i32 98))) (i64 1)) (then (ret (i64 -11))) (else))
      (if (neq (slice_find_byte (strz_as_slice (str_z "abc")) (cast u8 (i32 122))) (i64 -1)) (then (ret (i64 -12))) (else))
      (if (neq (slice_find_byte (strz_as_slice (str_z "")) (cast u8 (i32 97))) (i64 -1)) (then (ret (i64 -13))) (else))

      (let v (vec u8) (vec_new u8))
      (let r_res (result i64 i32) (vec_reserve (var v) (i64 64)))
      (if (lt (vec_cap (var v)) (i64 64)) (then (ret (i64 -14))) (else))
      (let e1 (result i64 i32) (vec_extend_slice (var v) (strz_as_slice (str_z "abc"))))
      (let e2 (result i64 i32) (vec_extend_slice (var v) (strz_as_slice (str_z "abd"))))
      (if (neq (vec_len (var v)) (i64 6)) (then (ret (i64 -15))) (else))
      (if (not (slice_eq (vec_as_slice (var v)) (strz_as_slice (str_z "abcabd"))))
        (then (ret (i64 -16))) (else))
      (vec_truncate (var v) (i64 3))
      (if (neq (vec_len (var v)) (i64 3)) (then (ret (i64 -17))) (else))
      (if (not (slice_eq (vec_as_slice (var v)) (strz_as_slice (str_z "abc"))))
        (then (ret (i64 -18))) (else))
      (slice_fill (vec_as_mut_slice (var v)) (cast u8 (i32 88)))
      (if (not (slice_eq (vec_as_slice (var v)) (strz_as_slice (str_z "XXX"))))
        (then (ret (i64 -19))) (else))

      ;; Test vec_truncate RAII drop on non-Copy Vec<Box<i64>>
      (let bv (vec (box i64)) (vec_new (box i64)))
      (let b0 (result (box i64) i32) (box_new i64 (i64 10)))
      (let b1 (result (box i64) i32) (box_new i64 (i64 20)))
      (let b2 (result (box i64) i32) (box_new i64 (i64 30)))
      (match (var b0) (arm "Ok" p (let _ (result i64 i32) (vec_push (var bv) (var p)))) (arm "Err" _ (ret (i64 -20))))
      (match (var b1) (arm "Ok" p (let _ (result i64 i32) (vec_push (var bv) (var p)))) (arm "Err" _ (ret (i64 -21))))
      (match (var b2) (arm "Ok" p (let _ (result i64 i32) (vec_push (var bv) (var p)))) (arm "Err" _ (ret (i64 -22))))
      (vec_truncate (var bv) (i64 1))
      (if (neq (vec_len (var bv)) (i64 1)) (then (ret (i64 -23))) (else))
      (ret (i64 100))))

  (fn "fn:test_endian_and_bits" (name "test_endian_and_bits") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects read_mem write_mem)
    (body
      (let buf (stack_buf u8 16) (stack_buf_zero u8 16))
      (slice_store_u16_le buf (i64 0) (u32 4660))
      (slice_store_u16_be buf (i64 2) (u32 4660))
      (slice_store_u32_be buf (i64 4) (u32 305419896))
      (slice_store_u64_be buf (i64 8) (u64 81985529216486895))

      ;; 0x1234 LE -> bytes [0x34, 0x12]; BE -> bytes [0x12, 0x34]
      (if (neq (cast i32 (slice_index (var buf) (i64 0))) (i32 52)) (then (ret (i64 -1))) (else))
      (if (neq (cast i32 (slice_index (var buf) (i64 1))) (i32 18)) (then (ret (i64 -2))) (else))
      (if (neq (cast i32 (slice_index (var buf) (i64 2))) (i32 18)) (then (ret (i64 -3))) (else))
      (if (neq (cast i32 (slice_index (var buf) (i64 3))) (i32 52)) (then (ret (i64 -4))) (else))
      (if (neq (slice_load_u16_le (var buf) (i64 0)) (u32 4660)) (then (ret (i64 -5))) (else))
      (if (neq (slice_load_u16_be (var buf) (i64 2)) (u32 4660)) (then (ret (i64 -6))) (else))
      (if (neq (slice_load_u32_be (var buf) (i64 4)) (u32 305419896)) (then (ret (i64 -7))) (else))
      (if (neq (slice_load_u64_be (var buf) (i64 8)) (u64 81985529216486895)) (then (ret (i64 -8))) (else))
      ;; Big-endian byte 4 of 0x12345678 must be 0x12 (18)
      (if (neq (cast i32 (slice_index (var buf) (i64 4))) (i32 18)) (then (ret (i64 -9))) (else))

      ;; Bit intrinsics u32 + u64 (including 0)
      (if (neq (bit_ctz (u32 0)) (u32 32)) (then (ret (i64 -10))) (else))
      (if (neq (bit_clz (u32 0)) (u32 32)) (then (ret (i64 -11))) (else))
      (if (neq (bit_ctz (u32 40)) (u32 3)) (then (ret (i64 -12))) (else))
      (if (neq (bit_clz (u32 1)) (u32 31)) (then (ret (i64 -13))) (else))
      (if (neq (bit_popcnt (u32 255)) (u32 8)) (then (ret (i64 -14))) (else))
      (if (neq (bit_bswap (u32 305419896)) (u32 2018915346)) (then (ret (i64 -15))) (else))
      (if (neq (bit_ctz (u64 0)) (u64 64)) (then (ret (i64 -16))) (else))
      (if (neq (bit_popcnt (u64 81985529216486895)) (u64 32)) (then (ret (i64 -17))) (else))
      (ret (i64 200))))

  (fn "fn:test_sleep" (name "test_sleep") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects io thread)
    (body
      (let t0 i64 (clock_monotonic_ns))
      (thread_sleep_ns (i64 5000000))
      (let t1 i64 (clock_monotonic_ns))
      (if (lt (sub (var t1) (var t0)) (i64 4000000)) (then (ret (i64 -1))) (else))
      (ret (i64 300)))))
)SEXPR";

    auto dec = decode_sexpr(src);
    if (!dec.ok) dump_codec_diagnostics(dec.diagnostics, "M11_PRIMS");
    CHECK(dec.ok);
    if (!dec.ok) return;

    const std::string harness = R"C(
#include <stdio.h>
int main(void) {
    if (test_bytes_and_vec() != 100) { printf("bytes_vec=%lld\n", (long long)test_bytes_and_vec()); return 1; }
    if (test_endian_and_bits() != 200) { printf("endian_bits=%lld\n", (long long)test_endian_and_bits()); return 2; }
    if (test_sleep() != 300) { printf("sleep=%lld\n", (long long)test_sleep()); return 3; }
    return 0;
}
)C";

    ProcResult run_out;
    CHECK(compile_and_run_c_harness(dec.value, harness, "prims", run_out));
    CHECK(run_out.exit_code == 0);
}

// ============================================================================
// Test 3: Bounded Recursion (direct & mutual) + Negative Z3 Proofs
// ============================================================================

void test_bounded_recursion_and_negative_vcs() {
    std::cout << "  [3] test_bounded_recursion_and_negative_vcs...\n";
    using namespace telos;

    const std::string src = R"SEXPR(
(module "m11_recursion"
  (ir_version 10)
  (fn "fn:sum_to" (name "sum_to") (export_c true) (vis public)
    (params (n i64))
    (ret i64)
    (effects)
    (requires (gte (var n) (i64 0)) (lte (var n) (i64 1000)))
    (ensures (gte (var result) (i64 0)) (lte (var result) (i64 1000000)))
    (decreases (var n))
    (body
      (if (eq (var n) (i64 0))
        (then (ret (i64 0)))
        (else
          (let sub_res i64 (call "fn:sum_to" (sub (var n) (i64 1))))
          (if (gt (var sub_res) (i64 999000))
            (then (ret (i64 1000000)))
            (else (ret (add (var n) (var sub_res)))))))))

  (fn "fn:is_even" (name "is_even") (export_c true) (vis public)
    (params (n i64))
    (ret bool)
    (effects)
    (requires (gte (var n) (i64 0)))
    (decreases (var n))
    (body
      (if (eq (var n) (i64 0))
        (then (ret (bool true)))
        (else (ret (call "fn:is_odd" (sub (var n) (i64 1))))))))

  (fn "fn:is_odd" (name "is_odd") (export_c true) (vis public)
    (params (n i64))
    (ret bool)
    (effects)
    (requires (gte (var n) (i64 0)))
    (decreases (var n))
    (body
      (if (eq (var n) (i64 0))
        (then (ret (bool false)))
        (else (ret (call "fn:is_even" (sub (var n) (i64 1))))))))
)
)SEXPR";

    auto dec = decode_sexpr(src);
    if (!dec.ok) dump_codec_diagnostics(dec.diagnostics, "M11_REC");
    CHECK(dec.ok);
    if (dec.ok) {
        const std::string harness = R"C(
#include <stdio.h>
int main(void) {
    if (sum_to(10) != 55) return 1;
    if (sum_to(100) != 5050) return 2;
    if (!is_even(42)) return 3;
    if (is_even(41)) return 4;
    if (!is_odd(41)) return 5;
    if (is_odd(42)) return 6;
    return 0;
}
)C";
        ProcResult run_out;
        CHECK(compile_and_run_c_harness(dec.value, harness, "recursion", run_out));
        CHECK(run_out.exit_code == 0);
    }

    // Negative 1: Recursive function with non-decreasing measure -> FnDecreasesStrict
    {
        const std::string bad_dec = R"SEXPR(
(module "bad_dec"
  (ir_version 10)
  (fn "fn:loop_rec" (name "loop_rec") (export_c false)
    (params (n i64))
    (ret i64)
    (effects)
    (requires (gte (var n) (i64 0)))
    (decreases (var n))
    (body
      (if (eq (var n) (i64 0))
        (then (ret (i64 0)))
        (else (ret (call "fn:loop_rec" (var n)))))))
)
)SEXPR";
        auto d = decode_sexpr(bad_dec);
        CHECK(d.ok);
        auto vr = TelosVerifier::verify(d.value);
        CHECK(!vr.ok);
        bool saw_strict = false;
        for (const auto& diag : vr.diagnostics) {
            if (diag.code == "FnDecreasesStrict") saw_strict = true;
        }
        CHECK(saw_strict);
    }

    // Negative 2: Recursive function with possibly-negative decreases -> FnDecreasesNonNegative
    {
        const std::string bad_neg = R"SEXPR(
(module "bad_neg"
  (ir_version 10)
  (fn "fn:neg_rec" (name "neg_rec") (export_c false)
    (params (n i64))
    (ret i64)
    (effects)
    (decreases (var n))
    (body
      (ret (i64 0))))
)
)SEXPR";
        auto d = decode_sexpr(bad_neg);
        CHECK(d.ok);
        auto vr = TelosVerifier::verify(d.value);
        CHECK(!vr.ok);
        bool saw_nonneg = false;
        for (const auto& diag : vr.diagnostics) {
            if (diag.code == "FnDecreasesNonNegative") saw_nonneg = true;
        }
        CHECK(saw_nonneg);
    }

    // Negative 3: Out-of-bounds slice_load_u16_be -> SliceOutOfBounds
    {
        const std::string bad_oob = R"SEXPR(
(module "bad_oob"
  (ir_version 10)
  (fn "fn:oob" (name "oob") (export_c false)
    (params (s (slice u8)))
    (ret u32)
    (effects)
    (requires (eq (slice_len (var s)) (i64 1)))
    (body
      (ret (slice_load_u16_be (var s) (i64 0)))))
)
)SEXPR";
        auto d = decode_sexpr(bad_oob);
        CHECK(d.ok);
        auto vr = TelosVerifier::verify(d.value);
        CHECK(!vr.ok);
        bool saw_oob = false;
        for (const auto& diag : vr.diagnostics) {
            if (diag.code == "SliceOutOfBounds") saw_oob = true;
        }
        CHECK(saw_oob);
    }

    // Negative 4: Negative thread_sleep_ns -> ThreadSleepNonNegative
    {
        const std::string bad_sleep = R"SEXPR(
(module "bad_sleep"
  (ir_version 10)
  (fn "fn:neg_sleep" (name "neg_sleep") (export_c false)
    (params)
    (ret void)
    (effects thread)
    (body
      (thread_sleep_ns (i64 -5))
      (ret)))
)
)SEXPR";
        auto d = decode_sexpr(bad_sleep);
        CHECK(d.ok);
        auto vr = TelosVerifier::verify(d.value);
        CHECK(!vr.ok);
        bool saw_sleep = false;
        for (const auto& diag : vr.diagnostics) {
            if (diag.code == "ThreadSleepNonNegative") saw_sleep = true;
        }
        CHECK(saw_sleep);
    }
}

// ============================================================================
// Test 4: Recursive Indirection Types (Vec<TreeNode> + Box<Ast>) RAII Drop
// ============================================================================

void test_recursive_indirection_types() {
    std::cout << "  [4] test_recursive_indirection_types...\n";
    using namespace telos;

    const std::string src = R"SEXPR(
(module "m11_rectypes"
  (ir_version 10)
  (struct "TreeNode"
    (field key i64)
    (field children (vec (struct "TreeNode"))))

  (fn "fn:build_and_drop_tree" (name "build_and_drop_tree") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects read_mem write_mem alloc)
    (body
      (let c1 (struct "TreeNode") (struct_init "TreeNode" (i64 10) (vec_new (struct "TreeNode"))))
      (let c2 (struct "TreeNode") (struct_init "TreeNode" (i64 20) (vec_new (struct "TreeNode"))))
      (let mid (struct "TreeNode") (struct_init "TreeNode" (i64 5) (vec_new (struct "TreeNode"))))
      (let p1 (result i64 i32) (vec_push (field (borrow_mut mid) children) (var c1)))
      (let p2 (result i64 i32) (vec_push (field (borrow_mut mid) children) (var c2)))
      (let root (struct "TreeNode") (struct_init "TreeNode" (i64 1) (vec_new (struct "TreeNode"))))
      (let p3 (result i64 i32) (vec_push (field (borrow_mut root) children) (var mid)))
      (let top_len i64 (vec_len (field (var root) children)))
      (if (neq (var top_len) (i64 1)) (then (ret (i64 -1))) (else))
      (let mid_key i64 (field (deref (vec_borrow (field (var root) children) (i64 0))) key))
      (if (neq (var mid_key) (i64 5)) (then (ret (i64 -2))) (else))
      (ret (i64 42)))))
)SEXPR";

    auto dec = decode_sexpr(src);
    if (!dec.ok) dump_codec_diagnostics(dec.diagnostics, "M11_RECTYPES");
    CHECK(dec.ok);
    if (!dec.ok) return;

    const std::string harness = R"C(
int main(void) {
    return build_and_drop_tree() == 42 ? 0 : 1;
}
)C";

    ProcResult run_out;
    CHECK(compile_and_run_c_harness(dec.value, harness, "rectypes", run_out));
    CHECK(run_out.exit_code == 0);
}

// ============================================================================
// Test 5: Verified Stdlib (telos_bytes, telos_hashmap, telos_btree) Native E2E
// ============================================================================

void test_stdlib_collections_runtime() {
    std::cout << "  [5] test_stdlib_collections_runtime...\n";
    using namespace telos;

    auto read_file_str = [](const std::filesystem::path& p) -> std::string {
        std::ifstream ifs(p);
        if (!ifs) return {};
        return std::string((std::istreambuf_iterator<char>(ifs)),
                           std::istreambuf_iterator<char>());
    };

    const std::filesystem::path stdlib_dir(TELOS_STDLIB_DIR);
    const std::string s_bytes = read_file_str(stdlib_dir / "telos_bytes.telos");
    const std::string s_hmap = read_file_str(stdlib_dir / "telos_hashmap.telos");
    const std::string s_btree = read_file_str(stdlib_dir / "telos_btree.telos");
    CHECK(!s_bytes.empty());
    CHECK(!s_hmap.empty());
    CHECK(!s_btree.empty());

    auto d_bytes = decode_sexpr(s_bytes);
    auto d_hmap = decode_sexpr(s_hmap);
    auto d_btree = decode_sexpr(s_btree);
    if (!d_bytes.ok) dump_codec_diagnostics(d_bytes.diagnostics, "STDLIB_BYTES");
    if (!d_hmap.ok) dump_codec_diagnostics(d_hmap.diagnostics, "STDLIB_HMAP");
    if (!d_btree.ok) dump_codec_diagnostics(d_btree.diagnostics, "STDLIB_BTREE");
    CHECK(d_bytes.ok);
    CHECK(d_hmap.ok);
    CHECK(d_btree.ok);

    const std::string driver_src = R"SEXPR(
(module "stdlib_driver"
  (ir_version 10)
  (import "telos_bytes" (as "bytes"))
  (import "telos_hashmap" (as "hmap"))
  (import "telos_btree" (as "bt"))

  (fn "fn:test_stdlib_bytes" (name "test_stdlib_bytes") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects read_mem write_mem alloc)
    (body
      (let h1 u64 (call "bytes::fn:bytes_hash_fnv64" (strz_as_slice (str_z "morphe"))))
      (let h2 u64 (call "bytes::fn:bytes_hash_fnv64" (strz_as_slice (str_z "morphe"))))
      (let h3 u64 (call "bytes::fn:bytes_hash_fnv64" (strz_as_slice (str_z "telos"))))
      (if (or (neq (var h1) (var h2)) (eq (var h1) (var h3)))
        (then (ret (i64 1)))
        (else))
      (if (not (call "bytes::fn:bytes_starts_with" (strz_as_slice (str_z "edge:alpha")) (strz_as_slice (str_z "edge:"))))
        (then (ret (i64 2)))
        (else))
      (if (call "bytes::fn:bytes_starts_with" (strz_as_slice (str_z "node:alpha")) (strz_as_slice (str_z "edge:")))
        (then (ret (i64 3)))
        (else))
      (if (not (call "bytes::fn:bytes_ends_with" (strz_as_slice (str_z "data.telos")) (strz_as_slice (str_z ".telos"))))
        (then (ret (i64 4)))
        (else))
      ;; Big-endian appends
      (let be (vec u8) (vec_new u8))
      (let r1 (result i64 i32) (call "bytes::fn:bytes_append_u16_be" (borrow_mut be) (u32 4660)))
      (let r2 (result i64 i32) (call "bytes::fn:bytes_append_u32_be" (borrow_mut be) (u32 305419896)))
      (let r3 (result i64 i32) (call "bytes::fn:bytes_append_u64_be" (borrow_mut be) (u64 81985529216486895)))
      (if (neq (vec_len (var be)) (i64 14))
        (then (ret (i64 5)))
        (else))
      (if (neq (slice_load_u16_be (vec_as_slice (var be)) (i64 0)) (u32 4660))
        (then (ret (i64 6)))
        (else))
      (if (neq (slice_load_u32_be (vec_as_slice (var be)) (i64 2)) (u32 305419896))
        (then (ret (i64 7)))
        (else))
      (if (neq (slice_load_u64_be (vec_as_slice (var be)) (i64 6)) (u64 81985529216486895))
        (then (ret (i64 8)))
        (else))
      ;; Decimal u64 format & parse
      (let dec0 (vec u8) (vec_new u8))
      (let d0 (result i64 i32) (call "bytes::fn:bytes_append_u64_dec" (borrow_mut dec0) (u64 0)))
      (if (not (slice_eq (vec_as_slice (var dec0)) (strz_as_slice (str_z "0"))))
        (then (ret (i64 9)))
        (else))
      (let dec1 (vec u8) (vec_new u8))
      (let d1 (result i64 i32) (call "bytes::fn:bytes_append_u64_dec" (borrow_mut dec1) (u64 123456789012345)))
      (if (not (slice_eq (vec_as_slice (var dec1)) (strz_as_slice (str_z "123456789012345"))))
        (then (ret (i64 10)))
        (else))
      (let p1 (result u64 i32) (call "bytes::fn:bytes_parse_u64_dec" (vec_as_slice (var dec1))))
      (match (var p1)
        (arm "Err" _ (ret (i64 11)))
        (arm "Ok" v (if (neq (var v) (u64 123456789012345)) (then (ret (i64 12))) (else))))
      ;; Max u64
      (let pmax (result u64 i32) (call "bytes::fn:bytes_parse_u64_dec" (strz_as_slice (str_z "18446744073709551615"))))
      (match (var pmax)
        (arm "Err" _ (ret (i64 13)))
        (arm "Ok" v (if (neq (var v) (u64 18446744073709551615)) (then (ret (i64 14))) (else))))
      ;; Overflow u64 -> Err(-34)
      (let povf (result u64 i32) (call "bytes::fn:bytes_parse_u64_dec" (strz_as_slice (str_z "18446744073709551616"))))
      (match (var povf)
        (arm "Ok" _ (ret (i64 15)))
        (arm "Err" ec (if (neq (var ec) (i32 -34)) (then (ret (i64 16))) (else))))
      ;; Invalid char -> Err(-22)
      (let pbad (result u64 i32) (call "bytes::fn:bytes_parse_u64_dec" (strz_as_slice (str_z "12x4"))))
      (match (var pbad)
        (arm "Ok" _ (ret (i64 17)))
        (arm "Err" ec (if (neq (var ec) (i32 -22)) (then (ret (i64 18))) (else))))
      (ret (i64 0))))

  (fn "fn:test_stdlib_hashmap" (name "test_stdlib_hashmap") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects read_mem write_mem alloc)
    (body
      (let m (struct "hmap::BytesHashMap") (call "hmap::fn:hmap_new"))
      ;; Insert 50 keys "k0".."k49" forcing multiple rehashes (16 -> 32 -> 64 -> 128)
      (let i i64 (i64 0))
      (while (lt (var i) (i64 50))
        (invariant (gte (var i) (i64 0)) (lte (var i) (i64 50)))
        (decreases (sub (i64 50) (var i)))
        (body
          (let kb (vec u8) (vec_new u8))
          (let r0 (result i64 i32) (vec_extend_slice (var kb) (strz_as_slice (str_z "k"))))
          (let r1 (result i64 i32) (call "bytes::fn:bytes_append_u64_dec" (borrow_mut kb) (cast u64 (var i))))
          (let pr (result bool i32) (call "hmap::fn:hmap_put" (borrow_mut m) (vec_as_slice (var kb)) (mul (var i) (i64 10))))
          (match (var pr)
            (arm "Err" _ (ret (i64 1)))
            (arm "Ok" inserted (if (not (var inserted)) (then (ret (i64 2))) (else))))
          (set i (add (var i) (i64 1)))))
      (if (neq (call "hmap::fn:hmap_len" (borrow m)) (i64 50))
        (then (ret (i64 3)))
        (else))
      ;; Verify all 50 keys
      (set i (i64 0))
      (while (lt (var i) (i64 50))
        (invariant (gte (var i) (i64 0)) (lte (var i) (i64 50)))
        (decreases (sub (i64 50) (var i)))
        (body
          (let kb (vec u8) (vec_new u8))
          (let r0 (result i64 i32) (vec_extend_slice (var kb) (strz_as_slice (str_z "k"))))
          (let r1 (result i64 i32) (call "bytes::fn:bytes_append_u64_dec" (borrow_mut kb) (cast u64 (var i))))
          (let gr (result i64 i32) (call "hmap::fn:hmap_get" (borrow m) (vec_as_slice (var kb))))
          (match (var gr)
            (arm "Err" _ (ret (i64 4)))
            (arm "Ok" v (if (neq (var v) (mul (var i) (i64 10))) (then (ret (i64 5))) (else))))
          (set i (add (var i) (i64 1)))))
      ;; Update existing key "k7" -> 7777
      (let ur (result bool i32) (call "hmap::fn:hmap_put" (borrow_mut m) (strz_as_slice (str_z "k7")) (i64 7777)))
      (match (var ur)
        (arm "Err" _ (ret (i64 6)))
        (arm "Ok" inserted (if (var inserted) (then (ret (i64 7))) (else))))
      (let g7 (result i64 i32) (call "hmap::fn:hmap_get" (borrow m) (strz_as_slice (str_z "k7"))))
      (match (var g7)
        (arm "Err" _ (ret (i64 8)))
        (arm "Ok" v (if (neq (var v) (i64 7777)) (then (ret (i64 9))) (else))))
      ;; Remove 10 keys "k0".."k9"
      (set i (i64 0))
      (while (lt (var i) (i64 10))
        (invariant (gte (var i) (i64 0)) (lte (var i) (i64 10)))
        (decreases (sub (i64 10) (var i)))
        (body
          (let kb (vec u8) (vec_new u8))
          (let r0 (result i64 i32) (vec_extend_slice (var kb) (strz_as_slice (str_z "k"))))
          (let r1 (result i64 i32) (call "bytes::fn:bytes_append_u64_dec" (borrow_mut kb) (cast u64 (var i))))
          (if (not (call "hmap::fn:hmap_remove" (borrow_mut m) (vec_as_slice (var kb))))
            (then (ret (i64 10)))
            (else))
          (if (call "hmap::fn:hmap_remove" (borrow_mut m) (vec_as_slice (var kb)))
            (then (ret (i64 11)))
            (else))
          (set i (add (var i) (i64 1)))))
      (if (neq (call "hmap::fn:hmap_len" (borrow m)) (i64 40))
        (then (ret (i64 12)))
        (else))
      (if (call "hmap::fn:hmap_contains" (borrow m) (strz_as_slice (str_z "k7")))
        (then (ret (i64 13)))
        (else))
      (if (not (call "hmap::fn:hmap_contains" (borrow m) (strz_as_slice (str_z "k42"))))
        (then (ret (i64 14)))
        (else))
      ;; Re-insert over tombstone
      (let ri (result bool i32) (call "hmap::fn:hmap_put" (borrow_mut m) (strz_as_slice (str_z "k7")) (i64 999)))
      (match (var ri)
        (arm "Err" _ (ret (i64 15)))
        (arm "Ok" inserted (if (not (var inserted)) (then (ret (i64 16))) (else))))
      (if (neq (call "hmap::fn:hmap_len" (borrow m)) (i64 41))
        (then (ret (i64 17)))
        (else))
      ;; Clear
      (expr (call "hmap::fn:hmap_clear" (borrow_mut m)))
      (if (neq (call "hmap::fn:hmap_len" (borrow m)) (i64 0))
        (then (ret (i64 18)))
        (else))
      (ret (i64 0))))

  (fn "fn:test_stdlib_btree" (name "test_stdlib_btree") (export_c true) (vis public)
    (params)
    (ret i64)
    (effects read_mem write_mem alloc)
    (body
      (let t (struct "bt::BytesBTree") (call "bt::fn:btree_new"))
      (let p1 (result bool i32) (call "bt::fn:btree_put" (borrow_mut t) (strz_as_slice (str_z "node:2")) (i64 20)))
      (let p2 (result bool i32) (call "bt::fn:btree_put" (borrow_mut t) (strz_as_slice (str_z "edge:b")) (i64 2)))
      (let p3 (result bool i32) (call "bt::fn:btree_put" (borrow_mut t) (strz_as_slice (str_z "node:0")) (i64 10)))
      (let p4 (result bool i32) (call "bt::fn:btree_put" (borrow_mut t) (strz_as_slice (str_z "edge:a")) (i64 1)))
      (let p5 (result bool i32) (call "bt::fn:btree_put" (borrow_mut t) (strz_as_slice (str_z "edge:c")) (i64 3)))
      (let p6 (result bool i32) (call "bt::fn:btree_put" (borrow_mut t) (strz_as_slice (str_z "node:1")) (i64 15)))
      (if (neq (call "bt::fn:btree_len" (borrow t)) (i64 6))
        (then (ret (i64 1)))
        (else))
      ;; Sorted order checks via lower_bound: edge:a(0), edge:b(1), edge:c(2), node:0(3), node:1(4), node:2(5)
      (if (neq (call "bt::fn:btree_lower_bound" (borrow t) (strz_as_slice (str_z "edge:a"))) (i64 0))
        (then (ret (i64 2)))
        (else))
      (if (neq (call "bt::fn:btree_lower_bound" (borrow t) (strz_as_slice (str_z "node:0"))) (i64 3))
        (then (ret (i64 3)))
        (else))
      ;; Exact get & missing get
      (let gb (result i64 i32) (call "bt::fn:btree_get" (borrow t) (strz_as_slice (str_z "edge:b"))))
      (match (var gb)
        (arm "Err" _ (ret (i64 4)))
        (arm "Ok" v (if (neq (var v) (i64 2)) (then (ret (i64 5))) (else))))
      (let gm (result i64 i32) (call "bt::fn:btree_get" (borrow t) (strz_as_slice (str_z "missing"))))
      (match (var gm)
        (arm "Ok" _ (ret (i64 6)))
        (arm "Err" ec (if (neq (var ec) (i32 -2)) (then (ret (i64 7))) (else))))
      ;; Update existing key
      (let up (result bool i32) (call "bt::fn:btree_put" (borrow_mut t) (strz_as_slice (str_z "edge:b")) (i64 222)))
      (match (var up)
        (arm "Err" _ (ret (i64 8)))
        (arm "Ok" inserted (if (var inserted) (then (ret (i64 9))) (else))))
      (let gb2 (result i64 i32) (call "bt::fn:btree_get" (borrow t) (strz_as_slice (str_z "edge:b"))))
      (match (var gb2)
        (arm "Err" _ (ret (i64 10)))
        (arm "Ok" v (if (neq (var v) (i64 222)) (then (ret (i64 11))) (else))))
      ;; Prefix counts
      (if (neq (call "bt::fn:btree_count_prefix" (borrow t) (strz_as_slice (str_z "edge:"))) (i64 3))
        (then (ret (i64 12)))
        (else))
      (if (neq (call "bt::fn:btree_count_prefix" (borrow t) (strz_as_slice (str_z "node:"))) (i64 3))
        (then (ret (i64 13)))
        (else))
      (if (neq (call "bt::fn:btree_count_prefix" (borrow t) (strz_as_slice (str_z "zzz:"))) (i64 0))
        (then (ret (i64 14)))
        (else))
      ;; Remove "edge:b"
      (if (not (call "bt::fn:btree_remove" (borrow_mut t) (strz_as_slice (str_z "edge:b"))))
        (then (ret (i64 15)))
        (else))
      (if (call "bt::fn:btree_remove" (borrow_mut t) (strz_as_slice (str_z "edge:b")))
        (then (ret (i64 16)))
        (else))
      (if (neq (call "bt::fn:btree_count_prefix" (borrow t) (strz_as_slice (str_z "edge:"))) (i64 2))
        (then (ret (i64 17)))
        (else))
      (if (neq (call "bt::fn:btree_len" (borrow t)) (i64 5))
        (then (ret (i64 18)))
        (else))
      (ret (i64 0))))
)
)SEXPR";

    auto d_drv = decode_sexpr(driver_src);
    if (!d_drv.ok) dump_codec_diagnostics(d_drv.diagnostics, "STDLIB_DRIVER");
    CHECK(d_drv.ok);
    if (!d_bytes.ok || !d_hmap.ok || !d_btree.ok || !d_drv.ok) return;

    auto ws = TelosVerifier::verify_workspace({d_bytes.value, d_hmap.value, d_btree.value, d_drv.value});
    if (!ws.ok) {
        std::cerr << "[VERIFY FAIL] stdlib workspace:\n";
        for (const auto& diag : ws.diagnostics) {
            std::cerr << "  " << diag.code << " at " << diag.json_path << ": " << diag.message << "\n";
        }
    }
    CHECK(ws.ok);
    if (!ws.ok || !ws.verified.has_value()) return;

    TempDirGuard tmp("telos_m11_stdlib");
    const auto obj_path = tmp.dir / "stdlib_lto.o";
    const auto hdr_path = tmp.dir / "stdlib_ws.h";
    const auto c_path = tmp.dir / "harness.c";
    const auto bin_path = tmp.dir / "harness_bin";

    const auto cres = TelosLlvmBackend::emit_workspace_lto_object(
        *ws.verified, obj_path.string(), CodegenOptions{.opt_level = OptLevel::O2});
    if (!cres.ok) {
        std::cerr << "[CODEGEN FAIL] stdlib_lto: " << cres.error << "\n";
    }
    CHECK(cres.ok);
    if (!cres.ok) return;

    const std::string hdr = TelosLlvmBackend::emit_workspace_c_header(*ws.verified);
    {
        std::ofstream hf(hdr_path);
        hf << hdr;
    }
    const std::string c_harness = R"C(
#include "stdlib_ws.h"
#include <stdio.h>
int main(void) {
    int64_t r1 = test_stdlib_bytes();
    if (r1 != 0) { fprintf(stderr, "test_stdlib_bytes failed: %lld\n", (long long)r1); return 1; }
    int64_t r2 = test_stdlib_hashmap();
    if (r2 != 0) { fprintf(stderr, "test_stdlib_hashmap failed: %lld\n", (long long)r2); return 2; }
    int64_t r3 = test_stdlib_btree();
    if (r3 != 0) { fprintf(stderr, "test_stdlib_btree failed: %lld\n", (long long)r3); return 3; }
    return 0;
}
)C";
    {
        std::ofstream cf(c_path);
        cf << c_harness;
    }

    const ProcResult cc = spawn_process(
        {"cc", "-O2", "-Wall", "-Wextra", "-I", tmp.dir.string(),
         c_path.string(), obj_path.string(), "-o", bin_path.string(), "-lpthread"},
        /*use_path=*/true);
    if (!cc.spawned || cc.exit_code != 0) {
        std::cerr << "[CC FAIL] stdlib:\n" << cc.stderr_data << "\n";
    }
    CHECK(cc.spawned && cc.exit_code == 0);
    if (!cc.spawned || cc.exit_code != 0) return;

    const ProcResult run_out = spawn_process({bin_path.string()}, /*use_path=*/false);
    if (!run_out.spawned || run_out.exit_code != 0) {
        std::cerr << "[RUN FAIL] stdlib exit=" << run_out.exit_code
                  << "\nstdout: " << run_out.stdout_data
                  << "\nstderr: " << run_out.stderr_data << "\n";
    }
    CHECK(run_out.spawned && run_out.exit_code == 0);
}

}  // namespace

int main() {
    std::cout << "Running Telos Milestone 11 (IR v10) runtime tests...\n";
    test_ir_v10_tri_format_roundtrip();
    test_ir_v10_runtime_primitives();
    test_bounded_recursion_and_negative_vcs();
    test_recursive_indirection_types();
    test_stdlib_collections_runtime();

    std::cout << "test_telos_m11_runtime: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
