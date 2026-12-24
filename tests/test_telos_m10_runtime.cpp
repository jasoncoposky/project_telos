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

// ============================================================================
// Test 1: Tri-format codec round-trip (S-expr <-> JSON <-> Lite3) for IR v9
// ============================================================================

void test_ir_v9_tri_format_roundtrip() {
    std::cout << "  [1] test_ir_v9_tri_format_roundtrip...\n";
    using namespace telos;

    const std::string src = R"SEXPR(
(module "m10_roundtrip"
  (ir_version 9)
  (struct "Item"
    (field val i64)
    (field cnt (atomic i64)))
  (fn "fn:drop_item" (name "drop_item") (export_c false)
    (params (p (mut_ref (struct "Item"))))
    (ret void)
    (effects read_mem write_mem)
    (body
      (ret)))
  (fn "fn:exercise_all" (name "exercise_all") (export_c false)
    (params (n i64))
    (ret i64)
    (effects read_mem write_mem alloc lock io ffi)
    (requires (gte (var n) (i64 0)))
    (body
      (let v (vec i64) (vec_new i64))
      (let p0 (result i64 i32) (vec_push (var v) (i64 42)))
      (let l0 i64 (vec_len (var v)))
      (let c0 i64 (vec_cap (var v)))
      (let sl (slice i64) (vec_as_slice (var v)))
      (let msl (mut_slice i64) (vec_as_mut_slice (var v)))
      (let pop0 (result i64 i32) (vec_pop (var v)))
      (let rem0 (result i64 i32) (vec_remove (var v) (i64 0)))
      (vec_clear (var v))
      (let h (handle "Opaque") (handle_null "Opaque"))
      (let hn bool (handle_is_null (var h)))
      (let raw (handle "RawBuf") (aligned_alloc_bytes (u64 4096) (u64 64)))
      (let rsl (slice u8) (raw_ptr_as_slice (var raw) (var n)))
      (let rmsl (mut_slice u8) (raw_ptr_as_mut_slice (var raw) (var n)))
      (let back (handle "RawBuf") (slice_as_raw_ptr (var rsl)))
      (aligned_free_bytes (var raw))
      (os_errno_set (i32 22))
      (let e i32 (os_errno_get))
      (thread_yield)
      (let cpus u32 (cpu_count))
      (let item (struct "Item") (struct_init "Item" (i64 7) (atomic_new i64 (i64 10))))
      (let ares (result (arc (struct "Item")) i32)
        (arc_new_with_drop (struct "Item") (var item) (fn_addr "fn:drop_item")))
      (match (var ares)
        (arm "Ok" a
          (let ah (handle "ItemH") (arc_into_raw (var a) "ItemH"))
          (let prev1 i64 (atomic_fetch_sub acq_rel (field (arc_borrow_raw (struct "Item") (var ah)) cnt) (i64 1)))
          (let prev2 i64 (atomic_swap seq_cst (field (arc_borrow_raw (struct "Item") (var ah)) cnt) (i64 99)))
          (let a2 (arc (struct "Item")) (arc_clone_raw (struct "Item") (var ah)))
          (let a1 (arc (struct "Item")) (arc_from_raw (struct "Item") (var ah)))
          (ret (add (add (var l0) (var c0)) (add (var prev1) (var prev2)))))
        (arm "Err" ec
          (ret (cast i64 (var ec))))))))
)SEXPR";

    auto dec1 = decode_sexpr(src);
    if (!dec1.ok) dump_codec_diagnostics(dec1.diagnostics, "SEXPR");
    CHECK(dec1.ok);
    if (!dec1.ok) return;
    CHECK(dec1.value.ir_version == 9);
    CHECK(uses_v9_features(dec1.value));

    // Round-trip through JSON
    const std::string json = encode_json(dec1.value);
    auto dec_json = decode_json(json);
    if (!dec_json.ok) dump_codec_diagnostics(dec_json.diagnostics, "JSON");
    CHECK(dec_json.ok);
    if (!dec_json.ok) return;
    CHECK(dec1.value == dec_json.value);

    // Round-trip through Lite3 binary
    auto l3 = encode_lite3(dec1.value);
    CHECK(l3.ok);
    if (!l3.ok) return;
    auto dec_l3 = decode_lite3(l3.value);
    if (!dec_l3.ok) dump_codec_diagnostics(dec_l3.diagnostics, "LITE3");
    CHECK(dec_l3.ok);
    if (!dec_l3.ok) return;
    CHECK(dec1.value == dec_l3.value);

    // Round-trip back to S-expr
    const std::string sexpr2 = encode_sexpr(dec_l3.value);
    auto dec2 = decode_sexpr(sexpr2);
    if (!dec2.ok) dump_codec_diagnostics(dec2.diagnostics, "SEXPR2");
    CHECK(dec2.ok);
    if (!dec2.ok) return;
    CHECK(dec1.value == dec2.value);
}

// ============================================================================
// Test 2: Z3 VC proofs for Vec bounds & RawPtrAsSlice non-negative len
// ============================================================================

void test_vec_bounds_vc_proofs() {
    std::cout << "  [2] test_vec_bounds_vc_proofs...\n";
    using namespace telos;

    // 2a: Valid guarded vec_get & vec_set + valid raw_ptr_as_slice
    const std::string good_src = R"SEXPR(
(module "m10_vc_good"
  (ir_version 9)
  (fn "fn:safe_access" (name "safe_access") (export_c true)
    (params (v (mut_ref (vec i64))) (idx i64) (p (handle "RawBuf")) (n i64))
    (ret i64)
    (effects read_mem write_mem ffi)
    (requires (gte (var n) (i64 0)))
    (body
      (if (and (gte (var idx) (i64 0)) (lt (var idx) (vec_len (var v))))
        (then
          (vec_set (var v) (var idx) (i64 123))
          (ret (vec_get (var v) (var idx))))
        (else
          (ret (slice_len (raw_ptr_as_slice (var p) (var n)))))))))
)SEXPR";
    auto gmod = decode_sexpr(good_src);
    if (!gmod.ok) dump_codec_diagnostics(gmod.diagnostics, "VC_GOOD");
    CHECK(gmod.ok);
    if (gmod.ok) {
        const auto ver = TelosVerifier::verify(gmod.value);
        dump_verify_diagnostics(ver, "m10_vc_good");
        CHECK(ver.ok);
    }

    // 2b: Unguarded vec_get MUST be rejected by Z3
    const std::string bad_vec_src = R"SEXPR(
(module "m10_vc_bad_vec"
  (ir_version 9)
  (fn "fn:unsafe_get" (name "unsafe_get") (export_c true)
    (params (v (ref (vec i64))) (idx i64))
    (ret i64)
    (effects read_mem)
    (body
      (ret (vec_get (var v) (var idx))))))
)SEXPR";
    auto bmod = decode_sexpr(bad_vec_src);
    CHECK(bmod.ok);
    if (bmod.ok) {
        const auto ver = TelosVerifier::verify(bmod.value);
        CHECK(!ver.ok);
    }

    // 2c: Negative length in raw_ptr_as_slice MUST be rejected by Z3
    const std::string bad_raw_src = R"SEXPR(
(module "m10_vc_bad_raw"
  (ir_version 9)
  (fn "fn:unsafe_raw" (name "unsafe_raw") (export_c true)
    (params (p (handle "RawBuf")) (n i64))
    (ret i64)
    (effects read_mem ffi)
    (body
      (ret (slice_len (raw_ptr_as_slice (var p) (var n)))))))
)SEXPR";
    auto rmod = decode_sexpr(bad_raw_src);
    CHECK(rmod.ok);
    if (rmod.ok) {
        const auto ver = TelosVerifier::verify(rmod.value);
        CHECK(!ver.ok);
    }
}

// ============================================================================
// Test 3: Native Runtime Execution of Vec<T>, Vec<Arc<T>> RAII drop,
//         ArcNewWithDrop, ArcIntoRaw/BorrowRaw/CloneRaw/FromRaw across threads,
//         AtomicFetchSub/Swap, AlignedAllocBytes/Free, RawPtrAsSlice, Errno, CpuCount
// ============================================================================

void test_m10_native_runtime_all() {
    std::cout << "  [3] test_m10_native_runtime_all...\n";
    using namespace telos;

    const std::string src = R"SEXPR(
(module "m10_native_runtime"
  (ir_version 9)
  (extern "ext:record_drop" (c_name "c_record_drop")
    (params (tag i64))
    (ret void)
    (effects ffi write_mem))
  (extern "ext:check_align4096" (c_name "c_check_align4096")
    (params (p (ref (handle "RawBuf"))))
    (ret i64)
    (effects ffi read_mem))

  (struct "Tracked"
    (field tag i64)
    (field counter (atomic i64)))

  (fn "fn:on_drop_tracked" (name "on_drop_tracked") (export_c false)
    (params (t (mut_ref (struct "Tracked"))))
    (ret void)
    (effects read_mem write_mem ffi)
    (body
      (expr (call "ext:record_drop" (field (var t) tag)))
      (ret)))

  (fn "fn:test_vec_i64" (name "telos_test_vec_i64") (export_c true)
    (params)
    (ret i64)
    (effects read_mem write_mem alloc)
    (body
      (let v (vec i64) (vec_new i64))
      (let i i64 (i64 0))
      (while (lt (var i) (i64 10))
        (invariant (and (gte (var i) (i64 0)) (lte (var i) (i64 10))))
        (decreases (sub (i64 10) (var i)))
        (body
          (let pr (result i64 i32) (vec_push (var v) (mul (var i) (i64 10))))
          (set i (add (var i) (i64 1)))))
      (if (neq (vec_len (var v)) (i64 10)) (then (ret (i64 -1))) (else))
      (if (lt (vec_cap (var v)) (i64 10)) (then (ret (i64 -2))) (else))
      (if (and (gte (i64 5) (i64 0)) (lt (i64 5) (vec_len (var v))))
        (then
          (if (neq (vec_get (var v) (i64 5)) (i64 50)) (then (ret (i64 -3))) (else))
          (vec_set (var v) (i64 5) (i64 555))
          (if (neq (vec_get (var v) (i64 5)) (i64 555)) (then (ret (i64 -4))) (else)))
        (else (ret (i64 -5))))
      (if (neq (slice_len (vec_as_slice (var v))) (i64 10)) (then (ret (i64 -6))) (else))
      (let r0 (result i64 i32) (vec_remove (var v) (i64 0)))
      (match (var r0)
        (arm "Ok" val (if (neq (var val) (i64 0)) (then (ret (i64 -7))) (else)))
        (arm "Err" _ (ret (i64 -8))))
      (if (neq (vec_len (var v)) (i64 9)) (then (ret (i64 -9))) (else))
      (if (and (gte (i64 0) (i64 0)) (lt (i64 0) (vec_len (var v))))
        (then (if (neq (vec_get (var v) (i64 0)) (i64 10)) (then (ret (i64 -10))) (else)))
        (else (ret (i64 -11))))
      (let p0 (result i64 i32) (vec_pop (var v)))
      (match (var p0)
        (arm "Ok" val (if (neq (var val) (i64 90)) (then (ret (i64 -12))) (else)))
        (arm "Err" _ (ret (i64 -13))))
      (vec_clear (var v))
      (if (neq (vec_len (var v)) (i64 0)) (then (ret (i64 -14))) (else))
      (ret (i64 0))))

  (fn "fn:test_vec_arc_drop" (name "telos_test_vec_arc_drop") (export_c true)
    (params)
    (ret i64)
    (effects read_mem write_mem alloc lock ffi)
    (body
      (let v (vec (arc (struct "Tracked"))) (vec_new (arc (struct "Tracked"))))
      (let i i64 (i64 0))
      (while (lt (var i) (i64 5))
        (invariant (and (gte (var i) (i64 0)) (lte (var i) (i64 5))))
        (decreases (sub (i64 5) (var i)))
        (body
          (let item (struct "Tracked") (struct_init "Tracked" (i64 100) (atomic_new i64 (i64 0))))
          (let ar (result (arc (struct "Tracked")) i32)
            (arc_new_with_drop (struct "Tracked") (var item) (fn_addr "fn:on_drop_tracked")))
          (match (var ar)
            (arm "Ok" a
              (let pr (result i64 i32) (vec_push (var v) (var a))))
            (arm "Err" _ (ret (i64 -1))))
          (set i (add (var i) (i64 1)))))
      (vec_clear (var v))
      (let j i64 (i64 0))
      (while (lt (var j) (i64 3))
        (invariant (and (gte (var j) (i64 0)) (lte (var j) (i64 3))))
        (decreases (sub (i64 3) (var j)))
        (body
          (let item (struct "Tracked") (struct_init "Tracked" (i64 10) (atomic_new i64 (i64 0))))
          (let ar (result (arc (struct "Tracked")) i32)
            (arc_new_with_drop (struct "Tracked") (var item) (fn_addr "fn:on_drop_tracked")))
          (match (var ar)
            (arm "Ok" a
              (let pr (result i64 i32) (vec_push (var v) (var a))))
            (arm "Err" _ (ret (i64 -2))))
          (set j (add (var j) (i64 1)))))
      (ret (i64 0))))

  (fn "fn:worker_touch_arc" (name "worker_touch_arc") (export_c false)
    (params (a (arc (struct "Tracked"))))
    (ret i64)
    (effects read_mem write_mem lock)
    (body
      (let prev i64 (atomic_fetch_sub acq_rel (field (arc_deref (var a)) counter) (i64 7)))
      (ret (var prev))))

  (fn "fn:test_arc_raw_and_atomics" (name "telos_test_arc_raw_and_atomics") (export_c true)
    (params)
    (ret i64)
    (effects read_mem write_mem alloc lock thread ffi)
    (body
      (let item (struct "Tracked") (struct_init "Tracked" (i64 777) (atomic_new i64 (i64 50))))
      (let ar (result (arc (struct "Tracked")) i32)
        (arc_new_with_drop (struct "Tracked") (var item) (fn_addr "fn:on_drop_tracked")))
      (match (var ar)
        (arm "Ok" a
          (let raw (handle "TrackedH") (arc_into_raw (var a) "TrackedH"))
          (let cloned (arc (struct "Tracked")) (arc_clone_raw (struct "Tracked") (var raw)))
          (let th (thread_handle i64) (spawn "fn:worker_touch_arc" (var cloned)))
          (let wprev i64 (join th))
          (if (neq (var wprev) (i64 50)) (then (ret (i64 -1))) (else))
          (let old_val i64 (atomic_swap seq_cst (field (arc_borrow_raw (struct "Tracked") (var raw)) counter) (i64 999)))
          (if (neq (var old_val) (i64 43)) (then (ret (i64 -2))) (else))
          (let cur_val i64 (atomic_load acquire (field (arc_borrow_raw (struct "Tracked") (var raw)) counter)))
          (if (neq (var cur_val) (i64 999)) (then (ret (i64 -3))) (else))
          (let owner (arc (struct "Tracked")) (arc_from_raw (struct "Tracked") (var raw)))
          (if (neq (arc_strong_count (var owner)) (i64 1)) (then (ret (i64 -4))) (else))
          (ret (i64 0)))
        (arm "Err" _ (ret (i64 -9))))))

  (fn "fn:write_and_unwrap" (name "write_and_unwrap") (export_c false)
    (params (msl (mut_slice u8)))
    (ret (handle "RawBuf"))
    (effects read_mem write_mem ffi)
    (requires (gte (slice_len (var msl)) (i64 8192)))
    (body
      (slice_set msl (i64 0) (cast u8 (i32 171)))
      (slice_set msl (i64 8191) (cast u8 (i32 205)))
      (ret (slice_as_raw_ptr (var msl)))))

  (fn "fn:read_and_check" (name "read_and_check") (export_c false)
    (params (rsl (slice u8)))
    (ret i64)
    (effects read_mem)
    (requires (gte (slice_len (var rsl)) (i64 8192)))
    (body
      (let b0 u8 (slice_index (var rsl) (i64 0)))
      (let b1 u8 (slice_index (var rsl) (i64 8191)))
      (if (and (eq (var b0) (cast u8 (i32 171))) (eq (var b1) (cast u8 (i32 205))))
        (then (ret (i64 1)))
        (else (ret (i64 0))))))

  (fn "fn:test_posix_and_raw_slice" (name "telos_test_posix_and_raw_slice") (export_c true)
    (params)
    (ret i64)
    (effects read_mem write_mem alloc io thread ffi)
    (body
      (let nh (handle "RawBuf") (handle_null "RawBuf"))
      (if (not (handle_is_null (var nh))) (then (ret (i64 -1))) (else))
      (if (neq (bitcast u64 (var nh)) (u64 0)) (then (ret (i64 -11))) (else))
      (let buf (handle "RawBuf") (aligned_alloc_bytes (u64 4096) (u64 8192)))
      (if (handle_is_null (var buf)) (then (ret (i64 -2))) (else))
      (let buf_addr u64 (bitcast u64 (var buf)))
      (if (neq (& (var buf_addr) (u64 4095)) (u64 0))
        (then
          (aligned_free_bytes (var buf))
          (ret (i64 -12)))
        (else))
      (let buf_rt (handle "RawBuf") (bitcast (handle "RawBuf") (var buf_addr)))
      (if (neq (call "ext:check_align4096" (borrow buf_rt)) (i64 1))
        (then
          (aligned_free_bytes (var buf))
          (ret (i64 -3)))
        (else))
      (let ptr2 (handle "RawBuf") (call "fn:write_and_unwrap" (raw_ptr_as_mut_slice (var buf) (i64 8192))))
      (let ok i64 (call "fn:read_and_check" (raw_ptr_as_slice (var ptr2) (i64 8192))))
      (aligned_free_bytes (var buf))
      (if (neq (var ok) (i64 1))
        (then (ret (i64 -4)))
        (else))
      (os_errno_set (i32 22))
      (if (neq (os_errno_get) (i32 22)) (then (ret (i64 -5))) (else))
      (thread_yield)
      (let cpus u32 (cpu_count))
      (if (lt (var cpus) (u32 1)) (then (ret (i64 -6))) (else))
      (ret (i64 0)))))
)SEXPR";

    auto dec = decode_sexpr(src);
    if (!dec.ok) dump_codec_diagnostics(dec.diagnostics, "NATIVE_DECODE");
    CHECK(dec.ok);
    if (!dec.ok) return;

    const TelosVerifyOutcome ver = TelosVerifier::verify(dec.value);
    dump_verify_diagnostics(ver, "m10_native_runtime");
    CHECK(ver.ok);
    if (!ver.verified.has_value()) return;

    TempDirGuard tmp("telos_m10_runtime");
    const auto obj_path = tmp.dir / "m10_runtime.o";
    const auto hdr_path = tmp.dir / "m10_runtime.h";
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
        ofs << "#include \"m10_runtime.h\"\n"
            << "#include <stdatomic.h>\n"
            << "#include <stdint.h>\n"
            << "#include <stdio.h>\n"
            << "static _Atomic int64_t g_drop_count = 0;\n"
            << "static _Atomic int64_t g_drop_sum = 0;\n"
            << "void c_record_drop(int64_t tag) {\n"
            << "    atomic_fetch_add(&g_drop_count, 1);\n"
            << "    atomic_fetch_add(&g_drop_sum, tag);\n"
            << "}\n"
            << "int64_t c_check_align4096(void* const* p) {\n"
            << "    return (((uintptr_t)(*p) & 4095u) == 0u) ? 1 : 0;\n"
            << "}\n"
            << "int main(void) {\n"
            << "    int64_t r1 = telos_test_vec_i64();\n"
            << "    if (r1 != 0) { fprintf(stderr, \"vec_i64 failed: %lld\\n\", (long long)r1); return 1; }\n"
            << "    int64_t r2 = telos_test_vec_arc_drop();\n"
            << "    if (r2 != 0) { fprintf(stderr, \"vec_arc_drop failed: %lld\\n\", (long long)r2); return 2; }\n"
            << "    if (atomic_load(&g_drop_count) != 8 || atomic_load(&g_drop_sum) != 530) {\n"
            << "        fprintf(stderr, \"vec_arc drop mismatch: cnt=%lld sum=%lld\\n\",\n"
            << "                (long long)atomic_load(&g_drop_count), (long long)atomic_load(&g_drop_sum));\n"
            << "        return 3;\n"
            << "    }\n"
            << "    int64_t r3 = telos_test_arc_raw_and_atomics();\n"
            << "    if (r3 != 0) { fprintf(stderr, \"arc_raw failed: %lld\\n\", (long long)r3); return 4; }\n"
            << "    if (atomic_load(&g_drop_count) != 9 || atomic_load(&g_drop_sum) != 1307) {\n"
            << "        fprintf(stderr, \"arc_raw drop mismatch: cnt=%lld sum=%lld\\n\",\n"
            << "                (long long)atomic_load(&g_drop_count), (long long)atomic_load(&g_drop_sum));\n"
            << "        return 5;\n"
            << "    }\n"
            << "    int64_t r4 = telos_test_posix_and_raw_slice();\n"
            << "    if (r4 != 0) { fprintf(stderr, \"posix failed: %lld\\n\", (long long)r4); return 6; }\n"
            << "    return 0;\n"
            << "}\n";
    }

    const ProcResult cc = spawn_process(
        {"cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-pthread",
         "-I" + tmp.dir.string(), c_path.string(), obj_path.string(),
         "-o", bin_path.string()},
        /*use_path=*/true);
    if (!cc.spawned || cc.exit_code != 0) {
        std::cerr << "[CC FAIL] " << cc.stderr_data << "\n";
    }
    CHECK(cc.spawned && cc.exit_code == 0);
    if (!cc.spawned || cc.exit_code != 0) return;

    const ProcResult run = spawn_process({bin_path.string()}, /*use_path=*/false);
    if (!run.spawned || run.exit_code != 0) {
        std::cerr << "[RUN FAIL] exit=" << run.exit_code << " stderr=" << run.stderr_data << "\n";
    }
    CHECK(run.spawned && run.exit_code == 0);
}

}  // namespace

int main() {
    std::cout << "Running Milestone 10a IR v9 runtime tests...\n";
    test_ir_v9_tri_format_roundtrip();
    test_vec_bounds_vc_proofs();
    test_m10_native_runtime_all();

    std::cout << "test_telos_m10_runtime: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
