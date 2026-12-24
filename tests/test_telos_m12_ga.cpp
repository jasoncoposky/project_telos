#include "telos/codec.hpp"
#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/verifier.hpp"
#include "telos/workspace.hpp"

#include <dlfcn.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace telos;

namespace {

int g_passed = 0;
int g_failed = 0;

#define CHECK(expr)                                                                     \
    do {                                                                                \
        if (expr) {                                                                     \
            ++g_passed;                                                                 \
        } else {                                                                        \
            ++g_failed;                                                                 \
            std::cerr << "[FAIL] " << __FILE__ << ":" << __LINE__ << ": " #expr "\n";  \
        }                                                                               \
    } while (false)

struct ProcResult {
    int exit_code = -1;
    std::string stdout_data;
    std::string stderr_data;
};

ProcResult run_proc(const std::vector<std::string>& argv) {
    ProcResult res;
    int out_pipe[2];
    int err_pipe[2];
    if (pipe(out_pipe) != 0 || pipe(err_pipe) != 0) return res;
    pid_t pid = fork();
    if (pid == 0) {
        dup2(out_pipe[1], STDOUT_FILENO);
        dup2(err_pipe[1], STDERR_FILENO);
        close(out_pipe[0]);
        close(out_pipe[1]);
        close(err_pipe[0]);
        close(err_pipe[1]);
        std::vector<char*> cargv;
        cargv.reserve(argv.size() + 1);
        for (const auto& s : argv) cargv.push_back(const_cast<char*>(s.c_str()));
        cargv.push_back(nullptr);
        execvp(cargv[0], cargv.data());
        _exit(127);
    }
    close(out_pipe[1]);
    close(err_pipe[1]);
    auto drain = [](int fd) {
        std::string out;
        char buf[1024];
        for (;;) {
            ssize_t n = read(fd, buf, sizeof(buf));
            if (n <= 0) break;
            out.append(buf, static_cast<size_t>(n));
        }
        close(fd);
        return out;
    };
    res.stdout_data = drain(out_pipe[0]);
    res.stderr_data = drain(err_pipe[0]);
    int status = 0;
    if (waitpid(pid, &status, 0) > 0 && WIFEXITED(status)) {
        res.exit_code = WEXITSTATUS(status);
    }
    return res;
}

void write_text_file(const std::filesystem::path& p, const std::string& content) {
    std::filesystem::create_directories(p.parent_path());
    std::ofstream ofs(p, std::ios::binary | std::ios::trunc);
    ofs << content;
}

std::filesystem::path make_temp_dir(const std::string& suffix) {
    const auto p = std::filesystem::temp_directory_path() /
                   ("telos_m12_ga_" + suffix + "_" + std::to_string(getpid()));
    std::error_code ec;
    std::filesystem::remove_all(p, ec);
    std::filesystem::create_directories(p, ec);
    return p;
}

// ============================================================================
// Test 1: IR v11 Tri-Format Codec Bijection (S-expr <-> JSON <-> Lite3)
// ============================================================================
void test_ir_v11_codec_bijection() {
    const char* src = R"lisp(
(module "v11_codec_test"
  (struct "EcArgs" (vis public) (repr c)
    (field k i32)
    (field m i32)
    (field hd u32)
    (field flags u32))
  (fn "fn:ffi_ops" (name "ffi_ops") (export_c false)
    (params (base (handle "RawBuf")))
    (ret u64)
    (effects ffi read_mem write_mem)
    (body
      (let x u64 (u64 10))
      (let px (handle "RawBuf") (var_addr_mut x))
      (raw_ptr_store_u64 (var px) (u64 77))
      (let p2 (handle "RawBuf") (raw_ptr_offset (var base) (i64 8)))
      (raw_ptr_store_ptr (var p2) (var px))
      (let loaded_p (handle "RawBuf") (raw_ptr_load_ptr (var p2)))
      (let v32 u32 (raw_ptr_load_u32 (var loaded_p)))
      (raw_ptr_store_u32 (var loaded_p) (var v32))
      (let v64 u64 (raw_ptr_load_u64 (var loaded_p)))
      (let sz u64 (sizeof_type (struct "EcArgs")))
      (ret (add (var v64) (var sz))))))
)lisp";

    const auto d1 = decode_sexpr(src);
    CHECK(d1.ok);
    if (!d1.ok) {
        for (const auto& dg : d1.diagnostics) std::cerr << "  [codec] " << dg.message << "\n";
        return;
    }
    CHECK(d1.value.ir_version == 11);
    CHECK(uses_v11_features(d1.value));
    CHECK(d1.value.structs.size() == 1 && d1.value.structs[0].repr_c);

    // S-expr -> JSON -> AST
    const std::string jstr = encode_json(d1.value);
    const auto d2 = decode_json(jstr);
    CHECK(d2.ok);
    CHECK(d2.value == d1.value);

    // AST -> Lite3 -> AST
    const auto l3 = encode_lite3(d1.value);
    CHECK(l3.ok);
    const auto d3 = decode_lite3(std::span<const uint8_t>(l3.value.data(), l3.value.size()));
    CHECK(d3.ok);
    CHECK(d3.value == d1.value);

    // AST -> S-expr -> AST
    const std::string s2 = encode_sexpr(d3.value);
    const auto d4 = decode_sexpr(s2);
    CHECK(d4.ok);
    CHECK(d4.value == d1.value);
}

// ============================================================================
// Test 2: Z3 Soundness — var_addr_mut Havocing & sizeof_type > 0
// ============================================================================
void test_var_addr_mut_z3_soundness() {
    // Negative test: C may mutate x through (var_addr_mut x), so (ensures (eq result 42)) MUST fail!
    const char* unsound_src = R"lisp(
(module "v11_soundness_neg"
  (extern "extern:mutate_u64" (c_name "mutate_u64")
    (params (out (handle "RawBuf"))) (ret void) (effects ffi write_mem))
  (fn "fn:bad_assumption" (name "bad_assumption") (export_c true)
    (params) (ret u64) (effects ffi write_mem)
    (ensures (eq (var result) (u64 42)))
    (body
      (let x u64 (u64 42))
      (expr (call "extern:mutate_u64" (var_addr_mut x)))
      (ret (var x)))))
)lisp";
    const auto neg_dec = decode_sexpr(unsound_src);
    CHECK(neg_dec.ok);
    if (neg_dec.ok) {
        const auto vres = TelosVerifier::verify(neg_dec.value);
        CHECK(!vres.ok);
        bool saw_postcond = false;
        for (const auto& d : vres.diagnostics) {
            if (d.code == "PostconditionNotMet") {
                saw_postcond = true;
            }
        }
        if (!saw_postcond) {
            for (const auto& d : vres.diagnostics) {
                std::cerr << "  [sound_neg] " << d.code << ": " << d.message << "\n";
            }
        }
        CHECK(saw_postcond);
    }

    // Positive test: sizeof_type is provably > 0
    const char* sound_src = R"lisp(
(module "v11_soundness_pos"
  (struct "Pair" (repr c) (field a u64) (field b u64))
  (fn "fn:sz_pos" (name "sz_pos") (export_c true)
    (params) (ret u64) (effects)
    (ensures (gt (var result) (u64 0)))
    (body
      (ret (sizeof_type (struct "Pair"))))))
)lisp";
    const auto pos_dec = decode_sexpr(sound_src);
    CHECK(pos_dec.ok);
    if (pos_dec.ok) {
        const auto vres = TelosVerifier::verify(pos_dec.value);
        CHECK(vres.ok);
        if (!vres.ok) {
            for (const auto& d : vres.diagnostics) {
                std::cerr << "  [sound_pos] " << d.code << ": " << d.message << "\n";
            }
        }
    }
}

// ============================================================================
// Test 3: Real Host OpenSSL libcrypto (SHA256) via --pkg-config libcrypto
// ============================================================================
void test_real_openssl_sha256_exe() {
    const auto tmp = make_temp_dir("openssl");
    const auto src_path = tmp / "sha256_app.telos";
    const auto exe_path = tmp / "sha256_app";

    // SHA-256("abc") = ba7816bf 8f01cfea 414140de 5dae2223 ...
    // First 4 bytes big-endian = 0xba7816bf = 3128432319u
    // Next  4 bytes big-endian = 0x8f01cfea = 2399260650u
    const char* telos_src = R"lisp(
(module "sha256_app"
  (extern "extern:SHA256" (c_name "SHA256")
    (params (d (handle "RawBuf")) (n u64) (md (handle "RawBuf")))
    (ret (handle "RawBuf"))
    (effects ffi read_mem write_mem))
  (fn "fn:main" (name "main") (export_c true)
    (params) (ret i32) (effects ffi read_mem write_mem)
    (body
      (let digest (stack_buf u8 32) (stack_buf_zero u8 32))
      (expr (call "extern:SHA256"
        (slice_as_raw_ptr (strz_as_slice (str_z "abc")))
        (u64 3)
        (slice_as_raw_ptr (buf_as_mut_slice digest))))
      (let w0 u32 (slice_load_u32_be (buf_as_slice digest) (i64 0)))
      (let w1 u32 (slice_load_u32_be (buf_as_slice digest) (i64 4)))
      (if (and (eq (var w0) (u32 3128432319)) (eq (var w1) (u32 2399260650)))
        (then (ret (i32 0)))
        (else (ret (i32 1)))))))
)lisp";
    write_text_file(src_path, telos_src);

    const auto build_res = run_proc({
        TELOS_CLI_PATH, "build",
        "--input", src_path.string(),
        "--emit-exe", exe_path.string(),
        "--pkg-config", "libcrypto",
        "--allow-unkeyed"
    });
    CHECK(build_res.exit_code == 0);
    if (build_res.exit_code != 0) {
        std::cerr << "[openssl build stdout] " << build_res.stdout_data << "\n";
        std::cerr << "[openssl build stderr] " << build_res.stderr_data << "\n";
        std::filesystem::remove_all(tmp);
        return;
    }

    const auto run_res = run_proc({exe_path.string()});
    CHECK(run_res.exit_code == 0);
    std::filesystem::remove_all(tmp);
}

// ============================================================================
// Test 4: Real Host zlib (compress2 + uncompress + var_addr_mut out-params)
//         Verified in BOTH ORC JIT (dlopen libz) AND Native Exe (-l z)!
// ============================================================================
void test_real_zlib_jit_and_exe() {
    const char* telos_src = R"lisp(
(module "zlib_roundtrip"
  (extern "extern:compress2" (c_name "compress2")
    (params (dest (handle "RawBuf")) (dest_len (handle "RawBuf"))
            (source (handle "RawBuf")) (source_len u64) (level i32))
    (ret i32)
    (effects ffi read_mem write_mem))
  (extern "extern:uncompress" (c_name "uncompress")
    (params (dest (handle "RawBuf")) (dest_len (handle "RawBuf"))
            (source (handle "RawBuf")) (source_len u64))
    (ret i32)
    (effects ffi read_mem write_mem))
  (fn "fn:main" (name "main") (export_c true)
    (params) (ret i32) (effects ffi read_mem write_mem)
    (body
      (let msg str_z (str_z "Telos 1.0.0 GA zero-copy verified compression payload! Telos 1.0.0 GA zero-copy verified compression payload! Telos 1.0.0 GA!"))
      (let src_len i64 (slice_len (strz_as_slice (var msg))))
      (let comp_buf (stack_buf u8 256) (stack_buf_zero u8 256))
      (let comp_len u64 (u64 256))
      (let rc1 i32 (call "extern:compress2"
        (slice_as_raw_ptr (buf_as_mut_slice comp_buf))
        (var_addr_mut comp_len)
        (slice_as_raw_ptr (strz_as_slice (var msg)))
        (cast u64 (var src_len))
        (i32 6)))
      (if (neq (var rc1) (i32 0)) (then (ret (i32 10))) (else))
      (if (gte (var comp_len) (cast u64 (var src_len))) (then (ret (i32 11))) (else))
      (let out_buf (stack_buf u8 256) (stack_buf_zero u8 256))
      (let out_len u64 (u64 256))
      (let rc2 i32 (call "extern:uncompress"
        (slice_as_raw_ptr (buf_as_mut_slice out_buf))
        (var_addr_mut out_len)
        (slice_as_raw_ptr (buf_as_slice comp_buf))
        (var comp_len)))
      (if (neq (var rc2) (i32 0)) (then (ret (i32 12))) (else))
      (if (neq (var out_len) (cast u64 (var src_len))) (then (ret (i32 13))) (else))
      (if (slice_eq (strz_as_slice (var msg))
                    (raw_ptr_as_slice (slice_as_raw_ptr (buf_as_slice out_buf)) (var src_len)))
        (then (ret (i32 0)))
        (else (ret (i32 14)))))))
)lisp";

    // Part A: ORC JIT execution via dlopen("libz.so")
    const auto dec = decode_sexpr(telos_src);
    CHECK(dec.ok);
    if (!dec.ok) {
        for (const auto& d : dec.diagnostics) std::cerr << "  [zlib dec] " << d.message << "\n";
        return;
    }
    const auto vres = TelosVerifier::verify(dec.value);
    CHECK(vres.ok && vres.verified.has_value());
    if (!vres.ok || !vres.verified.has_value()) {
        for (const auto& d : vres.diagnostics) std::cerr << "  [zlib verify] " << d.message << "\n";
        return;
    }

    CodegenOptions jit_opts;
    jit_opts.opt_level = OptLevel::O2;
    jit_opts.jit_link_opts.link_libs = {"z"};
    const auto jit_res = TelosLlvmBackend::run_jit(*vres.verified, "main", jit_opts);
    CHECK(jit_res.ok);
    if (!jit_res.ok) {
        std::cerr << "  [zlib jit err] " << jit_res.error << "\n";
    } else {
        CHECK(jit_res.exit_value == 0);
    }

    // Part B: Native executable via `telos build --emit-exe ... -l z`
    const auto tmp = make_temp_dir("zlib");
    const auto src_path = tmp / "zlib_roundtrip.telos";
    const auto exe_path = tmp / "zlib_roundtrip";
    write_text_file(src_path, telos_src);

    const auto build_res = run_proc({
        TELOS_CLI_PATH, "build",
        "--input", src_path.string(),
        "--emit-exe", exe_path.string(),
        "-l", "z",
        "--allow-unkeyed"
    });
    CHECK(build_res.exit_code == 0);
    if (build_res.exit_code == 0) {
        const auto run_res = run_proc({exe_path.string()});
        CHECK(run_res.exit_code == 0);
    } else {
        std::cerr << "[zlib exe stderr] " << build_res.stderr_data << "\n";
    }
    std::filesystem::remove_all(tmp);
}

// ============================================================================
// Test 5: liberasurecode-Style C Shared Library ((repr c) + char*** out-param)
//         + Telos --emit-shared (.so) Loaded via dlopen/dlsym
// ============================================================================
void test_ec_style_repr_c_and_emit_shared() {
    const auto tmp = make_temp_dir("ec_shared");
    const auto c_src = tmp / "mock_ec.c";
    const auto c_so = tmp / "libmock_ec.so";
    const auto telos_src_path = tmp / "ec_plugin.telos";
    const auto telos_so = tmp / "libtelos_ec_plugin.so";

    write_text_file(c_src, R"c(
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int32_t k;
    int32_t m;
    uint32_t hd;
    uint32_t flags;
} EcArgs;

int32_t mock_ec_create(const EcArgs* args) {
    if (!args) return -1;
    if (args->k != 4 || args->m != 2 || args->hd != 3u || args->flags != 0x55AAu) return -2;
    return 7;
}

int32_t mock_ec_encode(int32_t desc, const uint8_t* data, uint64_t data_len,
                       uint8_t*** out_frags, uint64_t* out_frag_len) {
    if (desc != 7 || !data || data_len < 4 || !out_frags || !out_frag_len) return -3;
    uint8_t** frags = (uint8_t**)malloc(2 * sizeof(uint8_t*));
    frags[0] = (uint8_t*)malloc(4);
    frags[1] = (uint8_t*)malloc(4);
    memcpy(frags[0], data, 4);
    for (int i = 0; i < 4; ++i) frags[1][i] = (uint8_t)(data[i] ^ 0xFFu);
    *out_frags = frags;
    *out_frag_len = 4;
    return 0;
}

void mock_ec_free(uint8_t** frags) {
    if (!frags) return;
    free(frags[0]);
    free(frags[1]);
    free(frags);
}
)c");

    const auto cc_res = run_proc({
        "cc", "-shared", "-fPIC", "-O2",
        c_src.string(), "-o", c_so.string()
    });
    CHECK(cc_res.exit_code == 0);
    if (cc_res.exit_code != 0) {
        std::cerr << "[mock_ec cc stderr] " << cc_res.stderr_data << "\n";
        std::filesystem::remove_all(tmp);
        return;
    }

    write_text_file(telos_src_path, R"lisp(
(module "ec_plugin"
  (struct "EcArgs" (vis public) (repr c)
    (field k i32)
    (field m i32)
    (field hd u32)
    (field flags u32))
  (extern "extern:mock_ec_create" (c_name "mock_ec_create")
    (params (args (handle "RawBuf"))) (ret i32) (effects ffi read_mem))
  (extern "extern:mock_ec_encode" (c_name "mock_ec_encode")
    (params (desc i32) (data (handle "RawBuf")) (data_len u64)
            (out_frags (handle "RawBuf")) (out_frag_len (handle "RawBuf")))
    (ret i32) (effects ffi read_mem write_mem))
  (extern "extern:mock_ec_free" (c_name "mock_ec_free")
    (params (frags (handle "RawBuf"))) (ret void) (effects ffi write_mem))
  (fn "fn:telos_ec_roundtrip" (name "telos_ec_roundtrip") (export_c true) (vis public)
    (params) (ret i32) (effects ffi read_mem write_mem)
    (body
      (let sz u64 (sizeof_type (struct "EcArgs")))
      (if (neq (var sz) (u64 16)) (then (ret (i32 101))) (else))
      (let args (struct "EcArgs")
        (struct_init "EcArgs" (i32 4) (i32 2) (u32 3) (u32 21930)))
      (let desc i32 (call "extern:mock_ec_create" (var_addr_mut args)))
      (if (neq (var desc) (i32 7)) (then (ret (i32 102))) (else))
      (let frags (handle "RawBuf") (handle_null "RawBuf"))
      (let frag_len u64 (u64 0))
      (let rc i32 (call "extern:mock_ec_encode"
        (var desc)
        (slice_as_raw_ptr (strz_as_slice (str_z "ABCD")))
        (u64 4)
        (var_addr_mut frags)
        (var_addr_mut frag_len)))
      (if (neq (var rc) (i32 0)) (then (ret (i32 103))) (else))
      (if (neq (var frag_len) (u64 4)) (then (ret (i32 104))) (else))
      (let frag0_ptr (handle "RawBuf") (raw_ptr_load_ptr (var frags)))
      (let frag1_ptr (handle "RawBuf") (raw_ptr_load_ptr (raw_ptr_offset (var frags) (i64 8))))
      (let b0 u8 (slice_index (raw_ptr_as_slice (var frag0_ptr) (i64 4)) (i64 0)))
      (let b1 u8 (slice_index (raw_ptr_as_slice (var frag1_ptr) (i64 4)) (i64 0)))
      (let xored u32 (bit_xor (cast u32 (var b0)) (cast u32 (var b1))))
      (expr (call "extern:mock_ec_free" (var frags)))
      (if (eq (var xored) (u32 255))
        (then (ret (i32 42)))
        (else (ret (i32 105)))))))
)lisp");

    const auto build_res = run_proc({
        TELOS_CLI_PATH, "build",
        "--input", telos_src_path.string(),
        "--emit-shared", telos_so.string(),
        "-L", tmp.string(),
        "-l", "mock_ec",
        "--allow-unkeyed"
    });
    CHECK(build_res.exit_code == 0);
    if (build_res.exit_code != 0) {
        std::cerr << "[ec_plugin build stdout] " << build_res.stdout_data << "\n";
        std::cerr << "[ec_plugin build stderr] " << build_res.stderr_data << "\n";
        std::filesystem::remove_all(tmp);
        return;
    }
    CHECK(std::filesystem::is_regular_file(telos_so));

    void* handle = dlopen(telos_so.c_str(), RTLD_NOW | RTLD_LOCAL);
    CHECK(handle != nullptr);
    if (handle != nullptr) {
        using Fn = int32_t (*)();
        auto fn = reinterpret_cast<Fn>(dlsym(handle, "telos_ec_roundtrip"));
        CHECK(fn != nullptr);
        if (fn != nullptr) {
            CHECK(fn() == 42);
        }
        dlclose(handle);
    } else {
        std::cerr << "[dlopen err] " << dlerror() << "\n";
    }
    std::filesystem::remove_all(tmp);
}

// ============================================================================
// Test 6: Zero-Config Built-In stdlib Auto-Resolution + Manifest link_libs
// ============================================================================
void test_builtin_stdlib_and_manifest_link() {
    const auto tmp = make_temp_dir("std_ws");
    const auto exe_path = tmp / "std_app";

    // Notice: NO "dependencies" field at all! `telos_bytes` is auto-resolved from bundled stdlib!
    write_text_file(tmp / "telos.workspace.json", R"json({
  "schema_version": 1,
  "workspace_name": "zero_config_std_app",
  "modules": [
    { "name": "app", "path": "app.telos" }
  ],
  "build": {
    "artifact_kind": "exe",
    "link_libs": ["z"]
  }
})json");

    write_text_file(tmp / "app.telos", R"lisp(
(module "app"
  (import "telos_bytes")
  (extern "extern:zlibVersion" (c_name "zlibVersion")
    (params) (ret str_z) (effects ffi read_mem))
  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params) (ret i32) (effects ffi read_mem)
    (body
      (let ver_s str_z (call "extern:zlibVersion"))
      (let h u64 (call "telos_bytes::fn:bytes_hash_fnv64" (strz_as_slice (var ver_s))))
      (if (and (gt (slice_len (strz_as_slice (var ver_s))) (i64 0)) (neq (var h) (u64 0)))
        (then (ret (i32 0)))
        (else (ret (i32 1)))))))
)lisp");

    const auto build_res = run_proc({
        TELOS_CLI_PATH, "ws", "build",
        "--dir", tmp.string(),
        "--emit-exe", exe_path.string()
    });
    CHECK(build_res.exit_code == 0);
    if (build_res.exit_code != 0) {
        std::cerr << "[std_ws build stdout] " << build_res.stdout_data << "\n";
        std::cerr << "[std_ws build stderr] " << build_res.stderr_data << "\n";
        std::filesystem::remove_all(tmp);
        return;
    }

    const auto run_res = run_proc({exe_path.string()});
    CHECK(run_res.exit_code == 0);
    std::filesystem::remove_all(tmp);
}

}  // namespace

int main() {
    test_ir_v11_codec_bijection();
    test_var_addr_mut_z3_soundness();
    test_real_openssl_sha256_exe();
    test_real_zlib_jit_and_exe();
    test_ec_style_repr_c_and_emit_shared();
    test_builtin_stdlib_and_manifest_link();

    std::cout << "test_telos_m12_ga: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
