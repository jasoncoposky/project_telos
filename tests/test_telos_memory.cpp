#include "telos/borrow_check.hpp"
#include "telos/codec.hpp"
#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/typecheck.hpp"
#include "telos/verifier.hpp"

#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>

#define CHECK(cond)                                                                                \
    do {                                                                                           \
        if (!(cond)) {                                                                             \
            std::cerr << "CHECK FAILED at " << __FILE__ << ":" << __LINE__ << ": " #cond << "\n"; \
            std::exit(1);                                                                          \
        }                                                                                          \
    } while (0)

using namespace telos;

namespace {

void test_ir_v7_roundtrip_codecs() {
    const std::string sexpr = R"(
(module "m8a_roundtrip"
  (ir_version 7)
  (struct "WriteCursor" (vis public) (align 64)
    (field head (atomic u64) (align 64))
    (field tail u64 (align 64)))
  (struct "ReadView" (vis public) (linear true)
    (field data (slice u8))
    (field pin (linear_handle "ReadPin")))
  (fn "fn:demo" (name "demo")
    (params (n i64))
    (ret i64)
    (effects alloc read_mem write_mem)
    (body
      (let sb (stack_buf u8 256) (stack_buf_zero u8 256))
      (let hb (buf u8) (buf_alloc u8 (var n) (align 4096)))
      (ret (buf_len (var sb))))))
)";

    const auto dec = decode_sexpr(sexpr);
    if (!dec.ok) {
        for (const auto& d : dec.diagnostics) {
            std::cerr << "decode_sexpr diag: [" << d.code << "] " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(dec.ok);
    const TelosModule& mod = dec.value;
    CHECK(mod.ir_version == 7);
    CHECK(uses_v7_features(mod));
    CHECK(mod.structs.size() == 2);
    CHECK(mod.structs[0].align_bytes == 64);
    CHECK(!mod.structs[0].is_linear);
    CHECK(mod.structs[0].fields[0].align_bytes == 64);
    CHECK(mod.structs[0].fields[1].align_bytes == 64);
    CHECK(mod.structs[1].is_linear);
    CHECK(mod.structs[1].fields[1].type.kind == TypeKind::Handle);
    CHECK(mod.structs[1].fields[1].type.is_linear);
    CHECK(mod.structs[1].fields[1].type.name == "ReadPin");

    // S-expr round-trip
    const std::string re_sexpr = encode_sexpr(mod);
    const auto dec2 = decode_sexpr(re_sexpr);
    CHECK(dec2.ok);
    CHECK(dec2.value == mod);

    // JSON round-trip
    const std::string json_str = encode_json(mod);
    const auto dec_json = decode_json(json_str);
    if (!dec_json.ok) {
        for (const auto& d : dec_json.diagnostics) {
            std::cerr << "decode_json diag: [" << d.code << "] " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(dec_json.ok);
    CHECK(dec_json.value == mod);

    // Lite3 binary round-trip
    const auto enc_l3 = encode_lite3(mod);
    CHECK(enc_l3.ok);
    const auto dec_l3 = decode_lite3(enc_l3.value);
    if (!dec_l3.ok) {
        for (const auto& d : dec_l3.diagnostics) {
            std::cerr << "decode_lite3 diag: [" << d.code << "] " << d.json_path << ": "
                      << d.message << "\n";
        }
    }
    CHECK(dec_l3.ok);
    CHECK(dec_l3.value == mod);

    // string_to_type / type_to_string round-trip
    const auto parsed_sb = string_to_type("stack_buf<u8,256>");
    CHECK(parsed_sb.has_value());
    CHECK(parsed_sb->kind == TypeKind::StackBuf);
    CHECK(parsed_sb->array_len == 256);
    CHECK(type_to_string(*parsed_sb) == "stack_buf<u8,256>");

    const auto parsed_lh = string_to_type("linear_handle<ReadPin>");
    CHECK(parsed_lh.has_value());
    CHECK(parsed_lh->kind == TypeKind::Handle && parsed_lh->is_linear);
    CHECK(type_to_string(*parsed_lh) == "linear_handle<ReadPin>");

    std::cout << "[PASS] test_ir_v7_roundtrip_codecs\n";
}

bool has_diag_code(const std::vector<dendron::synth::RepairDiagnostic>& diags,
                   std::string_view code) {
    for (const auto& d : diags) {
        if (d.code == code) return true;
    }
    return false;
}

void test_typecheck_and_borrow_m8a() {
    // 1. IR version gate: v7 feature in ir_version 6 must fail with InvalidIrVersion
    {
        const auto dec = decode_sexpr(R"(
(module "m_bad_ver"
  (ir_version 6)
  (struct "BadAlign" (align 64) (field x i64)))
)");
        CHECK(dec.ok);
        const auto tc = TelosTypeChecker().check(dec.value);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "InvalidIrVersion"));
    }

    // 2. Invalid non-pow2 and >4096 alignment rejected
    {
        const auto dec = decode_sexpr(R"(
(module "m_bad_align"
  (ir_version 7)
  (struct "S1" (align 3) (field x i64 (align 8192))))
)");
        CHECK(dec.ok);
        const auto tc = TelosTypeChecker().check(dec.value);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "InvalidAlignment"));
    }

    // 3. Invalid stack_buf length (0) rejected
    {
        const auto dec = decode_sexpr(R"(
(module "m_bad_sb"
  (ir_version 7)
  (fn "fn:f" (name "f") (params) (ret i64) (effects pure)
    (body
      (let sb (stack_buf u8 0) (stack_buf_zero u8 0))
      (ret (buf_len (var sb))))))
)");
        CHECK(dec.ok);
        const auto tc = TelosTypeChecker().check(dec.value);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "InvalidStackBufLen"));
    }

    // 4. Valid pure stack_buf (zero Alloc effect!) passes typecheck & borrow check
    {
        const auto dec = decode_sexpr(R"(
(module "m_good_sb"
  (ir_version 7)
  (fn "fn:f" (name "f") (params) (ret i64) (effects pure)
    (body
      (let sb (stack_buf u8 64) (stack_buf_zero u8 64))
      (slice_set sb (i64 0) (cast u8 (i32 42)))
      (ret (buf_len (var sb))))))
)");
        CHECK(dec.ok);
        const auto tc = TelosTypeChecker().check(dec.value);
        CHECK(tc.ok);
        const auto bc = TelosBorrowChecker().check(dec.value);
        CHECK(bc.ok);
    }

    // 5. Escaping slice from local stack_buf rejected by borrow check
    {
        const auto dec = decode_sexpr(R"(
(module "m_escape_sb"
  (ir_version 7)
  (fn "fn:f" (name "f") (params) (ret (mut_slice u8)) (effects pure)
    (body
      (let sb (stack_buf u8 32) (stack_buf_zero u8 32))
      (ret (buf_as_mut_slice sb)))))
)");
        CHECK(dec.ok);
        const auto bc = TelosBorrowChecker().check(dec.value);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "EscapingStackBorrow"));
    }

    // 6. Linear handle & linear struct: consume via call / return passes
    {
        const auto dec = decode_sexpr(R"(
(module "m_linear_ok"
  (ir_version 7)
  (struct "ReadView" (linear true)
    (field len i64)
    (field pin (linear_handle "ReadPin")))
  (extern "ext:acquire" (c_name "acquire_pin") (params) (ret (linear_handle "ReadPin")) (effects ffi))
  (extern "ext:release" (c_name "release_pin") (params (h (linear_handle "ReadPin"))) (ret i32) (effects ffi))
  (fn "fn:consume_view" (name "consume_view")
    (params (v (struct "ReadView")))
    (ret i32)
    (effects ffi)
    (body
      (ret (call "ext:release" (field (var v) pin)))))
  (fn "fn:good" (name "good")
    (params (flag bool))
    (ret i32)
    (effects ffi)
    (body
      (let h (linear_handle "ReadPin") (call "ext:acquire"))
      (let v (struct "ReadView") (struct_init "ReadView" (i64 16) (var h)))
      (if (var flag)
        (then (ret (call "fn:consume_view" (var v))))
        (else (ret (call "fn:consume_view" (var v))))))))
)");
        CHECK(dec.ok);
        const auto tc = TelosTypeChecker().check(dec.value);
        if (!tc.ok) {
            for (const auto& d : tc.diagnostics) std::cerr << "tc: " << d.code << ": " << d.message << "\n";
        }
        CHECK(tc.ok);
        const auto bc = TelosBorrowChecker().check(dec.value);
        if (!bc.ok) {
            for (const auto& d : bc.diagnostics) std::cerr << "bc: " << d.code << ": " << d.message << "\n";
        }
        CHECK(bc.ok);
    }

    // 7. Linear handle leaked on fallthrough / early return -> UnconsumedLinearValue
    {
        const auto dec = decode_sexpr(R"(
(module "m_linear_leak"
  (ir_version 7)
  (extern "ext:acquire" (c_name "acquire_pin") (params) (ret (linear_handle "ReadPin")) (effects ffi))
  (fn "fn:leak" (name "leak") (params) (ret i32) (effects ffi)
    (body
      (let h (linear_handle "ReadPin") (call "ext:acquire"))
      (ret (i32 0)))))
)");
        CHECK(dec.ok);
        CHECK(TelosTypeChecker().check(dec.value).ok);
        const auto bc = TelosBorrowChecker().check(dec.value);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UnconsumedLinearValue"));
    }

    // 8. Linear handle branch mismatch (consumed in then, leaked in else) -> LinearBranchMismatch
    {
        const auto dec = decode_sexpr(R"(
(module "m_linear_branch"
  (ir_version 7)
  (extern "ext:acquire" (c_name "acquire_pin") (params) (ret (linear_handle "ReadPin")) (effects ffi))
  (extern "ext:release" (c_name "release_pin") (params (h (linear_handle "ReadPin"))) (ret i32) (effects ffi))
  (fn "fn:mismatch" (name "mismatch") (params (cond bool)) (ret i32) (effects ffi)
    (body
      (let h (linear_handle "ReadPin") (call "ext:acquire"))
      (if (var cond)
        (then (expr (call "ext:release" (var h))))
        (else))
      (ret (i32 0)))))
)");
        CHECK(dec.ok);
        CHECK(TelosTypeChecker().check(dec.value).ok);
        const auto bc = TelosBorrowChecker().check(dec.value);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "LinearBranchMismatch"));
    }

    // 9. Linear handle overwrite while live -> UnconsumedLinearValue
    {
        const auto dec = decode_sexpr(R"(
(module "m_linear_overwrite"
  (ir_version 7)
  (extern "ext:acquire" (c_name "acquire_pin") (params) (ret (linear_handle "ReadPin")) (effects ffi))
  (extern "ext:release" (c_name "release_pin") (params (h (linear_handle "ReadPin"))) (ret i32) (effects ffi))
  (fn "fn:ow" (name "ow") (params) (ret i32) (effects ffi)
    (body
      (let h (linear_handle "ReadPin") (call "ext:acquire"))
      (set h (call "ext:acquire"))
      (ret (call "ext:release" (var h))))))
)");
        CHECK(dec.ok);
        CHECK(TelosTypeChecker().check(dec.value).ok);
        const auto bc = TelosBorrowChecker().check(dec.value);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UnconsumedLinearValue"));
    }

    // 10. Linear handle double-consume -> UseAfterMove
    {
        const auto dec = decode_sexpr(R"(
(module "m_linear_dbl"
  (ir_version 7)
  (extern "ext:acquire" (c_name "acquire_pin") (params) (ret (linear_handle "ReadPin")) (effects ffi))
  (extern "ext:release" (c_name "release_pin") (params (h (linear_handle "ReadPin"))) (ret i32) (effects ffi))
  (fn "fn:dbl" (name "dbl") (params) (ret i32) (effects ffi)
    (body
      (let h (linear_handle "ReadPin") (call "ext:acquire"))
      (expr (call "ext:release" (var h)))
      (ret (call "ext:release" (var h))))))
)");
        CHECK(dec.ok);
        CHECK(TelosTypeChecker().check(dec.value).ok);
        const auto bc = TelosBorrowChecker().check(dec.value);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UseAfterMove"));
    }

    std::cout << "[PASS] test_typecheck_and_borrow_m8a\n";
}

void test_z3_static_stack_buf_proofs() {
    // 1. Static in-bounds LE store/load & zero-init proof succeeds with 0 failures
    {
        const auto dec = decode_sexpr(R"(
(module "m_z3_sb_ok"
  (ir_version 7)
  (fn "fn:ok" (name "ok") (export_c true)
    (params (val u32))
    (ret u32)
    (effects pure)
    (ensures (eq (var result) (var val)))
    (body
      (let sb (stack_buf u8 64) (stack_buf_zero u8 64))
      (slice_store_u32_le sb (i64 60) (var val))
      (ret (slice_load_u32_le (var sb) (i64 60))))))
)");
        CHECK(dec.ok);
        const auto vres = TelosVerifier::verify(dec.value);
        if (!vres.ok) {
            for (const auto& d : vres.diagnostics) {
                std::cerr << "z3 ok diag: [" << d.code << "] " << d.message << "\n";
            }
        }
        CHECK(vres.ok);
        CHECK(vres.report.vc_checks_passed > 0);
    }

    // 2. Out-of-bounds u32 LE read at offset 61 of 64-byte stack_buf fails Z3!
    {
        const auto dec = decode_sexpr(R"(
(module "m_z3_sb_oob"
  (ir_version 7)
  (fn "fn:oob" (name "oob") (export_c true)
    (params)
    (ret u32)
    (effects pure)
    (body
      (let sb (stack_buf u8 64) (stack_buf_zero u8 64))
      (ret (slice_load_u32_le (var sb) (i64 61))))))
)");
        CHECK(dec.ok);
        const auto vres = TelosVerifier::verify(dec.value);
        CHECK(!vres.ok);
    }

    std::cout << "[PASS] test_z3_static_stack_buf_proofs\n";
}

void test_codegen_aligned_struct_and_c11_header() {
    const auto dec = decode_sexpr(R"(
(module "m_align_struct"
  (ir_version 7)
  (struct "RingHead" (vis public) (align 64)
    (field head u64)
    (field tail u64 (align 64)))
  (fn "fn:read_ring" (name "read_ring") (export_c true)
    (params (r (ref (struct "RingHead"))))
    (ret u64)
    (effects read_mem)
    (body
      (ret (add (field (var r) head) (field (var r) tail)))))
  (fn "fn:main" (name "main")
    (params)
    (ret i64)
    (effects read_mem)
    (body
      (let r (struct "RingHead") (struct_init "RingHead" (u64 100) (u64 23)))
      (ret (cast i64 (call "fn:read_ring" (borrow r)))))))
)");
    CHECK(dec.ok);
    const auto vres = TelosVerifier::verify(dec.value);
    if (!vres.ok) {
        for (const auto& d : vres.diagnostics) {
            std::cerr << "align verify diag: [" << d.code << "] " << d.message << "\n";
        }
    }
    CHECK(vres.ok);

    CodegenOptions opts_o0;
    opts_o0.opt_level = OptLevel::O0;
    const auto ir_res = TelosLlvmBackend::emit_ir(*vres.verified, opts_o0);
    if (!ir_res.ok) {
        std::cerr << "align emit_ir error: " << ir_res.error << "\n";
    }
    CHECK(ir_res.ok);
    // Packed over-aligned struct: <{ i64, [56 x i8], i64, [56 x i8] }>
    CHECK(ir_res.llvm_ir.find("<{ i64, [56 x i8], i64, [56 x i8] }>") != std::string::npos);
    CHECK(ir_res.llvm_ir.find("align 64") != std::string::npos);

    const auto jit_res = TelosLlvmBackend::run_jit(*vres.verified, "main");
    if (!jit_res.ok) {
        std::cerr << "align jit error: " << jit_res.error << "\n";
    }
    CHECK(jit_res.ok);
    CHECK(jit_res.exit_value == 123);

    // Emit C11 header and validate exact sizeof / alignof / offsetof parity with gcc C11 & g++ C++20
    const std::string hdr = TelosLlvmBackend::emit_c_header(*vres.verified);
    CHECK(hdr.find("TELOS_ALIGNAS(64)") != std::string::npos);

    const auto tmp_dir = std::filesystem::temp_directory_path() / "telos_m8a_align_test";
    std::filesystem::create_directories(tmp_dir);
    const auto hdr_path = tmp_dir / "ring_head.h";
    const auto c_path = tmp_dir / "check_c11.c";
    const auto cpp_path = tmp_dir / "check_cpp20.cpp";
    {
        std::ofstream ofs(hdr_path);
        ofs << hdr;
    }
    {
        std::ofstream ofs(c_path);
        ofs << "#include \"ring_head.h\"\n"
            << "_Static_assert(sizeof(RingHead) == 128, \"sizeof mismatch\");\n"
            << "_Static_assert(_Alignof(RingHead) == 64, \"alignof mismatch\");\n"
            << "_Static_assert(offsetof(RingHead, head) == 0, \"head offset mismatch\");\n"
            << "_Static_assert(offsetof(RingHead, tail) == 64, \"tail offset mismatch\");\n"
            << "int dummy_c11(void) { return 0; }\n";
    }
    {
        std::ofstream ofs(cpp_path);
        ofs << "#include \"ring_head.h\"\n"
            << "static_assert(sizeof(RingHead) == 128, \"sizeof mismatch\");\n"
            << "static_assert(alignof(RingHead) == 64, \"alignof mismatch\");\n"
            << "static_assert(offsetof(RingHead, head) == 0, \"head offset mismatch\");\n"
            << "static_assert(offsetof(RingHead, tail) == 64, \"tail offset mismatch\");\n"
            << "int dummy_cpp20() { return 0; }\n";
    }
    const std::string c_cmd =
        "gcc -x c -std=c11 -Wall -Wextra -Werror -fsyntax-only -I\"" + tmp_dir.string() + "\" \"" +
        c_path.string() + "\"";
    CHECK(std::system(c_cmd.c_str()) == 0);
    const std::string cpp_cmd =
        "g++ -x c++ -std=c++20 -Wall -Wextra -Werror -fsyntax-only -I\"" + tmp_dir.string() +
        "\" \"" + cpp_path.string() + "\"";
    CHECK(std::system(cpp_cmd.c_str()) == 0);

    // Full cross-ABI link & runtime test: C11 constructs RingHead, calls Telos read_ring()!
    const auto obj_path = tmp_dir / "ring_head.o";
    const auto run_c_path = tmp_dir / "run_abi.c";
    const auto exe_path = tmp_dir / "run_abi";
    CodegenOptions opts_o2;
    opts_o2.opt_level = OptLevel::O2;
    const auto obj_res = TelosLlvmBackend::emit_object(*vres.verified, obj_path.string(), opts_o2);
    CHECK(obj_res.ok);
    {
        std::ofstream ofs(run_c_path);
        ofs << "#include \"ring_head.h\"\n"
            << "#include <stdint.h>\n"
            << "int main(void) {\n"
            << "    RingHead rh = { 1000ULL, 337ULL };\n"
            << "    if (((uintptr_t)&rh % 64u) != 0u) return 2;\n"
            << "    uint64_t s = read_ring(&rh);\n"
            << "    return (s == 1337ULL) ? 0 : 3;\n"
            << "}\n";
    }
    const std::string link_cmd =
        "gcc -std=c11 -Wall -Wextra -Werror -I\"" + tmp_dir.string() + "\" \"" +
        run_c_path.string() + "\" \"" + obj_path.string() + "\" -o \"" + exe_path.string() +
        "\" && \"" + exe_path.string() + "\"";
    CHECK(std::system(link_cmd.c_str()) == 0);
    std::filesystem::remove_all(tmp_dir);

    std::cout << "[PASS] test_codegen_aligned_struct_and_c11_header\n";
}

void test_codegen_aligned_buf_alloc() {
    const auto dec = decode_sexpr(R"(
(module "m_align_buf"
  (ir_version 7)
  (fn "fn:alloc_page" (name "alloc_page") (export_c true)
    (params)
    (ret (result (buf u8) i32))
    (effects alloc read_mem write_mem)
    (body
      (ret (buf_alloc u8 (i64 4096) (align 4096)))))
  (fn "fn:main" (name "main")
    (params)
    (ret i64)
    (effects alloc read_mem write_mem)
    (body
      (let r (result (buf u8) i32) (buf_alloc u8 (i64 4096) (align 4096)))
      (match (var r)
        (arm "Ok" b
          (if (gte (buf_len (var b)) (i64 4096))
            (then
              (slice_store_u64_le b (i64 4088) (u64 987654))
              (ret (cast i64 (slice_load_u64_le (var b) (i64 4088)))))
            (else (ret (i64 -2)))))
        (arm "Err" e (ret (cast i64 (var e))))))))
)");
    CHECK(dec.ok);
    const auto vres = TelosVerifier::verify(dec.value);
    if (!vres.ok) {
        for (const auto& d : vres.diagnostics) {
            std::cerr << "buf_alloc verify diag: [" << d.code << "] " << d.message << "\n";
        }
    }
    CHECK(vres.ok);

    CodegenOptions opts_o0;
    opts_o0.opt_level = OptLevel::O0;
    const auto ir_res = TelosLlvmBackend::emit_ir(*vres.verified, opts_o0);
    CHECK(ir_res.ok);
    CHECK(ir_res.llvm_ir.find("@posix_memalign") != std::string::npos);
    CHECK(ir_res.llvm_ir.find("i64 4096") != std::string::npos);

    const auto jit_res = TelosLlvmBackend::run_jit(*vres.verified, "main");
    if (!jit_res.ok) {
        std::cerr << "buf_alloc jit error: " << jit_res.error << "\n";
    }
    CHECK(jit_res.ok);
    CHECK(jit_res.exit_value == 987654);

    // Runtime C11 verification that returned buffer pointer is truly 4096-byte aligned!
    const auto tmp_dir = std::filesystem::temp_directory_path() / "telos_m8a_buf_align_test";
    std::filesystem::create_directories(tmp_dir);
    const auto hdr_path = tmp_dir / "alloc_page.h";
    const auto obj_path = tmp_dir / "alloc_page.o";
    const auto c_path = tmp_dir / "check_align.c";
    const auto exe_path = tmp_dir / "check_align";
    {
        std::ofstream ofs(hdr_path);
        ofs << TelosLlvmBackend::emit_c_header(*vres.verified);
    }
    CHECK(TelosLlvmBackend::emit_object(*vres.verified, obj_path.string()).ok);
    {
        std::ofstream ofs(c_path);
        ofs << "#include \"alloc_page.h\"\n"
            << "#include <stdint.h>\n"
            << "#include <stdlib.h>\n"
            << "int main(void) {\n"
            << "    telos_result_F_u8_i32 r = alloc_page();\n"
            << "    if (r.tag != 0) return 2;\n"
            << "    uintptr_t p = (uintptr_t)r.payload.ok.data;\n"
            << "    int ok = (p != 0 && (p % 4096u) == 0u && r.payload.ok.len == 4096);\n"
            << "    free(r.payload.ok.data);\n"
            << "    return ok ? 0 : 3;\n"
            << "}\n";
    }
    const std::string cmd =
        "gcc -std=c11 -Wall -Wextra -Werror -I\"" + tmp_dir.string() + "\" \"" +
        c_path.string() + "\" \"" + obj_path.string() + "\" -o \"" + exe_path.string() +
        "\" && \"" + exe_path.string() + "\"";
    CHECK(std::system(cmd.c_str()) == 0);
    std::filesystem::remove_all(tmp_dir);

    std::cout << "[PASS] test_codegen_aligned_buf_alloc\n";
}

void test_codegen_stack_buf_zero_malloc() {
    const auto dec = decode_sexpr(R"(
(module "m_sb_jit"
  (ir_version 7)
  (fn "fn:fill_and_read" (name "fill_and_read")
    (params (ms (mut_slice u8)))
    (ret u32)
    (effects read_mem write_mem)
    (requires (gte (slice_len (var ms)) (i64 16)))
    (body
      (slice_store_u32_le ms (i64 8) (u32 305419896))
      (ret (slice_load_u32_le (var ms) (i64 8)))))
  (fn "fn:main" (name "main")
    (params)
    (ret i64)
    (effects read_mem write_mem)
    (body
      (let sb (stack_buf u8 256) (stack_buf_zero u8 256))
      (slice_store_u32_le sb (i64 0) (u32 42))
      (let v1 u32 (slice_load_u32_le (var sb) (i64 0)))
      (let v2 u32 (call "fn:fill_and_read" (buf_as_mut_slice sb)))
      (let n i64 (buf_len (var sb)))
      (ret (add (add (cast i64 (var v1)) (cast i64 (var v2))) (var n))))))
)");
    CHECK(dec.ok);
    const auto vres = TelosVerifier::verify(dec.value);
    if (!vres.ok) {
        for (const auto& d : vres.diagnostics) {
            std::cerr << "sb_jit verify diag: [" << d.code << "] " << d.message << "\n";
        }
    }
    CHECK(vres.ok);

    CodegenOptions opts_o0;
    opts_o0.opt_level = OptLevel::O0;
    const auto ir_res = TelosLlvmBackend::emit_ir(*vres.verified, opts_o0);
    CHECK(ir_res.ok);
    CHECK(ir_res.llvm_ir.find("alloca [256 x i8]") != std::string::npos);
    CHECK(ir_res.llvm_ir.find("@malloc") == std::string::npos);
    CHECK(ir_res.llvm_ir.find("@calloc") == std::string::npos);
    CHECK(ir_res.llvm_ir.find("@posix_memalign") == std::string::npos);

    const auto jit_o0 = TelosLlvmBackend::run_jit(*vres.verified, "main", opts_o0);
    CHECK(jit_o0.ok);
    CHECK(jit_o0.exit_value == 42LL + 305419896LL + 256LL);

    CodegenOptions opts_o3;
    opts_o3.opt_level = OptLevel::O3;
    const auto jit_o3 = TelosLlvmBackend::run_jit(*vres.verified, "main", opts_o3);
    CHECK(jit_o3.ok);
    CHECK(jit_o3.exit_value == 42LL + 305419896LL + 256LL);

    std::cout << "[PASS] test_codegen_stack_buf_zero_malloc\n";
}

void test_codegen_requires_llvm_assume_dce() {
    const auto dec = decode_sexpr(R"(
(module "m_assume_dce"
  (ir_version 7)
  (fn "fn:check_range" (name "check_range") (export_c true)
    (params (x i64))
    (ret i64)
    (effects pure)
    (requires (and (gte (var x) (i64 10)) (lte (var x) (i64 100))))
    (body
      (if (lt (var x) (i64 5))
        (then (ret (i64 999999)))
        (else
          (if (gt (var x) (i64 200))
            (then (ret (i64 888888)))
            (else (ret (add (var x) (i64 1)))))))))
  (fn "fn:main" (name "main")
    (params)
    (ret i64)
    (effects pure)
    (body
      (ret (call "fn:check_range" (i64 41))))))
)");
    CHECK(dec.ok);
    const auto vres = TelosVerifier::verify(dec.value);
    if (!vres.ok) {
        for (const auto& d : vres.diagnostics) {
            std::cerr << "assume verify diag: [" << d.code << "] " << d.message << "\n";
        }
    }
    CHECK(vres.ok);

    // At O0, verify two separate llvm.assume(i1 ...) intrinsics are emitted from conjunction splitting
    CodegenOptions opts_o0;
    opts_o0.opt_level = OptLevel::O0;
    const auto ir_o0 = TelosLlvmBackend::emit_ir(*vres.verified, opts_o0);
    CHECK(ir_o0.ok);
    const auto first_assume = ir_o0.llvm_ir.find("call void @llvm.assume(i1");
    CHECK(first_assume != std::string::npos);
    const auto second_assume = ir_o0.llvm_ir.find("call void @llvm.assume(i1", first_assume + 1);
    CHECK(second_assume != std::string::npos);

    // At O3, verify LLVM's optimizer completely deletes BOTH unreachable dead branches!
    CodegenOptions opts_o3;
    opts_o3.opt_level = OptLevel::O3;
    const auto ir_o3 = TelosLlvmBackend::emit_ir(*vres.verified, opts_o3);
    CHECK(ir_o3.ok);
    CHECK(ir_o3.llvm_ir.find("999999") == std::string::npos);
    CHECK(ir_o3.llvm_ir.find("888888") == std::string::npos);

    const auto jit_res = TelosLlvmBackend::run_jit(*vres.verified, "main", opts_o3);
    CHECK(jit_res.ok);
    CHECK(jit_res.exit_value == 42);

    std::cout << "[PASS] test_codegen_requires_llvm_assume_dce\n";
}

void test_arena_codecs_borrow_z3_and_jit() {
    // 1. Codec round-trip (S-expr, JSON, Lite3)
    const std::string sexpr = R"(
(module "m_arena_e2e"
  (ir_version 7)
  (fn "fn:bump_scratch" (name "bump_scratch")
    (params (a (mut_ref arena)))
    (ret i64)
    (effects read_mem write_mem)
    (body
      (match (arena_alloc a u8 (i64 128) (align 64))
        (arm "Ok" s
          (slice_store_u64_le s (i64 120) (u64 1337))
          (ret (cast i64 (slice_load_u64_le (var s) (i64 120)))))
        (arm "Err" e
          (ret (cast i64 (var e)))))))
  (fn "fn:main" (name "main")
    (params)
    (ret i64)
    (effects alloc read_mem write_mem)
    (body
      (let r (result arena i32) (arena_create (i64 4096) (align 64)))
      (match (var r)
        (arm "Ok" a
          (let v1 i64 (call "fn:bump_scratch" (borrow_mut a)))
          (let u1 i64 (arena_used (var a)))
          (arena_reset a)
          (let u2 i64 (arena_used (var a)))
          (let v2 i64 (call "fn:bump_scratch" (borrow_mut a)))
          (let cap i64 (arena_cap (var a)))
          (if (and (eq (var u2) (i64 0)) (and (gte (var u1) (i64 128)) (eq (var cap) (i64 4096))))
            (then (ret (add (var v1) (var v2))))
            (else (ret (i64 -99)))))
        (arm "Err" e
          (ret (cast i64 (var e))))))))
)";
    const auto dec = decode_sexpr(sexpr);
    if (!dec.ok) {
        for (const auto& d : dec.diagnostics) {
            std::cerr << "arena decode diag: [" << d.code << "] " << d.message << "\n";
        }
    }
    CHECK(dec.ok);
    CHECK(uses_v7_features(dec.value));

    const auto dec2 = decode_sexpr(encode_sexpr(dec.value));
    CHECK(dec2.ok && dec2.value == dec.value);

    const auto dec_json = decode_json(encode_json(dec.value));
    CHECK(dec_json.ok && dec_json.value == dec.value);

    const auto enc_l3 = encode_lite3(dec.value);
    CHECK(enc_l3.ok);
    const auto dec_l3 = decode_lite3(enc_l3.value);
    CHECK(dec_l3.ok && dec_l3.value == dec.value);

    // 2. Full verification (Z3 bounds proved on arena_alloc slice + zero Alloc effect in bump_scratch!)
    const auto vres = TelosVerifier::verify(dec.value);
    if (!vres.ok) {
        for (const auto& d : vres.diagnostics) {
            std::cerr << "arena verify diag: [" << d.code << "] " << d.message << "\n";
        }
    }
    CHECK(vres.ok);

    // 3. JIT execution at O0 & O3 + LLVM IR check (bump_scratch has ZERO malloc!)
    CodegenOptions opts_o0;
    opts_o0.opt_level = OptLevel::O0;
    const auto ir_o0 = TelosLlvmBackend::emit_ir(*vres.verified, opts_o0);
    CHECK(ir_o0.ok);
    CHECK(ir_o0.llvm_ir.find("%telos.arena = type { ptr, i64, i64 }") != std::string::npos);

    const auto jit_o0 = TelosLlvmBackend::run_jit(*vres.verified, "main", opts_o0);
    if (!jit_o0.ok) std::cerr << "arena jit o0 err: " << jit_o0.error << "\n";
    CHECK(jit_o0.ok);
    CHECK(jit_o0.exit_value == 2674);

    CodegenOptions opts_o3;
    opts_o3.opt_level = OptLevel::O3;
    const auto jit_o3 = TelosLlvmBackend::run_jit(*vres.verified, "main", opts_o3);
    CHECK(jit_o3.ok);
    CHECK(jit_o3.exit_value == 2674);

    // 4. Negative borrow test: arena_reset while borrowed slice is live -> ArenaResetWhileBorrowed
    {
        const auto bad_reset = decode_sexpr(R"(
(module "m_arena_bad_reset"
  (ir_version 7)
  (fn "fn:bad" (name "bad") (export_c true)
    (params (a (mut_ref arena)))
    (ret i64)
    (effects read_mem write_mem)
    (body
      (match (arena_alloc a u8 (i64 32))
        (arm "Ok" s
          (arena_reset a)
          (ret (slice_len (var s))))
        (arm "Err" e
          (ret (cast i64 (var e))))))))
)");
        CHECK(bad_reset.ok);
        CHECK(TelosTypeChecker().check(bad_reset.value).ok);
        const auto bc = TelosBorrowChecker().check(bad_reset.value);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "ArenaResetWhileBorrowed"));
    }

    // 5. Negative borrow test: returning slice from arena_alloc -> EscapingStackBorrow
    {
        const auto bad_escape = decode_sexpr(R"(
(module "m_arena_escape"
  (ir_version 7)
  (fn "fn:esc" (name "esc")
    (params (a (mut_ref arena)))
    (ret (mut_slice u8))
    (effects read_mem write_mem)
    (body
      (match (arena_alloc a u8 (i64 32))
        (arm "Ok" s
          (ret (var s)))
        (arm "Err" e
          (ret (buf_as_mut_slice a)))))))
)");
        CHECK(bad_escape.ok);
        const auto bc = TelosBorrowChecker().check(bad_escape.value);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "EscapingStackBorrow"));
    }

    // 6. Negative Z3 test: out-of-bounds read on arena_alloc slice rejected!
    {
        const auto bad_oob = decode_sexpr(R"(
(module "m_arena_oob"
  (ir_version 7)
  (fn "fn:oob" (name "oob") (export_c true)
    (params (a (mut_ref arena)))
    (ret u32)
    (effects read_mem write_mem)
    (body
      (match (arena_alloc a u8 (i64 8))
        (arm "Ok" s
          (ret (slice_load_u32_le (var s) (i64 5))))
        (arm "Err" e
          (ret (u32 0)))))))
)");
        CHECK(bad_oob.ok);
        const auto v_oob = TelosVerifier::verify(bad_oob.value);
        CHECK(!v_oob.ok);
    }

    std::cout << "[PASS] test_arena_codecs_borrow_z3_and_jit\n";
}

}  // namespace

int main() {
    test_ir_v7_roundtrip_codecs();
    test_typecheck_and_borrow_m8a();
    test_z3_static_stack_buf_proofs();
    test_codegen_aligned_struct_and_c11_header();
    test_codegen_aligned_buf_alloc();
    test_codegen_stack_buf_zero_malloc();
    test_codegen_requires_llvm_assume_dce();
    test_arena_codecs_borrow_z3_and_jit();
    std::cout << "ALL test_telos_memory checks passed!\n";
    return 0;
}
