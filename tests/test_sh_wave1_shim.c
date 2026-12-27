#define _POSIX_C_SOURCE 200809L

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

/* Extern C11 host shim interface (self/shim/telos_host_shim.c) */
extern void telos_sh_set_argv(int32_t argc, void* argv);
extern int32_t telos_sh_argc(void);
extern int64_t telos_sh_argv_copy(int32_t idx, void* out_ptr, int64_t out_cap);
extern int64_t telos_sh_read_file(const void* path_ptr, int64_t path_len,
                                  void* out_ptr, int64_t out_cap);
extern int32_t telos_sh_write_file(const void* path_ptr, int64_t path_len,
                                   const void* data_ptr, int64_t data_len);
extern void telos_sh_stdout_write(const void* ptr, int64_t len);
extern void telos_sh_stderr_write(const void* ptr, int64_t len);
extern int32_t telos_sh_z3_check_smt2(const void* smt_ptr, int64_t smt_len,
                                      int32_t timeout_ms, void* model_ptr,
                                      int64_t model_cap, int64_t* model_len_out);
extern int32_t telos_sh_llvm_emit_object(const void* ll_ptr, int64_t ll_len,
                                         int32_t opt_level,
                                         const void* out_path_ptr, int64_t out_path_len,
                                         void* err_ptr, int64_t err_cap);
extern int32_t telos_sh_link_archive(const void* obj_path_ptr, int64_t obj_path_len,
                                     const void* out_a_ptr, int64_t out_a_len);
extern int32_t telos_sh_link_exe(const void* args_buf_ptr, int64_t args_buf_len);

static void test_argv(void) {
    char* fake_argv[3] = { "telos_self", "verify", "--dir=/tmp" };
    telos_sh_set_argv(3, (void*)fake_argv);
    assert(telos_sh_argc() == 3);

    /* Probe length with cap == 0 */
    assert(telos_sh_argv_copy(0, NULL, 0) == 10);
    assert(telos_sh_argv_copy(1, NULL, 0) == 6);
    assert(telos_sh_argv_copy(2, NULL, 0) == 10);

    /* Copy full argument */
    char buf[32];
    memset(buf, 0, sizeof(buf));
    int64_t n = telos_sh_argv_copy(1, buf, (int64_t)sizeof(buf));
    assert(n == 6);
    assert(memcmp(buf, "verify", 6) == 0);

    /* Truncated copy returns full length, copies out_cap bytes */
    memset(buf, 0, sizeof(buf));
    n = telos_sh_argv_copy(2, buf, 5);
    assert(n == 10);
    assert(memcmp(buf, "--dir", 5) == 0);
    assert(buf[5] == '\0');

    /* Out-of-bounds indices */
    assert(telos_sh_argv_copy(-1, buf, (int64_t)sizeof(buf)) == -1);
    assert(telos_sh_argv_copy(3, buf, (int64_t)sizeof(buf)) == -1);
}

static void test_file_io(void) {
    const char* path = "/tmp/telos_sh_shim_io_test.bin";
    const char payload[] = "hello\0telos_sh\x01\x7f\xff";
    const int64_t payload_len = (int64_t)(sizeof(payload) - 1);

    int32_t wrc = telos_sh_write_file(path, (int64_t)strlen(path), payload, payload_len);
    assert(wrc == 0);

    /* Probe size */
    int64_t sz = telos_sh_read_file(path, (int64_t)strlen(path), NULL, 0);
    assert(sz == payload_len);

    /* Read round-trip */
    char rbuf[64];
    memset(rbuf, 0, sizeof(rbuf));
    int64_t nread = telos_sh_read_file(path, (int64_t)strlen(path), rbuf, (int64_t)sizeof(rbuf));
    assert(nread == payload_len);
    assert(memcmp(rbuf, payload, (size_t)payload_len) == 0);

    /* Missing file returns < 0 */
    const char* missing = "/tmp/telos_sh_shim_does_not_exist_987654321.bin";
    assert(telos_sh_read_file(missing, (int64_t)strlen(missing), NULL, 0) < 0);

    unlink(path);
}

static void test_stdio_helpers(void) {
    const char* msg = "[test_sh_wave1_shim] stdio ok\n";
    telos_sh_stdout_write(msg, (int64_t)strlen(msg));
    telos_sh_stderr_write("", 0);
}

static void test_z3(void) {
    char model[4096];
    int64_t mlen = -1;

    /* UNSAT -> 0 */
    const char* unsat_smt =
        "(declare-const x (_ BitVec 32))\n"
        "(assert (and (= x #x00000001) (= x #x00000002)))\n";
    int32_t rc = telos_sh_z3_check_smt2(
        unsat_smt, (int64_t)strlen(unsat_smt), 2000, model, (int64_t)sizeof(model), &mlen);
    assert(rc == 0);

    /* SAT -> 1 with non-empty model */
    memset(model, 0, sizeof(model));
    mlen = 0;
    const char* sat_smt =
        "(declare-const x (_ BitVec 32))\n"
        "(assert (= x #x0000002a))\n";
    rc = telos_sh_z3_check_smt2(
        sat_smt, (int64_t)strlen(sat_smt), 2000, model, (int64_t)sizeof(model), &mlen);
    assert(rc == 1);
    assert(mlen > 0);

    /* Malformed SMT2 -> < 0 without aborting */
    mlen = -1;
    const char* bad_smt = "(assert (undeclared_fn_xyz 1 2)";
    rc = telos_sh_z3_check_smt2(
        bad_smt, (int64_t)strlen(bad_smt), 2000, model, (int64_t)sizeof(model), &mlen);
    assert(rc < 0);
}

static void test_llvm_and_link(void) {
    const char* obj_path = "/tmp/telos_sh_shim_test.o";
    const char* lib_path = "/tmp/telos_sh_shim_test.a";
    const char* exe_path = "/tmp/telos_sh_shim_test_exe";
    unlink(obj_path);
    unlink(lib_path);
    unlink(exe_path);

    char err_buf[1024];
    memset(err_buf, 0, sizeof(err_buf));

    /* Valid LLVM 18 IR returning exit code 42 from main() */
    const char* valid_ll =
        "define i32 @main() {\n"
        "entry:\n"
        "  ret i32 42\n"
        "}\n";
    int32_t rc = telos_sh_llvm_emit_object(
        valid_ll, (int64_t)strlen(valid_ll), 2,
        obj_path, (int64_t)strlen(obj_path),
        err_buf, (int64_t)sizeof(err_buf));
    if (rc != 0) {
        fprintf(stderr, "llvm_emit_object failed (%d): %s\n", rc, err_buf);
    }
    assert(rc == 0);

    struct stat st;
    assert(stat(obj_path, &st) == 0);
    assert(st.st_size > 128);

    /* Invalid LLVM IR -> < 0 with error message populated */
    memset(err_buf, 0, sizeof(err_buf));
    const char* invalid_ll = "define i32 @broken() { not_an_instruction }\n";
    rc = telos_sh_llvm_emit_object(
        invalid_ll, (int64_t)strlen(invalid_ll), 0,
        obj_path, (int64_t)strlen(obj_path),
        err_buf, (int64_t)sizeof(err_buf));
    assert(rc < 0);
    assert(err_buf[0] != '\0');

    /* Archive (.a) via ar rcs */
    rc = telos_sh_link_archive(
        obj_path, (int64_t)strlen(obj_path),
        lib_path, (int64_t)strlen(lib_path));
    assert(rc == 0);
    assert(stat(lib_path, &st) == 0);
    assert(st.st_size > 8);

    /* Executable via cc with NUL-delimited args */
    char args_buf[256];
    int64_t pos = 0;
    size_t l1 = strlen(obj_path);
    memcpy(args_buf + pos, obj_path, l1);
    pos += (int64_t)l1;
    args_buf[pos++] = '\0';

    memcpy(args_buf + pos, "-o", 2);
    pos += 2;
    args_buf[pos++] = '\0';

    size_t l3 = strlen(exe_path);
    memcpy(args_buf + pos, exe_path, l3);
    pos += (int64_t)l3;
    args_buf[pos++] = '\0';

    rc = telos_sh_link_exe(args_buf, pos);
    assert(rc == 0);
    assert(stat(exe_path, &st) == 0);

    /* Run linked executable and check exit status == 42 */
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        char* run_argv[2] = { (char*)exe_path, NULL };
        execv(exe_path, run_argv);
        _exit(127);
    }
    int wstatus = 0;
    assert(waitpid(pid, &wstatus, 0) == pid);
    assert(WIFEXITED(wstatus));
    assert(WEXITSTATUS(wstatus) == 42);

    unlink(obj_path);
    unlink(lib_path);
    unlink(exe_path);
}

int main(void) {
    test_argv();
    test_file_io();
    test_stdio_helpers();
    test_z3();
    test_llvm_and_link();
    printf("[test_sh_wave1_shim] ALL PASSED\n");
    return 0;
}
