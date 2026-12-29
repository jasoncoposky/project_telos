#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/Error.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>
#include <llvm-c/Transforms/PassBuilder.h>
#include <z3.h>

static int32_t g_argc = 0;
static char** g_argv = NULL;
static int g_llvm_initialized = 0;

static char* dup_cstr(const void* ptr, int64_t len) {
    if (len < 0 || (len > 0 && ptr == NULL)) return NULL;
    char* s = (char*)malloc((size_t)len + 1u);
    if (s == NULL) return NULL;
    if (len > 0) memcpy(s, ptr, (size_t)len);
    s[len] = '\0';
    return s;
}

static char* dup_path_cstr(const void* ptr, int64_t len) {
    if (ptr == NULL || len <= 0) return NULL;
    if (memchr(ptr, '\0', (size_t)len) != NULL) return NULL;
    return dup_cstr(ptr, len);
}

static void copy_err_msg(void* err_ptr, int64_t err_cap, const char* msg) {
    if (err_ptr == NULL || err_cap <= 0) return;
    char* dst = (char*)err_ptr;
    if (msg == NULL) {
        dst[0] = '\0';
        return;
    }
    size_t n = strlen(msg);
    size_t max_copy = (size_t)err_cap - 1u;
    if (n > max_copy) n = max_copy;
    if (n > 0) memcpy(dst, msg, n);
    dst[n] = '\0';
}

static int dup2_retry(int oldfd, int newfd) {
    int r;
    do {
        r = dup2(oldfd, newfd);
    } while (r < 0 && errno == EINTR);
    return r;
}

static int32_t run_exec(const char* prog, char* const argv[]) {
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        int devnull = open("/dev/null", O_RDONLY);
        if (devnull < 0) _exit(126);
        if (dup2_retry(devnull, STDIN_FILENO) < 0) _exit(126);
        if (devnull != STDIN_FILENO) (void)close(devnull);
        if (dup2_retry(STDERR_FILENO, STDOUT_FILENO) < 0) _exit(126);
        execvp(prog, argv);
        _exit(127);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno == EINTR) continue;
        return -2;
    }
    return (WIFEXITED(status) && WEXITSTATUS(status) == 0) ? 0 : -3;
}

static void z3_noop_error_handler(Z3_context c, Z3_error_code e) {
    (void)c;
    (void)e;
}

void telos_sh_set_argv(int32_t argc, void* argv) {
    if (argc < 0 || argv == NULL) {
        g_argc = 0;
        g_argv = NULL;
        return;
    }
    g_argc = argc;
    g_argv = (char**)argv;
}

int32_t telos_sh_argc(void) {
    return g_argc;
}

int64_t telos_sh_argv_copy(int32_t idx, void* out_ptr, int64_t out_cap) {
    if (idx < 0 || idx >= g_argc || g_argv == NULL || g_argv[idx] == NULL || out_cap < 0) return -1;
    size_t len = strlen(g_argv[idx]);
    if (out_ptr != NULL && out_cap > 0) {
        size_t to_copy = len < (size_t)out_cap ? len : (size_t)out_cap;
        if (to_copy > 0) memcpy(out_ptr, g_argv[idx], to_copy);
    }
    return (int64_t)len;
}

int64_t telos_sh_read_file(const void* path_ptr, int64_t path_len,
                           void* out_ptr, int64_t out_cap) {
    if (out_cap < 0) return -1;
    char* path = dup_path_cstr(path_ptr, path_len);
    if (path == NULL) return -1;
    FILE* f = fopen(path, "rb");
    free(path);
    if (f == NULL) return -1;
    struct stat st;
    if (fstat(fileno(f), &st) != 0 || S_ISDIR(st.st_mode)) {
        fclose(f);
        return -1;
    }
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return -1; }
    long sz = ftell(f);
    if (sz < 0 || fseek(f, 0, SEEK_SET) != 0) { fclose(f); return -1; }
    if (out_cap == 0) { fclose(f); return (int64_t)sz; }
    if (out_ptr == NULL) { fclose(f); return -1; }
    size_t to_read = (size_t)sz < (size_t)out_cap ? (size_t)sz : (size_t)out_cap;
    size_t nread = to_read > 0 ? fread(out_ptr, 1, to_read, f) : 0;
    int ferr = ferror(f);
    fclose(f);
    return ferr ? -1 : (int64_t)nread;
}

int32_t telos_sh_write_file(const void* path_ptr, int64_t path_len,
                            const void* data_ptr, int64_t data_len) {
    if (data_len < 0) return -1;
    if (data_len > 0 && data_ptr == NULL) return -1;
    char* path = dup_path_cstr(path_ptr, path_len);
    if (path == NULL) return -1;
    FILE* f = fopen(path, "wb");
    free(path);
    if (f == NULL) return -1;
    if (data_len > 0 && fwrite(data_ptr, 1, (size_t)data_len, f) != (size_t)data_len) {
        fclose(f);
        return -1;
    }
    return fclose(f) == 0 ? 0 : -1;
}

void telos_sh_stdout_write(const void* ptr, int64_t len) {
    if (ptr != NULL && len > 0) (void)fwrite(ptr, 1, (size_t)len, stdout);
    fflush(stdout);
}

void telos_sh_stderr_write(const void* ptr, int64_t len) {
    if (ptr != NULL && len > 0) (void)fwrite(ptr, 1, (size_t)len, stderr);
    fflush(stderr);
}

int64_t telos_sh_read_stdin_chunk(void* out_ptr, int64_t out_cap) {
    if (out_ptr == NULL || out_cap <= 0) return -1;
    for (;;) {
        errno = 0;
        size_t n = fread(out_ptr, 1u, (size_t)out_cap, stdin);
        if (n > 0u) {
            if (ferror(stdin) && errno == EINTR) clearerr(stdin);
            return (int64_t)n;
        }
        if (feof(stdin)) return 0;
        if (ferror(stdin)) {
            if (errno == EINTR) {
                clearerr(stdin);
                continue;
            }
            return -1;
        }
        return 0;
    }
}

/* Status codes written to *status_out:
 *   0 = complete '\n'-terminated line (no '\r' stripped in this chunk)
 *   1 = chunk filled out_cap bytes (more bytes of same line remain)
 *   2 = clean EOF with 0 bytes read
 *   3 = EOF after len > 0 bytes without trailing '\n'
 *   4 = complete '\r\n'-terminated line (trailing '\r' already stripped)
 *  -1 = invalid arguments or read error (function returns -1) */
int64_t telos_sh_read_line_stdin(void* out_ptr, int64_t out_cap, int32_t* status_out) {
    if (out_ptr == NULL || out_cap <= 0 || status_out == NULL) {
        if (status_out != NULL) *status_out = -1;
        return -1;
    }
    uint8_t* dst = (uint8_t*)out_ptr;
    int64_t len = 0;
    while (len < out_cap) {
        errno = 0;
        int ch = fgetc(stdin);
        if (ch == EOF) {
            if (ferror(stdin)) {
                if (errno == EINTR) {
                    clearerr(stdin);
                    continue;
                }
                *status_out = -1;
                return -1;
            }
            if (len == 0) {
                *status_out = 2;
                return 0;
            }
            *status_out = 3;
            return len;
        }
        if (ch == '\n') {
            if (len > 0 && dst[len - 1] == '\r') {
                len--;
                *status_out = 4;
            } else {
                *status_out = 0;
            }
            return len;
        }
        dst[len++] = (uint8_t)ch;
    }
    *status_out = 1;
    return len;
}

int32_t telos_sh_z3_check_smt2(const void* smt_ptr, int64_t smt_len,
                               int32_t timeout_ms, void* model_ptr,
                               int64_t model_cap, int64_t* model_len_out) {
    if (model_len_out != NULL) *model_len_out = 0;
    char* smt_str = dup_cstr(smt_ptr, smt_len);
    if (smt_str == NULL) return -1;
    Z3_config cfg = Z3_mk_config();
    if (timeout_ms > 0) {
        char tbuf[32];
        snprintf(tbuf, sizeof(tbuf), "%d", timeout_ms);
        Z3_set_param_value(cfg, "timeout", tbuf);
    }
    Z3_context ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, z3_noop_error_handler);
    Z3_solver solver = Z3_mk_solver(ctx);
    Z3_solver_inc_ref(ctx, solver);
    Z3_solver_from_string(ctx, solver, smt_str);
    free(smt_str);
    int32_t rc = -2;
    if (Z3_get_error_code(ctx) == Z3_OK) {
        Z3_lbool res = Z3_solver_check(ctx, solver);
        if (Z3_get_error_code(ctx) != Z3_OK) {
            rc = -3;
        } else if (res == Z3_L_FALSE) {
            rc = 0;
        } else if (res == Z3_L_TRUE) {
            rc = 1;
            Z3_model m = Z3_solver_get_model(ctx, solver);
            if (m != NULL) {
                Z3_model_inc_ref(ctx, m);
                Z3_string ms = Z3_model_to_string(ctx, m);
                if (ms != NULL && model_ptr != NULL && model_cap > 0) {
                    size_t mlen = strlen(ms);
                    size_t to_copy = mlen < (size_t)model_cap ? mlen : (size_t)model_cap;
                    if (to_copy > 0) memcpy(model_ptr, ms, to_copy);
                    if (model_len_out != NULL) *model_len_out = (int64_t)to_copy;
                }
                Z3_model_dec_ref(ctx, m);
            }
        } else {
            rc = 2;
        }
    }
    Z3_solver_dec_ref(ctx, solver);
    Z3_del_context(ctx);
    return rc;
}

int32_t telos_sh_llvm_emit_object_ex(const void* ll_ptr, int64_t ll_len,
                                     int32_t opt_level,
                                     const void* cpu_ptr, int64_t cpu_len,
                                     const void* out_path_ptr, int64_t out_path_len,
                                     void* err_ptr, int64_t err_cap) {
    copy_err_msg(err_ptr, err_cap, "");
    if (ll_ptr == NULL || ll_len <= 0 || out_path_ptr == NULL || out_path_len <= 0) {
        copy_err_msg(err_ptr, err_cap, "invalid arguments to telos_sh_llvm_emit_object_ex");
        return -1;
    }
    if (!g_llvm_initialized) {
        LLVMInitializeNativeTarget();
        LLVMInitializeNativeAsmPrinter();
        LLVMInitializeNativeAsmParser();
        g_llvm_initialized = 1;
    }
    char* out_path = dup_path_cstr(out_path_ptr, out_path_len);
    if (out_path == NULL) {
        copy_err_msg(err_ptr, err_cap, "invalid output path");
        return -1;
    }

    LLVMContextRef ctx = LLVMContextCreate();
    LLVMModuleRef mod = NULL;
    char* triple = NULL;
    LLVMTargetMachineRef tm = NULL;
    char* msg = NULL;
    char* host_cpu = NULL;
    char* host_features = NULL;
    char* cpu_dup = NULL;
    int32_t rc = 0;

    LLVMMemoryBufferRef mb = LLVMCreateMemoryBufferWithMemoryRangeCopy(
        (const char*)ll_ptr, (size_t)ll_len, "telos_mod");
    if (LLVMParseIRInContext(ctx, mb, &mod, &msg) != 0) {
        copy_err_msg(err_ptr, err_cap, msg ? msg : "LLVM IR parse failed");
        rc = -2;
        goto cleanup;
    }
    if (LLVMVerifyModule(mod, LLVMReturnStatusAction, &msg) != 0) {
        copy_err_msg(err_ptr, err_cap, msg ? msg : "LLVM module verify failed");
        rc = -3;
        goto cleanup;
    }
    if (msg) { LLVMDisposeMessage(msg); msg = NULL; }

    triple = LLVMGetDefaultTargetTriple();
    LLVMTargetRef target = NULL;
    if (LLVMGetTargetFromTriple(triple, &target, &msg) != 0) {
        copy_err_msg(err_ptr, err_cap, msg ? msg : "LLVM target lookup failed");
        rc = -4;
        goto cleanup;
    }

    const char* pass_str = "default<O2>";
    LLVMCodeGenOptLevel cg_opt = LLVMCodeGenLevelDefault;
    if (opt_level <= 0) { pass_str = "default<O0>"; cg_opt = LLVMCodeGenLevelNone; }
    else if (opt_level == 1) { pass_str = "default<O1>"; cg_opt = LLVMCodeGenLevelLess; }
    else if (opt_level >= 3) { pass_str = "default<O3>"; cg_opt = LLVMCodeGenLevelAggressive; }

    const char* cpu_str = "generic";
    const char* feat_str = "";
    if (cpu_ptr != NULL && cpu_len > 0) {
        if (cpu_len == 7 && memcmp(cpu_ptr, "generic", 7) == 0) {
            cpu_str = "generic";
            feat_str = "";
        } else if (cpu_len == 6 && memcmp(cpu_ptr, "native", 6) == 0) {
            host_cpu = LLVMGetHostCPUName();
            host_features = LLVMGetHostCPUFeatures();
            cpu_str = (host_cpu != NULL && host_cpu[0] != '\0') ? host_cpu : "generic";
            feat_str = (host_features != NULL) ? host_features : "";
        } else {
            cpu_dup = dup_cstr(cpu_ptr, cpu_len);
            if (cpu_dup == NULL) {
                copy_err_msg(err_ptr, err_cap, "out of memory copying cpu name");
                rc = -1;
                goto cleanup;
            }
            cpu_str = cpu_dup;
            feat_str = "";
        }
    }

    tm = LLVMCreateTargetMachine(
        target, triple, cpu_str, feat_str, cg_opt, LLVMRelocPIC, LLVMCodeModelDefault);
    if (tm == NULL) {
        copy_err_msg(err_ptr, err_cap, "LLVMCreateTargetMachine failed");
        rc = -5;
        goto cleanup;
    }
    const char* cur_triple = LLVMGetTarget(mod);
    if (cur_triple == NULL || cur_triple[0] == '\0') LLVMSetTarget(mod, triple);
    const char* cur_dl = LLVMGetDataLayoutStr(mod);
    if (cur_dl == NULL || cur_dl[0] == '\0') {
        LLVMTargetDataRef dl = LLVMCreateTargetDataLayout(tm);
        LLVMSetModuleDataLayout(mod, dl);
        LLVMDisposeTargetData(dl);
    }

    LLVMPassBuilderOptionsRef pb_opts = LLVMCreatePassBuilderOptions();
    LLVMErrorRef perr = LLVMRunPasses(mod, pass_str, tm, pb_opts);
    LLVMDisposePassBuilderOptions(pb_opts);
    if (perr != LLVMErrorSuccess) {
        char* emsg = LLVMGetErrorMessage(perr);
        copy_err_msg(err_ptr, err_cap, emsg ? emsg : "LLVMRunPasses failed");
        if (emsg) LLVMDisposeErrorMessage(emsg);
        rc = -6;
    } else if (LLVMTargetMachineEmitToFile(tm, mod, out_path, LLVMObjectFile, &msg) != 0) {
        copy_err_msg(err_ptr, err_cap, msg ? msg : "LLVMTargetMachineEmitToFile failed");
        rc = -7;
    }

cleanup:
    if (msg) LLVMDisposeMessage(msg);
    if (tm) LLVMDisposeTargetMachine(tm);
    if (triple) LLVMDisposeMessage(triple);
    if (host_cpu) LLVMDisposeMessage(host_cpu);
    if (host_features) LLVMDisposeMessage(host_features);
    free(cpu_dup);
    if (mod) LLVMDisposeModule(mod);
    LLVMContextDispose(ctx);
    free(out_path);
    return rc;
}

int32_t telos_sh_llvm_emit_object(const void* ll_ptr, int64_t ll_len,
                                  int32_t opt_level,
                                  const void* out_path_ptr, int64_t out_path_len,
                                  void* err_ptr, int64_t err_cap) {
    return telos_sh_llvm_emit_object_ex(
        ll_ptr, ll_len, opt_level, "generic", 7, out_path_ptr, out_path_len, err_ptr, err_cap);
}

int32_t telos_sh_run_exe(const void* path_ptr, int64_t path_len) {
    char* path = dup_path_cstr(path_ptr, path_len);
    if (path == NULL) return -1;
    char* argv[2] = { path, NULL };
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) {
        free(path);
        return -1;
    }
    if (pid == 0) {
        execv(path, argv);
        _exit(127);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno == EINTR) continue;
        free(path);
        return -1;
    }
    free(path);
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    if (WIFSIGNALED(status)) return 128 + WTERMSIG(status);
    return -1;
}

int32_t telos_sh_run_exe_capture(const void* path_ptr, int64_t path_len,
                                 const void* out_path_ptr, int64_t out_path_len) {
    char* path = dup_path_cstr(path_ptr, path_len);
    char* out_path = dup_path_cstr(out_path_ptr, out_path_len);
    if (path == NULL || out_path == NULL) {
        free(path);
        free(out_path);
        return -1;
    }
    char* argv[2] = { path, NULL };
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) {
        free(path);
        free(out_path);
        return -1;
    }
    if (pid == 0) {
        int devnull = open("/dev/null", O_RDONLY);
        if (devnull < 0) _exit(126);
        if (dup2_retry(devnull, STDIN_FILENO) < 0) _exit(126);
        if (devnull != STDIN_FILENO) (void)close(devnull);
        int outfd = open(out_path, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0600);
        if (outfd < 0) _exit(126);
        if (dup2_retry(outfd, STDOUT_FILENO) < 0) _exit(126);
        if (dup2_retry(outfd, STDERR_FILENO) < 0) _exit(126);
        if (outfd != STDOUT_FILENO && outfd != STDERR_FILENO) {
            (void)close(outfd);
        }
        execv(path, argv);
        _exit(127);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno == EINTR) continue;
        free(path);
        free(out_path);
        return -1;
    }
    free(path);
    free(out_path);
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    if (WIFSIGNALED(status)) return 128 + WTERMSIG(status);
    return -1;
}

int32_t telos_sh_unlink(const void* path_ptr, int64_t path_len) {
    char* path = dup_path_cstr(path_ptr, path_len);
    if (path == NULL) return -1;
    int r = unlink(path);
    int saved_errno = errno;
    free(path);
    if (r == 0 || saved_errno == ENOENT) return 0;
    return -1;
}

int64_t telos_sh_getpid(void) {
    return (int64_t)getpid();
}

static int32_t mkdir_single(const char* dir) {
    if (mkdir(dir, 0755) == 0) return 0;
    struct stat st;
    if (stat(dir, &st) == 0 && S_ISDIR(st.st_mode)) return 0;
    return -1;
}

int32_t telos_sh_mkdir_p(const void* path_ptr, int64_t path_len) {
    char* buf = dup_path_cstr(path_ptr, path_len);
    if (buf == NULL) return -1;
    size_t len = (size_t)path_len;
    while (len > 1u && buf[len - 1u] == '/') {
        buf[--len] = '\0';
    }
    if (len == 1u && buf[0] == '/') {
        struct stat st;
        int32_t rc = (stat("/", &st) == 0 && S_ISDIR(st.st_mode)) ? 0 : -1;
        free(buf);
        return rc;
    }
    for (size_t i = 1u; i < len; ++i) {
        if (buf[i] == '/') {
            if (buf[i - 1u] == '/') continue;
            buf[i] = '\0';
            if (mkdir_single(buf) != 0) {
                free(buf);
                return -1;
            }
            buf[i] = '/';
        }
    }
    int32_t rc = mkdir_single(buf);
    free(buf);
    return rc;
}

int32_t telos_sh_rename(const void* old_ptr, int64_t old_len,
                        const void* new_ptr, int64_t new_len) {
    char* old_p = dup_path_cstr(old_ptr, old_len);
    char* new_p = dup_path_cstr(new_ptr, new_len);
    if (old_p == NULL || new_p == NULL) {
        free(old_p);
        free(new_p);
        return -1;
    }
    int r = rename(old_p, new_p);
    free(old_p);
    free(new_p);
    return r == 0 ? 0 : -1;
}

int32_t telos_sh_append_file(const void* path_ptr, int64_t path_len,
                             const void* data_ptr, int64_t data_len) {
    if (data_len < 0) return -1;
    if (data_len > 0 && data_ptr == NULL) return -1;
    char* path = dup_path_cstr(path_ptr, path_len);
    if (path == NULL) return -1;
    int fd = open(path, O_WRONLY | O_CREAT | O_APPEND, 0644);
    free(path);
    if (fd < 0) return -1;
    const uint8_t* p = (const uint8_t*)data_ptr;
    size_t rem = (size_t)data_len;
    while (rem > 0u) {
        ssize_t w = write(fd, p, rem);
        if (w < 0) {
            if (errno == EINTR) continue;
            (void)close(fd);
            return -1;
        }
        if (w == 0) {
            (void)close(fd);
            return -1;
        }
        p += (size_t)w;
        rem -= (size_t)w;
    }
    int sync_rc = 0;
    while (fsync(fd) < 0) {
        if (errno == EINTR) continue;
        if (errno != EINVAL && errno != EROFS) sync_rc = -1;
        break;
    }
    int close_rc = close(fd);
    return (sync_rc == 0 && close_rc == 0) ? 0 : -1;
}

int32_t telos_sh_file_exists(const void* path_ptr, int64_t path_len) {
    char* path = dup_path_cstr(path_ptr, path_len);
    if (path == NULL) return 0;
    struct stat st;
    int32_t exists = (stat(path, &st) == 0 && S_ISREG(st.st_mode) && access(path, R_OK) == 0) ? 1 : 0;
    free(path);
    return exists;
}

int32_t telos_sh_link_archive(const void* obj_path_ptr, int64_t obj_path_len,
                              const void* out_a_ptr, int64_t out_a_len) {
    char* obj_path = dup_path_cstr(obj_path_ptr, obj_path_len);
    char* out_a = dup_path_cstr(out_a_ptr, out_a_len);
    if (obj_path == NULL || out_a == NULL) { free(obj_path); free(out_a); return -1; }
    char* argv[5] = { "ar", "rcs", out_a, obj_path, NULL };
    int32_t rc = run_exec("ar", argv);
    free(obj_path);
    free(out_a);
    return rc;
}

/* Convention: args_buf_ptr[0..args_buf_len) contains NUL-delimited arguments
 * passed to `cc` AFTER argv[0] = "cc" (e.g. "foo.o\0-o\0foo\0"). Zero shell
 * interpolation; executes `cc` directly via fork() + execvp() + waitpid(). */
int32_t telos_sh_link_exe(const void* args_buf_ptr, int64_t args_buf_len) {
    if (args_buf_ptr == NULL || args_buf_len <= 0) return -1;
    char* buf = dup_cstr(args_buf_ptr, args_buf_len);
    if (buf == NULL) return -1;
    size_t count = 0;
    for (int64_t pos = 0; pos < args_buf_len; ) {
        while (pos < args_buf_len && buf[pos] != '\0') pos++;
        count++;
        pos++;
    }
    char** argv = (char**)malloc((count + 2u) * sizeof(char*));
    if (argv == NULL) { free(buf); return -1; }
    argv[0] = "cc";
    size_t idx = 1;
    for (int64_t pos = 0; pos < args_buf_len; ) {
        argv[idx++] = &buf[pos];
        while (pos < args_buf_len && buf[pos] != '\0') pos++;
        pos++;
    }
    argv[idx] = NULL;
    int32_t rc = run_exec("cc", argv);
    free(argv);
    free(buf);
    return rc;
}
