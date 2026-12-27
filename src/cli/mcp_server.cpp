#include "mcp_server.hpp"

#include "telos/codec.hpp"
#include "telos/graph_lower.hpp"
#include "telos/invariant_synth.hpp"
#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/mutator.hpp"
#include "telos/refactor.hpp"
#include "telos/synth_profile.hpp"
#include "telos/verifier.hpp"
#include "telos/workspace.hpp"

#include "dendron/synth.hpp"

#include <cerrno>
#include <csignal>
#include <cstring>
#include <exception>
#include <filesystem>
#include <iostream>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <sys/stat.h>
#include <unistd.h>
#include <unordered_map>
#include <utility>

namespace telos::cli {

BoundedLineReader::BoundedLineReader(int fd, size_t max_bytes)
    : fd_(fd), max_bytes_(max_bytes) {}

LineReadStatus BoundedLineReader::read_line(std::string& out_line) {
    out_line.clear();
    bool discarding = false;

    for (;;) {
        if (pos_ >= len_) {
            const ssize_t n = read(fd_, buf_.data(), buf_.size());
            if (n > 0) {
                pos_ = 0;
                len_ = static_cast<size_t>(n);
            } else if (n == 0) {
                if (discarding) {
                    return LineReadStatus::LineTooLong;
                }
                if (!out_line.empty()) {
                    if (out_line.back() == '\r') {
                        out_line.pop_back();
                    }
                    return LineReadStatus::Ok;
                }
                return LineReadStatus::Eof;
            } else if (errno == EINTR) {
                continue;
            } else {
                return LineReadStatus::IoError;
            }
        }

        while (pos_ < len_) {
            const char c = buf_[pos_++];
            if (c == '\n') {
                if (discarding) {
                    return LineReadStatus::LineTooLong;
                }
                if (!out_line.empty() && out_line.back() == '\r') {
                    out_line.pop_back();
                }
                return LineReadStatus::Ok;
            }
            if (!discarding) {
                if (out_line.size() >= max_bytes_) {
                    out_line.clear();
                    discarding = true;
                } else {
                    out_line.push_back(c);
                }
            }
        }
    }
}

namespace {

bool send_mcp_json(const OrderedJson& msg) {
    std::string line = msg.dump(-1, ' ', false, nlohmann::json::error_handler_t::replace);
    line.push_back('\n');
    return write_all_fd(STDOUT_FILENO, line);
}

bool send_rpc_result(const Json& id, OrderedJson result) {
    OrderedJson resp = OrderedJson::object();
    resp["jsonrpc"] = "2.0";
    resp["id"] = OrderedJson::parse(id.dump());
    resp["result"] = std::move(result);
    return send_mcp_json(resp);
}

bool send_rpc_error(const Json& id, int code, const std::string& message) {
    OrderedJson resp = OrderedJson::object();
    resp["jsonrpc"] = "2.0";
    resp["id"] = id.is_null() ? OrderedJson(nullptr) : OrderedJson::parse(id.dump());
    resp["error"] = OrderedJson{{"code", code}, {"message", message}};
    return send_mcp_json(resp);
}

OrderedJson make_tool_result(const OrderedJson& payload, bool is_error) {
    OrderedJson content_item = OrderedJson::object();
    content_item["type"] = "text";
    content_item["text"] = payload.dump(-1, ' ', false, nlohmann::json::error_handler_t::replace);

    OrderedJson res = OrderedJson::object();
    res["content"] = OrderedJson::array({std::move(content_item)});
    res["isError"] = is_error;
    return res;
}

OrderedJson make_tool_error(const std::string& message) {
    OrderedJson payload = OrderedJson::object();
    payload["ok"] = false;
    payload["error"] = message;
    return make_tool_result(payload, true);
}

OrderedJson build_tools_list() {
    OrderedJson tools = OrderedJson::array();

    // 1. telos_get_schema
    tools.push_back(OrderedJson{
        {"name", "telos_get_schema"},
        {"description",
         "Return the canonical Telos IR v1/v2/v3/v4/v5 JSON Schema (telos.ir.v1) or lossless S-expression grammar specification."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {{"format",
                {{"type", "string"},
                 {"enum", OrderedJson::array({"json-schema", "sexpr-spec"})},
                 {"default", "json-schema"}}}}},
             {"additionalProperties", false},
         }},
    });

    // 2. telos_convert_format
    tools.push_back(OrderedJson{
        {"name", "telos_convert_format"},
        {"description",
         "Convert a TelosModule between S-expression, JSON, and base64-encoded Lite3 wire formats."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input", {{"type", "string"}, {"description", "S-expr, JSON, or base64 Lite3"}}},
                  {"to",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"json", "sexpr", "lite3_base64"})}}},
              }},
             {"required", OrderedJson::array({"input", "to"})},
             {"additionalProperties", false},
         }},
    });

    // 3. telos_verify
    tools.push_back(OrderedJson{
        {"name", "telos_verify"},
        {"description",
         "Type-check, borrow-check, lower to InsightGraph, run IFDS uninit/taint + IDE typestate + "
         "ConcurrencyAnalyzer (deadlock/double-lock/data-race) + Z3 SMT contracts/loops/overflow/slice-bounds + "
         "test soundness + optional zero-SpecAmbiguity mutation gate, and seal a cryptographically "
         "verifiable ExecutableBundle (telos.ir.v1)."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input", {{"type", "string"}, {"description", "TelosModule in S-expr or JSON"}}},
                  {"author", {{"type", "string"}, {"default", "mcp-agent"}}},
                  {"strict_dead_branches", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_code", {{"type", "boolean"}, {"default", true}}},
                  {"require_path_complete", {{"type", "boolean"}, {"default", false}}},
                  {"strict_overflow_all", {{"type", "boolean"}, {"default", false}}},
                  {"strict_tautological_ensures", {{"type", "boolean"}, {"default", true}}},
                  {"strict_taint", {{"type", "boolean"}, {"default", true}}},
                  {"strict_typestate", {{"type", "boolean"}, {"default", true}}},
                  {"strict_concurrency", {{"type", "boolean"}, {"default", true}}},
                  {"auto_synth_invariants", {{"type", "boolean"}, {"default", true}}},
                  {"strict_constant_time", {{"type", "boolean"}, {"default", true}}},
                  {"strict_mutual_recursion", {{"type", "boolean"}, {"default", true}}},
                  {"strict_lock_hazards", {{"type", "boolean"}, {"default", true}}},
                  {"strict_lock_blocking", {{"type", "boolean"}, {"default", false}}},
                  {"strict_lock_alloc", {{"type", "boolean"}, {"default", false}}},
                  {"strict_hot_loop_hazards", {{"type", "boolean"}, {"default", false}}},
                  {"max_stack_depth", {{"type", "integer"}, {"minimum", 0}, {"default", 0}}},
                  {"max_modref_clusters", {{"type", "integer"}, {"minimum", 0}, {"default", 0}}},
                  {"require_zero_spec_ambiguity", {{"type", "boolean"}, {"default", false}}},
                  {"max_mutants",
                   {{"type", "integer"}, {"minimum", 1}, {"maximum", 128}, {"default", 32}}},
                  {"opt_level",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"O0", "O2", "O3"})},
                    {"default", "O2"}}},
                  {"cpu", {{"type", "string"}, {"description", "Optional target CPU name"}}},
              }},
             {"required", OrderedJson::array({"input"})},
             {"additionalProperties", false},
         }},
    });

    // 4. telos_patch_and_verify
    tools.push_back(OrderedJson{
        {"name", "telos_patch_and_verify"},
        {"description",
         "Apply a speculative TelosPatch to a base TelosModule, compute SDGSlicer blast radius, "
         "and verify before returning the updated module (fails closed on regressions)."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"base", {{"type", "string"}, {"description", "Base TelosModule in S-expr or JSON"}}},
                  {"patch",
                   {{"description", "TelosPatch as a JSON object or JSON string"}}},
                  {"output_format",
                   {{"type", "string"}, {"enum", OrderedJson::array({"sexpr", "json"})}}},
                  {"strict_taint", {{"type", "boolean"}, {"default", true}}},
                  {"strict_typestate", {{"type", "boolean"}, {"default", true}}},
                  {"strict_concurrency", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_branches", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_code", {{"type", "boolean"}, {"default", true}}},
                  {"auto_synth_invariants", {{"type", "boolean"}, {"default", true}}},
              }},
             {"required", OrderedJson::array({"base", "patch"})},
             {"additionalProperties", false},
         }},
    });

    // 5. telos_run_jit
    tools.push_back(OrderedJson{
        {"name", "telos_run_jit"},
        {"description",
         "Verify a TelosModule and execute an entry function natively in-process via LLVM 18 ORC JIT "
         "with captured stdout."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input", {{"type", "string"}, {"description", "TelosModule in S-expr or JSON"}}},
                  {"fn", {{"type", "string"}, {"default", "main"}}},
                  {"opt_level",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"O0", "O2", "O3"})},
                    {"default", "O2"}}},
                  {"cpu", {{"type", "string"}, {"description", "Optional target CPU name"}}},
              }},
             {"required", OrderedJson::array({"input"})},
             {"additionalProperties", false},
         }},
    });

    // 6. telos_build_native
    tools.push_back(OrderedJson{
        {"name", "telos_build_native"},
        {"description",
         "Verify a TelosModule and compile AOT via LLVM 18 to a native executable, LLVM IR, "
         "object file, and/or C ABI header."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input", {{"type", "string"}, {"description", "TelosModule in S-expr or JSON"}}},
                  {"out_path", {{"type", "string"}}},
                  {"emit_ir_path", {{"type", "string"}}},
                  {"emit_obj_path", {{"type", "string"}}},
                  {"emit_header_path", {{"type", "string"}}},
                  {"target_triple", {{"type", "string"}}},
                  {"opt_level",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"O0", "O2", "O3"})},
                    {"default", "O2"}}},
                  {"cpu", {{"type", "string"}, {"description", "Optional target CPU name"}}},
              }},
             {"required", OrderedJson::array({"input"})},
             {"additionalProperties", false},
         }},
    });

    // 7. telos_inspect_graph
    tools.push_back(OrderedJson{
        {"name", "telos_inspect_graph"},
        {"description",
         "Lower a TelosModule to InsightGraph (CFG+DFG) and inspect nodes, edges, symbols, "
         "branches, and verification metrics."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input", {{"type", "string"}, {"description", "TelosModule in S-expr or JSON"}}},
              }},
             {"required", OrderedJson::array({"input"})},
             {"additionalProperties", false},
         }},
    });

    // 8. telos_run_tests
    tools.push_back(OrderedJson{
        {"name", "telos_run_tests"},
        {"description",
         "Verify a TelosModule (including T |= S contract soundness) and execute all declared "
         "tests natively via LLVM 18 ORC JIT with captured stdout and Z3 path-coverage reporting."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input", {{"type", "string"}, {"description", "TelosModule in S-expr or JSON"}}},
                  {"require_path_complete", {{"type", "boolean"}, {"default", false}}},
                  {"strict_overflow_all", {{"type", "boolean"}, {"default", false}}},
                  {"opt_level",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"O0", "O2", "O3"})},
                    {"default", "O2"}}},
                  {"cpu", {{"type", "string"}, {"description", "Optional target CPU name"}}},
              }},
             {"required", OrderedJson::array({"input"})},
             {"additionalProperties", false},
         }},
    });

    // 9. telos_synth_tests
    tools.push_back(OrderedJson{
        {"name", "telos_synth_tests"},
        {"description",
         "Synthesize missing Z3 CFG path-complete test cases for a verified TelosModule via "
         "LLVM 18 ORC JIT, verify the augmented module, and return updated coverage and source."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input", {{"type", "string"}, {"description", "TelosModule in S-expr or JSON"}}},
                  {"fn_id", {{"type", "string"}, {"description", "Optional function symbol ID filter"}}},
                  {"output_format",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"sexpr", "json"})},
                    {"default", "sexpr"}}},
                  {"opt_level",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"O0", "O2", "O3"})},
                    {"default", "O2"}}},
                  {"cpu", {{"type", "string"}, {"description", "Optional target CPU name"}}},
              }},
             {"required", OrderedJson::array({"input"})},
             {"additionalProperties", false},
         }},
    });

    // 10. telos_mutate_audit
    tools.push_back(OrderedJson{
        {"name", "telos_mutate_audit"},
        {"description",
         "Run semantic AST mutation auditing with Z3 equivalent-mutant filtering, contract-kill "
         "verification, stdout-isolated LLVM 18 ORC JIT test/witness evaluation, and SpecAmbiguity "
         "escalation."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"input",
                   {{"type", "string"},
                    {"description", "TelosModule in S-expr/JSON or path to a module/bundle file"}}},
                  {"fn_id", {{"type", "string"}, {"description", "Optional function symbol ID filter"}}},
                  {"max_mutants",
                   {{"type", "integer"}, {"minimum", 1}, {"maximum", 128}, {"default", 32}}},
                  {"fail_on_ambiguity", {{"type", "boolean"}, {"default", false}}},
                  {"opt_level",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"O0", "O2", "O3"})},
                    {"default", "O2"}}},
                  {"cpu", {{"type", "string"}, {"description", "Optional target CPU name"}}},
                  {"strict_taint", {{"type", "boolean"}, {"default", true}}},
                  {"strict_typestate", {{"type", "boolean"}, {"default", true}}},
                  {"strict_concurrency", {{"type", "boolean"}, {"default", true}}},
              }},
             {"required", OrderedJson::array({"input"})},
             {"additionalProperties", false},
         }},
    });

    // 11. telos_ws_status
    tools.push_back(OrderedJson{
        {"name", "telos_ws_status"},
        {"description",
         "Inspect persistent multi-module Telos workspace status (topological module DAG, stored "
         "symbols, dirty modules, l3kvg epoch, Z3 proof cache & .o cache counts). Auto-syncs external Git edits."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"workspace_dir",
                   {{"type", "string"}, {"description", "Workspace directory or path inside workspace"}}},
                  {"rebuild", {{"type", "boolean"}, {"default", false}}},
              }},
             {"required", OrderedJson::array({"workspace_dir"})},
             {"additionalProperties", false},
         }},
    });

    // 12. telos_ws_verify
    tools.push_back(OrderedJson{
        {"name", "telos_ws_verify"},
        {"description",
         "Run incremental whole-workspace verification (cross-module imports, visibility, Z3 proof-cached "
         "contracts/loops/bounds, IFDS taint, IDE typestate, Stage 3c ConcurrencyAnalyzer)."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"workspace_dir",
                   {{"type", "string"}, {"description", "Workspace directory or path inside workspace"}}},
                  {"strict_dead_branches", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_code", {{"type", "boolean"}, {"default", true}}},
                  {"require_path_complete", {{"type", "boolean"}, {"default", false}}},
                  {"strict_overflow_all", {{"type", "boolean"}, {"default", false}}},
                  {"strict_tautological_ensures", {{"type", "boolean"}, {"default", true}}},
                  {"strict_taint", {{"type", "boolean"}, {"default", true}}},
                  {"strict_typestate", {{"type", "boolean"}, {"default", true}}},
                  {"strict_concurrency", {{"type", "boolean"}, {"default", true}}},
                  {"auto_synth_invariants", {{"type", "boolean"}, {"default", true}}},
                  {"strict_constant_time", {{"type", "boolean"}, {"default", true}}},
                  {"strict_mutual_recursion", {{"type", "boolean"}, {"default", true}}},
                  {"strict_lock_hazards", {{"type", "boolean"}, {"default", true}}},
                  {"strict_lock_blocking", {{"type", "boolean"}, {"default", false}}},
                  {"strict_lock_alloc", {{"type", "boolean"}, {"default", false}}},
                  {"strict_hot_loop_hazards", {{"type", "boolean"}, {"default", false}}},
                  {"max_stack_depth", {{"type", "integer"}, {"minimum", 0}, {"default", 0}}},
                  {"max_modref_clusters", {{"type", "integer"}, {"minimum", 0}, {"default", 0}}},
              }},
             {"required", OrderedJson::array({"workspace_dir"})},
             {"additionalProperties", false},
         }},
    });

    // 13. telos_ws_patch
    tools.push_back(OrderedJson{
        {"name", "telos_ws_patch"},
        {"description",
         "Speculatively apply a transactional multi-module WorkspacePatch (module_patches, add_modules, "
         "remove_modules, add_module_paths), verify across the workspace with SDGSlicer blast radius, "
         "and atomically commit to disk + l3kvg (or roll back with zero mutations on failure)."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"workspace_dir",
                   {{"type", "string"}, {"description", "Workspace directory or path inside workspace"}}},
                  {"patch", {{"description", "WorkspacePatch as a JSON object or JSON string"}}},
                  {"dry_run", {{"type", "boolean"}, {"default", false}}},
                  {"strict_dead_branches", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_code", {{"type", "boolean"}, {"default", true}}},
                  {"require_path_complete", {{"type", "boolean"}, {"default", false}}},
                  {"strict_overflow_all", {{"type", "boolean"}, {"default", false}}},
                  {"strict_tautological_ensures", {{"type", "boolean"}, {"default", true}}},
                  {"strict_taint", {{"type", "boolean"}, {"default", true}}},
                  {"strict_typestate", {{"type", "boolean"}, {"default", true}}},
                  {"strict_concurrency", {{"type", "boolean"}, {"default", true}}},
                  {"auto_synth_invariants", {{"type", "boolean"}, {"default", true}}},
                  {"strict_constant_time", {{"type", "boolean"}, {"default", true}}},
                  {"strict_mutual_recursion", {{"type", "boolean"}, {"default", true}}},
                  {"strict_lock_hazards", {{"type", "boolean"}, {"default", true}}},
                  {"strict_lock_blocking", {{"type", "boolean"}, {"default", false}}},
                  {"strict_lock_alloc", {{"type", "boolean"}, {"default", false}}},
                  {"strict_hot_loop_hazards", {{"type", "boolean"}, {"default", false}}},
                  {"max_stack_depth", {{"type", "integer"}, {"minimum", 0}, {"default", 0}}},
                  {"max_modref_clusters", {{"type", "integer"}, {"minimum", 0}, {"default", 0}}},
              }},
             {"required", OrderedJson::array({"workspace_dir", "patch"})},
             {"additionalProperties", false},
         }},
    });

    // 14. telos_ws_build
    tools.push_back(OrderedJson{
        {"name", "telos_ws_build"},
        {"description",
         "Verify workspace, incrementally compile per-module LLVM 18 .o objects via content-addressed "
         "l3kvg cache, emit native ELF executable / static .a archive / unified C ABI .h header, and "
         "optionally run multi-module ORC LLJIT tests with captured stdout."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"workspace_dir",
                   {{"type", "string"}, {"description", "Workspace directory or path inside workspace"}}},
                  {"opt_level",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"O0", "O2", "O3"})},
                    {"default", "O2"}}},
                  {"lto",
                   {{"type", "boolean"},
                    {"description",
                     "Enable whole-workspace LLVM LTO cross-module inlining (overrides manifest build.lto)"}}},
                  {"cpu", {{"type", "string"}, {"description", "Optional target CPU name"}}},
                  {"target_triple", {{"type", "string"}}},
                  {"emit_exe", {{"type", "string"}}},
                  {"emit_lib", {{"type", "string"}}},
                  {"emit_header", {{"type", "string"}}},
                  {"depfile",
                   {{"type", "string"},
                    {"description", "Optional GCC/Ninja .d Makefile depfile output path"}}},
                  {"run_tests", {{"type", "boolean"}, {"default", false}}},
                  {"require_path_complete", {{"type", "boolean"}, {"default", false}}},
                  {"strict_overflow_all", {{"type", "boolean"}, {"default", false}}},
                  {"strict_tautological_ensures", {{"type", "boolean"}, {"default", true}}},
                  {"strict_taint", {{"type", "boolean"}, {"default", true}}},
                  {"strict_typestate", {{"type", "boolean"}, {"default", true}}},
                  {"strict_concurrency", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_branches", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_code", {{"type", "boolean"}, {"default", true}}},
                  {"auto_synth_invariants", {{"type", "boolean"}, {"default", true}}},
              }},
             {"required", OrderedJson::array({"workspace_dir"})},
             {"additionalProperties", false},
         }},
    });

    // 15. telos_ws_refactor
    tools.push_back(OrderedJson{
        {"name", "telos_ws_refactor"},
        {"description",
         "Run graph-native transactional refactoring across the workspace (rename_symbol, move_symbol, "
         "extract_function, inline_function, dead_code_elimination, or advisory modref_cluster) with "
         "pre-commit Z3/borrow/concurrency verification and optional dry_run."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"workspace_dir",
                   {{"type", "string"}, {"description", "Workspace directory or path inside workspace"}}},
                  {"op",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"rename_symbol", "move_symbol", "extract_function",
                                                 "inline_function", "dead_code_elimination",
                                                 "modref_cluster"})}}},
                  {"dry_run", {{"type", "boolean"}, {"default", false}}},
                  {"module_name", {{"type", "string"}}},
                  {"symbol_id_or_name", {{"type", "string"}}},
                  {"new_id", {{"type", "string"}}},
                  {"new_name", {{"type", "string"}}},
                  {"allow_export_c_rename", {{"type", "boolean"}, {"default", false}}},
                  {"from_module", {{"type", "string"}}},
                  {"to_module", {{"type", "string"}}},
                  {"fn_id", {{"type", "string"}}},
                  {"stmt_start", {{"type", "integer"}, {"minimum", 0}}},
                  {"stmt_end", {{"type", "integer"}, {"minimum", 0}}},
                  {"new_fn_id", {{"type", "string"}}},
                  {"new_fn_name", {{"type", "string"}}},
                  {"target_fn_id", {{"type", "string"}}},
                  {"caller_fn_id", {{"type", "string"}}},
                  {"call_site_index", {{"type", "integer"}, {"minimum", 0}}},
                  {"remove_if_unused", {{"type", "boolean"}, {"default", true}}},
                  {"min_cluster_size", {{"type", "integer"}, {"minimum", 1}, {"default", 2}}},
                  {"strict_dead_branches", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_code", {{"type", "boolean"}, {"default", true}}},
                  {"require_path_complete", {{"type", "boolean"}, {"default", false}}},
                  {"strict_overflow_all", {{"type", "boolean"}, {"default", false}}},
                  {"strict_tautological_ensures", {{"type", "boolean"}, {"default", true}}},
                  {"strict_taint", {{"type", "boolean"}, {"default", true}}},
                  {"strict_typestate", {{"type", "boolean"}, {"default", true}}},
                  {"strict_concurrency", {{"type", "boolean"}, {"default", true}}},
                  {"auto_synth_invariants", {{"type", "boolean"}, {"default", true}}},
              }},
             {"required", OrderedJson::array({"workspace_dir", "op"})},
             {"additionalProperties", false},
         }},
    });

    // 16. telos_ws_run
    tools.push_back(OrderedJson{
        {"name", "telos_ws_run"},
        {"description",
         "Verify workspace (reusing warm l3kvg Z3 proof cache) and execute an entry function "
         "natively in-process via multi-module LLVM 18 ORC LLJIT with POSIX-isolated stdout capture."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"workspace_dir",
                   {{"type", "string"}, {"description", "Workspace directory or path inside workspace"}}},
                  {"entry_module",
                   {{"type", "string"},
                    {"description",
                     "Optional entry module name (auto-detected uniquely when omitted)"}}},
                  {"entry_fn", {{"type", "string"}, {"default", "main"}}},
                  {"opt_level",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"O0", "O2", "O3"})},
                    {"default", "O2"}}},
                  {"cpu", {{"type", "string"}, {"description", "Optional target CPU name"}}},
                  {"strict_dead_branches", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_code", {{"type", "boolean"}, {"default", true}}},
                  {"require_path_complete", {{"type", "boolean"}, {"default", false}}},
                  {"strict_overflow_all", {{"type", "boolean"}, {"default", false}}},
                  {"strict_tautological_ensures", {{"type", "boolean"}, {"default", true}}},
                  {"strict_taint", {{"type", "boolean"}, {"default", true}}},
                  {"strict_typestate", {{"type", "boolean"}, {"default", true}}},
                  {"strict_concurrency", {{"type", "boolean"}, {"default", true}}},
                  {"auto_synth_invariants", {{"type", "boolean"}, {"default", true}}},
              }},
             {"required", OrderedJson::array({"workspace_dir"})},
             {"additionalProperties", false},
         }},
    });

    // 17. telos_ws_lock
    tools.push_back(OrderedJson{
        {"name", "telos_ws_lock"},
        {"description",
         "Generate or verify the deterministic telos.lock file capturing resolved cross-workspace "
         "dependencies, module SHA-256 digests, and interface SHA-256 digests."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"workspace_dir",
                   {{"type", "string"}, {"description", "Workspace directory or path inside workspace"}}},
                  {"check",
                   {{"type", "boolean"},
                     {"default", false},
                     {"description",
                      "When true, verify existing telos.lock matches workspace dependencies without writing"}}},
              }},
             {"required", OrderedJson::array({"workspace_dir"})},
             {"additionalProperties", false},
         }},
    });

    // 18. telos_explain_contracts
    tools.push_back(OrderedJson{
        {"name", "telos_explain_contracts"},
        {"description",
         "Explain verified Telos contracts in plain English + Markdown with Z3-synthesized valid "
         "and near-miss rejected concrete witness examples evaluated via LLVM 18 ORC JIT, "
         "contract strength grading, and optional mutation-based SpecAmbiguity Q&A cards. "
         "Supports both warm multi-module workspaces (workspace_dir + optional module) and "
         "single modules (input/source S-expr, JSON, or file path)."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"workspace_dir",
                   {{"type", "string"},
                    {"description", "Workspace directory or path inside workspace (mutually exclusive with input/source)"}}},
                  {"module",
                   {{"type", "string"},
                    {"description", "Optional module name filter in workspace mode"}}},
                  {"input",
                   {{"type", "string"},
                    {"description", "TelosModule in S-expr/JSON or path to a module/bundle file"}}},
                  {"source",
                   {{"type", "string"},
                    {"description", "Alias for 'input': TelosModule in S-expr/JSON or file path"}}},
                  {"fn",
                   {{"type", "string"},
                    {"description", "Optional function name or symbol ID filter"}}},
                  {"include_private", {{"type", "boolean"}, {"default", false}}},
                  {"with_mutations", {{"type", "boolean"}, {"default", false}}},
                  {"max_examples",
                   {{"type", "integer"}, {"minimum", 0}, {"maximum", 64}, {"default", 5}}},
                  {"max_rejected",
                   {{"type", "integer"}, {"minimum", 0}, {"maximum", 64}, {"default", 3}}},
                  {"max_mutants",
                   {{"type", "integer"}, {"minimum", 1}, {"maximum", 128}, {"default", 16}}},
                  {"opt_level",
                   {{"type", "string"},
                    {"enum", OrderedJson::array({"O0", "O2", "O3"})},
                    {"default", "O2"}}},
                  {"cpu", {{"type", "string"}, {"description", "Optional target CPU name"}}},
                  {"strict_dead_branches", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_code", {{"type", "boolean"}, {"default", true}}},
                  {"require_path_complete", {{"type", "boolean"}, {"default", false}}},
                  {"strict_overflow_all", {{"type", "boolean"}, {"default", false}}},
                  {"strict_tautological_ensures", {{"type", "boolean"}, {"default", true}}},
                  {"strict_taint", {{"type", "boolean"}, {"default", true}}},
                  {"strict_typestate", {{"type", "boolean"}, {"default", true}}},
                  {"strict_concurrency", {{"type", "boolean"}, {"default", true}}},
                  {"auto_synth_invariants", {{"type", "boolean"}, {"default", true}}},
              }},
             {"additionalProperties", false},
         }},
    });

    // 19. telos_synth_invariants
    tools.push_back(OrderedJson{
        {"name", "telos_synth_invariants"},
        {"description",
         "Synthesize inductive loop invariants (hybrid Houdini + Z3 Spacer CHC) and optionally "
         "materialize them back into canonical Telos source with a fail-closed standalone "
         "re-verification gate (auto_synth_invariants=false). Supports both workspace mode "
         "(workspace_dir + optional module) and single-module mode (input/source S-expr, JSON, "
         "or file path)."},
        {"inputSchema",
         {
             {"type", "object"},
             {"properties",
              {
                  {"workspace_dir",
                   {{"type", "string"},
                    {"description",
                     "Workspace directory or path inside workspace (mutually exclusive with input/source)"}}},
                  {"module",
                   {{"type", "string"},
                    {"description", "Optional module name filter in workspace mode"}}},
                  {"input",
                   {{"type", "string"},
                    {"description", "TelosModule in S-expr/JSON or path to a .telos/.json file"}}},
                  {"source",
                   {{"type", "string"},
                    {"description", "Alias for 'input': TelosModule in S-expr/JSON or file path"}}},
                  {"write",
                   {{"type", "boolean"},
                    {"default", false},
                    {"description",
                     "Atomically write materialized invariants to disk (requires workspace_dir or file path input)"}}},
                  {"timeout_ms",
                   {{"type", "integer"},
                    {"minimum", 0},
                    {"maximum", kMaxSynthTimeoutMs},
                    {"default", 2000}}},
                  {"strict_dead_branches", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_code", {{"type", "boolean"}, {"default", true}}},
                  {"require_path_complete", {{"type", "boolean"}, {"default", false}}},
                  {"strict_overflow_all", {{"type", "boolean"}, {"default", false}}},
                  {"strict_tautological_ensures", {{"type", "boolean"}, {"default", true}}},
                  {"strict_taint", {{"type", "boolean"}, {"default", true}}},
                  {"strict_typestate", {{"type", "boolean"}, {"default", true}}},
                  {"strict_concurrency", {{"type", "boolean"}, {"default", true}}},
              }},
             {"additionalProperties", false},
         }},
    });

    return OrderedJson{{"tools", std::move(tools)}};
}

OrderedJson build_resources_list() {
    OrderedJson resources = OrderedJson::array({
        OrderedJson{
            {"uri", "telos://schema"},
            {"name", "Telos IR v1/v2/v3/v4/v5 JSON Schema (telos.ir.v1)"},
            {"description", "Draft-2020-12 JSON Schema for canonical TelosModule (telos.ir.v1, up to ir_version 6)"},
            {"mimeType", "application/schema+json"},
        },
        OrderedJson{
            {"uri", "telos://sexpr-grammar"},
            {"name", "Telos IR v0.5 S-Expression Grammar"},
            {"description", "Canonical lossless bijective S-expression syntax specification"},
            {"mimeType", "text/plain"},
        },
    });
    return OrderedJson{{"resources", std::move(resources)}};
}

bool parse_optional_bool(const Json& args, const char* key, bool& dst, std::string& err) {
    if (!args.contains(key)) {
        return true;
    }
    if (!args[key].is_boolean()) {
        err = std::string("'") + key + "' must be a boolean";
        return false;
    }
    dst = args[key].get<bool>();
    return true;
}

bool parse_optional_size_t(const Json& args,
                           const char* key,
                           std::optional<size_t>& dst,
                           std::string& err) {
    if (!args.contains(key)) {
        return true;
    }
    if (!args[key].is_number_integer()) {
        err = std::string("'") + key + "' must be a non-negative integer";
        return false;
    }
    if (args[key].is_number_unsigned()) {
        dst = static_cast<size_t>(args[key].get<uint64_t>());
        return true;
    }
    const int64_t v = args[key].get<int64_t>();
    if (v < 0) {
        err = std::string("'") + key + "' must be a non-negative integer";
        return false;
    }
    dst = static_cast<size_t>(v);
    return true;
}

bool parse_graph_gate_opts(const Json& args, telos::TelosVerifyOptions& opts, std::string& err) {
    std::optional<size_t> max_stack;
    std::optional<size_t> max_clusters;
    if (!parse_optional_bool(args, "strict_constant_time", opts.strict_constant_time, err) ||
        !parse_optional_bool(args, "strict_mutual_recursion", opts.strict_mutual_recursion, err) ||
        !parse_optional_bool(args, "strict_lock_hazards", opts.strict_lock_hazards, err) ||
        !parse_optional_bool(args, "strict_lock_blocking", opts.strict_lock_blocking, err) ||
        !parse_optional_bool(args, "strict_lock_alloc", opts.strict_lock_alloc, err) ||
        !parse_optional_bool(args, "strict_hot_loop_hazards", opts.strict_hot_loop_hazards, err) ||
        !parse_optional_size_t(args, "max_stack_depth", max_stack, err) ||
        !parse_optional_size_t(args, "max_modref_clusters", max_clusters, err)) {
        return false;
    }
    if (max_stack.has_value()) {
        opts.max_stack_depth = *max_stack;
    }
    if (max_clusters.has_value()) {
        opts.max_modref_clusters = *max_clusters;
    }
    return true;
}

bool parse_mcp_opt_level(const Json& args, telos::OptLevel& dst, std::string& err) {
    if (!args.contains("opt_level")) {
        return true;
    }
    if (!args["opt_level"].is_string()) {
        err = "'opt_level' must be 'O0', 'O2', or 'O3'";
        return false;
    }
    const std::string ol = args["opt_level"].get<std::string>();
    if (parse_opt_level(ol, dst, /*cli_flag=*/false)) {
        return true;
    }
    err = "'opt_level' must be 'O0', 'O2', or 'O3'";
    return false;
}

bool parse_optional_cpu(const Json& args, std::string& dst, std::string& err) {
    if (!args.contains("cpu")) {
        return true;
    }
    if (!args["cpu"].is_string()) {
        err = "'cpu' must be a string";
        return false;
    }
    const std::string val = args["cpu"].get<std::string>();
    if (!is_valid_cpu_name(val)) {
        err = "Invalid 'cpu' value '" + val + "'";
        return false;
    }
    dst = val;
    return true;
}

bool parse_optional_max_mutants(const Json& args, size_t& dst, std::string& err) {
    if (!args.contains("max_mutants")) {
        return true;
    }
    if (!args["max_mutants"].is_number_integer()) {
        err = "'max_mutants' must be an integer in [1, " +
              std::to_string(kMaxMutantsUpperBound) + "]";
        return false;
    }
    if (args["max_mutants"].is_number_unsigned()) {
        const uint64_t uval = args["max_mutants"].get<uint64_t>();
        if (uval < 1 || uval > kMaxMutantsUpperBound) {
            err = "'max_mutants' must be an integer in [1, " +
                  std::to_string(kMaxMutantsUpperBound) + "]";
            return false;
        }
        dst = static_cast<size_t>(uval);
        return true;
    }
    const int64_t val = args["max_mutants"].get<int64_t>();
    if (val < 1 || static_cast<uint64_t>(val) > kMaxMutantsUpperBound) {
        err = "'max_mutants' must be an integer in [1, " +
              std::to_string(kMaxMutantsUpperBound) + "]";
        return false;
    }
    dst = static_cast<size_t>(val);
    return true;
}

OrderedJson tool_get_schema(const Json& args) {
    std::string format = "json-schema";
    if (args.contains("format")) {
        if (!args["format"].is_string()) {
            return make_tool_error("'format' must be a string");
        }
        format = args["format"].get<std::string>();
    }
    if (format == "json-schema") {
        return make_tool_result(
            OrderedJson{{"ok", true}, {"format", format}, {"schema", telos::build_telos_json_schema()}},
            false);
    }
    if (format == "sexpr-spec") {
        return make_tool_result(
            OrderedJson{{"ok", true}, {"format", format}, {"spec", telos::sexpr_grammar_spec()}},
            false);
    }
    return make_tool_error("Unknown format '" + format + "' (expected json-schema or sexpr-spec)");
}

OrderedJson tool_convert_format(const Json& args) {
    if (!args.contains("input") || !args["input"].is_string() || !args.contains("to") ||
        !args["to"].is_string()) {
        return make_tool_error("telos_convert_format requires string 'input' and 'to'");
    }
    const std::string input = args["input"].get<std::string>();
    const std::string to = args["to"].get<std::string>();
    if (to != "json" && to != "sexpr" && to != "lite3_base64") {
        return make_tool_error("Invalid 'to' format (expected json, sexpr, or lite3_base64)");
    }

    const std::span<const uint8_t> raw_bytes(
        reinterpret_cast<const uint8_t*>(input.data()), input.size());
    telos::CodecResult<telos::TelosModule> decoded;
    if (looks_like_text_telos(raw_bytes)) {
        decoded = telos::decode_telos_auto(input);
    } else if (auto b64 = dendron::synth::base64_decode(input); b64.has_value()) {
        decoded = telos::decode_lite3(std::span<const uint8_t>(b64->data(), b64->size()));
    } else {
        decoded = telos::decode_telos_auto(input);
    }

    if (!decoded.ok) {
        return make_tool_result(
            OrderedJson{{"ok", false}, {"diagnostics", diagnostics_to_json(decoded.diagnostics)}},
            false);
    }

    if (to == "lite3_base64") {
        const auto enc = telos::encode_lite3(decoded.value);
        if (!enc.ok) {
            return make_tool_result(
                OrderedJson{{"ok", false}, {"diagnostics", diagnostics_to_json(enc.diagnostics)}},
                false);
        }
        const std::string b64 = dendron::synth::base64_encode(
            std::span<const uint8_t>(enc.value.data(), enc.value.size()));
        return make_tool_result(OrderedJson{{"ok", true}, {"format", to}, {"output", b64}}, false);
    }

    const std::string out_text = (to == "json") ? telos::encode_json(decoded.value)
                                                : telos::encode_sexpr(decoded.value);
    return make_tool_result(OrderedJson{{"ok", true}, {"format", to}, {"output", out_text}}, false);
}

OrderedJson tool_verify(const Json& args,
                        const dendron::synth::IBundleSealer* sealer,
                        const std::string& sealer_error) {
    if (sealer == nullptr) {
        return make_tool_error(sealer_error.empty()
                                   ? "No bundle sealer configured (start with --key-file, "
                                     "TELOS_HMAC_KEY, or --allow-unkeyed)"
                                   : sealer_error);
    }
    if (!args.contains("input") || !args["input"].is_string()) {
        return make_tool_error("telos_verify requires string 'input'");
    }
    const std::string input = args["input"].get<std::string>();
    std::string author = "mcp-agent";
    if (args.contains("author")) {
        if (!args["author"].is_string() || args["author"].get<std::string>().empty()) {
            return make_tool_error("'author' must be a non-empty string");
        }
        author = args["author"].get<std::string>();
    }

    telos::TelosVerifyOptions verify_opts;
    telos::CodegenOptions cg_opts;
    size_t max_mutants = telos::kMaxMutantsPerFn;
    std::string err;
    if (!parse_optional_bool(args, "strict_dead_branches", verify_opts.strict_dead_branches, err) ||
        !parse_optional_bool(args, "strict_dead_code", verify_opts.strict_dead_code, err) ||
        !parse_optional_bool(args, "require_path_complete", verify_opts.require_path_complete_tests, err) ||
        !parse_optional_bool(args, "strict_overflow_all", verify_opts.verify_all_functions_overflow, err) ||
        !parse_optional_bool(
            args, "strict_tautological_ensures", verify_opts.strict_tautological_ensures, err) ||
        !parse_optional_bool(args, "strict_taint", verify_opts.strict_taint, err) ||
        !parse_optional_bool(args, "strict_typestate", verify_opts.strict_typestate, err) ||
        !parse_optional_bool(args, "strict_concurrency", verify_opts.strict_concurrency, err) ||
        !parse_optional_bool(args, "auto_synth_invariants", verify_opts.auto_synth_invariants, err) ||
        !parse_graph_gate_opts(args, verify_opts, err) ||
        !parse_optional_bool(
            args, "require_zero_spec_ambiguity", verify_opts.require_zero_spec_ambiguity, err) ||
        !parse_optional_max_mutants(args, max_mutants, err) ||
        !parse_mcp_opt_level(args, cg_opts.opt_level, err) ||
        !parse_optional_cpu(args, cg_opts.cpu, err)) {
        return make_tool_error(err);
    }

    telos::TelosVerificationReport report;
    std::shared_ptr<const telos::VerifiedTelosModule> verified_mod;
    dendron::synth::SynthesisRegistry registry;
    telos::register_telos_synth_profile(
        registry,
        verify_opts,
        [&report](const telos::TelosVerificationReport& r) { report = r; },
        [&verified_mod](std::shared_ptr<const telos::VerifiedTelosModule> vm) {
            verified_mod = std::move(vm);
        });
    dendron::synth::SynthesisPipeline pipeline(registry);

    dendron::synth::SynthesisRequest req;
    req.profile_name = std::string(telos::kTelosSynthProfileName);
    req.payload_json = input;
    req.author_id = author;

    const dendron::synth::SynthesisResult synth_res =
        pipeline.verify_and_package(req, *sealer, current_time_ms());

    if (!synth_res.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["report"] = report_to_json(report);
        out["diagnostics"] = diagnostics_to_json(synth_res.diagnostics);
        return make_tool_result(out, false);
    }

    std::optional<OrderedJson> mutation_audit_json;
    if (verify_opts.require_zero_spec_ambiguity) {
        if (!verified_mod) {
            return make_tool_error(
                "Internal error: missing VerifiedTelosModule for mutation audit");
        }

        telos::MutationAuditOptions mut_opts;
        mut_opts.max_mutants_per_fn = max_mutants;
        mut_opts.smt_timeout_ms = verify_opts.smt_timeout_ms;
        mut_opts.fail_on_ambiguity = true;
        mut_opts.strict_taint = verify_opts.strict_taint;
        mut_opts.strict_typestate = verify_opts.strict_typestate;
        mut_opts.strict_concurrency = verify_opts.strict_concurrency;

        const CapturedMutationAuditResult mut_cap =
            audit_mutations_jit_capturing_stdout(*verified_mod, mut_opts, cg_opts);
        if (!mut_cap.capture_ok) {
            return make_tool_error("Failed to capture JIT stdout during mutation audit: " +
                                   mut_cap.capture_error);
        }

        mutation_audit_json = mutation_report_to_json(mut_cap.report);
        if (has_mutation_jit_infra_error(mut_cap.report) ||
            mut_cap.report.survived_ambiguities > 0 || !mut_cap.report.ok) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["report"] = report_to_json(report);
            out["mutation_audit"] = *mutation_audit_json;
            out["stdout"] = mut_cap.captured_stdout;
            out["diagnostics"] = diagnostics_to_json(mut_cap.report.diagnostics);
            return make_tool_result(out, true);
        }
    }

    OrderedJson out = OrderedJson::object();
    out["ok"] = true;
    out["bundle_id"] = synth_res.bundle_id;
    out["bundle_base64"] = dendron::synth::base64_encode(synth_res.bundle_lite3);
    out["candidate_sha256"] = synth_res.candidate_sha256;
    out["status"] = std::string(dendron::synth::bundle_status_name(synth_res.status));
    out["keyed"] = synth_res.keyed_seal;
    out["report"] = report_to_json(report);
    if (!report.synthesized_invariants.empty()) {
        out["synthesized_invariants"] = synthesized_invariants_to_json(report.synthesized_invariants);
    }
    if (mutation_audit_json.has_value()) {
        out["mutation_audit"] = std::move(*mutation_audit_json);
    }
    out["certificate"] = certificate_to_json(synth_res.certificate);
    out["diagnostics"] = OrderedJson::array();
    return make_tool_result(out, false);
}

OrderedJson tool_patch_and_verify(const Json& args) {
    if (!args.contains("base") || !args["base"].is_string() || !args.contains("patch")) {
        return make_tool_error("telos_patch_and_verify requires string 'base' and 'patch'");
    }
    const std::string base_text = args["base"].get<std::string>();
    std::string patch_text;
    if (args["patch"].is_string()) {
        patch_text = args["patch"].get<std::string>();
    } else if (args["patch"].is_object()) {
        patch_text = args["patch"].dump();
    } else {
        return make_tool_error("'patch' must be a JSON object or JSON string");
    }

    std::string out_fmt = looks_like_sexpr_text(base_text) ? "sexpr" : "json";
    if (args.contains("output_format")) {
        if (!args["output_format"].is_string()) {
            return make_tool_error("'output_format' must be a string");
        }
        out_fmt = args["output_format"].get<std::string>();
        if (out_fmt != "sexpr" && out_fmt != "json") {
            return make_tool_error("'output_format' must be 'sexpr' or 'json'");
        }
    }

    telos::TelosVerifyOptions verify_opts;
    std::string err;
    if (!parse_optional_bool(args, "strict_taint", verify_opts.strict_taint, err) ||
        !parse_optional_bool(args, "strict_typestate", verify_opts.strict_typestate, err) ||
        !parse_optional_bool(args, "strict_concurrency", verify_opts.strict_concurrency, err) ||
        !parse_optional_bool(args, "strict_dead_branches", verify_opts.strict_dead_branches, err) ||
        !parse_optional_bool(args, "strict_dead_code", verify_opts.strict_dead_code, err) ||
        !parse_optional_bool(args, "auto_synth_invariants", verify_opts.auto_synth_invariants, err)) {
        return make_tool_error(err);
    }

    const auto base_dec = telos::decode_telos_auto(base_text);
    if (!base_dec.ok) {
        return make_tool_result(
            OrderedJson{{"ok", false}, {"diagnostics", diagnostics_to_json(base_dec.diagnostics)}},
            false);
    }
    const auto patch_dec = telos::decode_patch_json(patch_text);
    if (!patch_dec.ok) {
        return make_tool_result(
            OrderedJson{{"ok", false}, {"diagnostics", diagnostics_to_json(patch_dec.diagnostics)}},
            false);
    }

    const telos::PatchOutcome res =
        telos::TelosVerifier::apply_and_verify_patch(base_dec.value, patch_dec.value, verify_opts);
    if (!res.ok || !res.verified.has_value()) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["blast_radius"] = blast_radius_to_json(res.blast_radius);
        out["diagnostics"] = diagnostics_to_json(res.diagnostics);
        return make_tool_result(out, false);
    }

    const std::string encoded = (out_fmt == "sexpr")
                                    ? telos::encode_sexpr(res.verified->module())
                                    : telos::encode_json(res.verified->module());
    OrderedJson out = OrderedJson::object();
    out["ok"] = true;
    out["blast_radius"] = blast_radius_to_json(res.blast_radius);
    out["output_format"] = out_fmt;
    out["module"] = encoded;
    out["diagnostics"] = OrderedJson::array();
    return make_tool_result(out, false);
}

OrderedJson tool_run_jit(const Json& args) {
    if (!args.contains("input") || !args["input"].is_string()) {
        return make_tool_error("telos_run_jit requires string 'input'");
    }
    const std::string input = args["input"].get<std::string>();
    std::string fn_name = "main";
    if (args.contains("fn")) {
        if (!args["fn"].is_string()) {
            return make_tool_error("'fn' must be a string");
        }
        fn_name = args["fn"].get<std::string>();
    }
    telos::CodegenOptions cg_opts;
    std::string err;
    if (!parse_mcp_opt_level(args, cg_opts.opt_level, err) ||
        !parse_optional_cpu(args, cg_opts.cpu, err)) {
        return make_tool_error(err);
    }

    const auto dec = telos::decode_telos_auto(input);
    if (!dec.ok) {
        return make_tool_result(
            OrderedJson{
                {"ok", false},
                {"exit_value", 0},
                {"stdout", ""},
                {"error", ""},
                {"diagnostics", diagnostics_to_json(dec.diagnostics)},
            },
            false);
    }

    const auto ver = telos::TelosVerifier::verify(dec.value);
    if (!ver.ok || !ver.verified.has_value()) {
        return make_tool_result(
            OrderedJson{
                {"ok", false},
                {"exit_value", 0},
                {"stdout", ""},
                {"error", ""},
                {"diagnostics", diagnostics_to_json(ver.diagnostics)},
            },
            false);
    }

    const CapturedJitResult cap = run_jit_capturing_stdout(*ver.verified, fn_name, cg_opts);
    if (!cap.capture_ok) {
        return make_tool_error("Failed to capture JIT stdout: " + cap.capture_error);
    }

    OrderedJson out = OrderedJson::object();
    out["ok"] = cap.jit.ok;
    out["exit_value"] = cap.jit.exit_value;
    out["stdout"] = cap.captured_stdout;
    out["error"] = cap.jit.error;
    out["diagnostics"] = OrderedJson::array();
    return make_tool_result(out, false);
}

OrderedJson tool_build_native(const Json& args) {
    if (!args.contains("input") || !args["input"].is_string()) {
        return make_tool_error("telos_build_native requires string 'input'");
    }
    const std::string input = args["input"].get<std::string>();
    std::optional<std::string> out_path;
    std::optional<std::string> emit_ir_path;
    std::optional<std::string> emit_obj_path;
    std::optional<std::string> emit_header_path;
    telos::CodegenOptions cg_opts;

    auto read_opt_str = [&](const char* key, std::optional<std::string>& dst) -> bool {
        if (!args.contains(key) || args[key].is_null()) {
            return true;
        }
        if (!args[key].is_string()) {
            return false;
        }
        const std::string v = args[key].get<std::string>();
        if (!v.empty()) {
            dst = v;
        }
        return true;
    };

    if (!read_opt_str("out_path", out_path) || !read_opt_str("emit_ir_path", emit_ir_path) ||
        !read_opt_str("emit_obj_path", emit_obj_path) ||
        !read_opt_str("emit_header_path", emit_header_path)) {
        return make_tool_error("Path arguments must be strings");
    }
    if (args.contains("target_triple") && !args["target_triple"].is_null()) {
        if (!args["target_triple"].is_string()) {
            return make_tool_error("'target_triple' must be a string");
        }
        cg_opts.target_triple = args["target_triple"].get<std::string>();
    }
    std::string opt_err;
    if (!parse_mcp_opt_level(args, cg_opts.opt_level, opt_err) ||
        !parse_optional_cpu(args, cg_opts.cpu, opt_err)) {
        return make_tool_error(opt_err);
    }
    if (!out_path.has_value() && !emit_ir_path.has_value() && !emit_obj_path.has_value() &&
        !emit_header_path.has_value()) {
        return make_tool_error(
            "telos_build_native requires at least one of out_path, emit_ir_path, "
            "emit_obj_path, or emit_header_path");
    }

    const auto dec = telos::decode_telos_auto(input);
    if (!dec.ok) {
        return make_tool_result(
            OrderedJson{
                {"ok", false},
                {"out_path", out_path.value_or("")},
                {"error", ""},
                {"diagnostics", diagnostics_to_json(dec.diagnostics)},
            },
            false);
    }

    const auto ver = telos::TelosVerifier::verify(dec.value);
    if (!ver.ok || !ver.verified.has_value()) {
        return make_tool_result(
            OrderedJson{
                {"ok", false},
                {"out_path", out_path.value_or("")},
                {"error", ""},
                {"diagnostics", diagnostics_to_json(ver.diagnostics)},
            },
            false);
    }

    const std::string header = telos::TelosLlvmBackend::emit_c_header(*ver.verified);
    if (emit_header_path.has_value()) {
        std::string err;
        if (!write_file_text(*emit_header_path, header, err)) {
            return make_tool_result(
                OrderedJson{{"ok", false},
                            {"out_path", out_path.value_or("")},
                            {"error", err},
                            {"diagnostics", OrderedJson::array()}},
                false);
        }
    }

    const bool need_obj = emit_obj_path.has_value() || out_path.has_value();
    if (need_obj) {
        TempObjFileGuard temp_obj;
        std::string obj_path;
        if (emit_obj_path.has_value()) {
            obj_path = *emit_obj_path;
        } else {
            std::string err;
            if (!temp_obj.create(err)) {
                return make_tool_result(
                    OrderedJson{{"ok", false},
                                {"out_path", out_path.value_or("")},
                                {"error", err},
                                {"diagnostics", OrderedJson::array()}},
                    false);
            }
            obj_path = temp_obj.path;
        }

        const auto obj_res =
            telos::TelosLlvmBackend::emit_object(*ver.verified, obj_path, cg_opts);
        if (!obj_res.ok) {
            return make_tool_result(
                OrderedJson{{"ok", false},
                            {"out_path", out_path.value_or("")},
                            {"error", obj_res.error},
                            {"diagnostics", OrderedJson::array()}},
                false);
        }

        if (emit_ir_path.has_value()) {
            std::string err;
            if (!write_file_text(*emit_ir_path, obj_res.llvm_ir, err)) {
                return make_tool_result(
                    OrderedJson{{"ok", false},
                                {"out_path", out_path.value_or("")},
                                {"error", err},
                                {"diagnostics", OrderedJson::array()}},
                    false);
            }
        }

        if (out_path.has_value()) {
            const auto link_res = telos::TelosLlvmBackend::link_executable(obj_path, *out_path);
            if (!link_res.ok) {
                return make_tool_result(
                    OrderedJson{{"ok", false},
                                {"out_path", *out_path},
                                {"error", link_res.error},
                                {"diagnostics", OrderedJson::array()}},
                    false);
            }
        }
    } else if (emit_ir_path.has_value()) {
        const auto ir_res = telos::TelosLlvmBackend::emit_ir(*ver.verified, cg_opts);
        if (!ir_res.ok) {
            return make_tool_result(
                OrderedJson{{"ok", false},
                            {"out_path", ""},
                            {"error", ir_res.error},
                            {"diagnostics", OrderedJson::array()}},
                false);
        }
        std::string err;
        if (!write_file_text(*emit_ir_path, ir_res.llvm_ir, err)) {
            return make_tool_result(
                OrderedJson{{"ok", false},
                            {"out_path", ""},
                            {"error", err},
                            {"diagnostics", OrderedJson::array()}},
                false);
        }
    }

    OrderedJson out = OrderedJson::object();
    out["ok"] = true;
    out["out_path"] = out_path.value_or("");
    out["header"] = header;
    out["error"] = "";
    out["diagnostics"] = OrderedJson::array();
    return make_tool_result(out, false);
}

OrderedJson tool_inspect_graph(const Json& args) {
    if (!args.contains("input") || !args["input"].is_string()) {
        return make_tool_error("telos_inspect_graph requires string 'input'");
    }
    const std::string input = args["input"].get<std::string>();
    const auto dec = telos::decode_telos_auto(input);
    if (!dec.ok) {
        return make_tool_result(
            OrderedJson{{"ok", false}, {"diagnostics", diagnostics_to_json(dec.diagnostics)}},
            false);
    }

    const telos::TelosModule& mod = dec.value;
    const telos::LoweredGraph lowered = telos::lower_to_insight_graph(mod);
    const telos::TelosVerifyOutcome ver = telos::TelosVerifier::verify(mod);

    OrderedJson symbols = OrderedJson::array();
    for (const auto& ext : mod.externs) {
        OrderedJson s = OrderedJson::object();
        s["id"] = ext.id;
        s["name"] = ext.c_name;
        s["kind"] = "extern";
        s["ret_type"] = std::string(telos::type_to_string(ext.ret_type));
        s["effects"] = telos::effects_to_names(ext.effects);
        if (auto it = lowered.symbol_id_to_node_id.find(ext.id);
            it != lowered.symbol_id_to_node_id.end()) {
            s["node_id"] = it->second;
        }
        symbols.push_back(std::move(s));
    }
    for (const auto& fn : mod.functions) {
        OrderedJson s = OrderedJson::object();
        s["id"] = fn.id;
        s["name"] = fn.name;
        s["kind"] = "function";
        s["export_c"] = fn.export_c;
        s["ret_type"] = std::string(telos::type_to_string(fn.ret_type));
        s["effects"] = telos::effects_to_names(fn.effects);
        if (auto it = lowered.symbol_id_to_node_id.find(fn.id);
            it != lowered.symbol_id_to_node_id.end()) {
            s["node_id"] = it->second;
        }
        symbols.push_back(std::move(s));
    }

    OrderedJson branches = OrderedJson::array();
    for (const auto& br : lowered.branches) {
        OrderedJson bj = OrderedJson::object();
        bj["function_id"] = br.function_id;
        bj["branch_node"] = br.branch_node;
        bj["condition_expr"] = br.condition_expr;
        bj["json_path"] = br.json_path;
        branches.push_back(std::move(bj));
    }

    OrderedJson out = OrderedJson::object();
    out["ok"] = ver.ok;
    out["report"] = report_to_json(ver.report);
    out["nodes_count"] = lowered.graph.node_count();
    out["edges_count"] = lowered.graph.edge_count();
    out["symbols"] = std::move(symbols);
    out["branches"] = std::move(branches);
    out["diagnostics"] = diagnostics_to_json(ver.diagnostics);
    return make_tool_result(out, false);
}

OrderedJson tool_run_tests(const Json& args) {
    if (!args.contains("input") || !args["input"].is_string()) {
        return make_tool_error("telos_run_tests requires string 'input'");
    }
    const std::string input = args["input"].get<std::string>();

    telos::TelosVerifyOptions verify_opts;
    telos::CodegenOptions cg_opts;
    std::string err;
    if (!parse_optional_bool(args, "require_path_complete", verify_opts.require_path_complete_tests, err) ||
        !parse_optional_bool(args, "strict_overflow_all", verify_opts.verify_all_functions_overflow, err) ||
        !parse_mcp_opt_level(args, cg_opts.opt_level, err) ||
        !parse_optional_cpu(args, cg_opts.cpu, err)) {
        return make_tool_error(err);
    }

    const auto dec = telos::decode_telos_auto(input);
    if (!dec.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["total_tests"] = 0;
        out["passed_tests"] = 0;
        out["failed_tests"] = 0;
        out["coverage"] = coverage_to_json(telos::PathCoverageReport{});
        out["results"] = OrderedJson::array();
        out["stdout"] = "";
        out["report"] = report_to_json(telos::TelosVerificationReport{});
        out["diagnostics"] = diagnostics_to_json(dec.diagnostics);
        return make_tool_result(out, false);
    }

    const auto ver = telos::TelosVerifier::verify(dec.value, verify_opts);
    if (!ver.ok || !ver.verified.has_value()) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["total_tests"] = 0;
        out["passed_tests"] = 0;
        out["failed_tests"] = 0;
        out["coverage"] = coverage_to_json(telos::PathCoverageReport{});
        out["results"] = OrderedJson::array();
        out["stdout"] = "";
        out["report"] = report_to_json(ver.report);
        out["diagnostics"] = diagnostics_to_json(ver.diagnostics);
        return make_tool_result(out, false);
    }

    const CapturedTestSuiteResult cap = run_tests_jit_capturing_stdout(*ver.verified, cg_opts);
    if (!cap.capture_ok) {
        return make_tool_error("Failed to capture JIT stdout: " + cap.capture_error);
    }

    const bool overall_ok =
        cap.run.ok &&
        (!verify_opts.require_path_complete_tests || cap.run.coverage.uncovered_paths.empty());

    OrderedJson out = test_suite_result_to_json(cap.run);
    out["ok"] = overall_ok;
    out["stdout"] = cap.captured_stdout;
    out["report"] = report_to_json(ver.verified->report());
    out["diagnostics"] = OrderedJson::array();
    return make_tool_result(out, false);
}

OrderedJson tool_synth_tests(const Json& args) {
    if (!args.contains("input") || !args["input"].is_string()) {
        return make_tool_error("telos_synth_tests requires string 'input'");
    }
    const std::string input = args["input"].get<std::string>();

    std::string fn_id;
    if (args.contains("fn_id")) {
        if (!args["fn_id"].is_string() || args["fn_id"].get<std::string>().empty()) {
            return make_tool_error("'fn_id' must be a non-empty string");
        }
        fn_id = args["fn_id"].get<std::string>();
    }

    std::string out_fmt = "sexpr";
    if (args.contains("output_format")) {
        if (!args["output_format"].is_string()) {
            return make_tool_error("'output_format' must be a string");
        }
        out_fmt = args["output_format"].get<std::string>();
        if (out_fmt != "sexpr" && out_fmt != "json") {
            return make_tool_error("'output_format' must be 'sexpr' or 'json'");
        }
    }

    telos::CodegenOptions cg_opts;
    std::string err;
    if (!parse_mcp_opt_level(args, cg_opts.opt_level, err) ||
        !parse_optional_cpu(args, cg_opts.cpu, err)) {
        return make_tool_error(err);
    }

    const auto dec = telos::decode_telos_auto(input);
    if (!dec.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["synthesized_count"] = 0;
        out["before_coverage"] = coverage_to_json(telos::PathCoverageReport{});
        out["after_coverage"] = coverage_to_json(telos::PathCoverageReport{});
        out["coverage"] = coverage_to_json(telos::PathCoverageReport{});
        out["tests"] = OrderedJson::array();
        out["module"] = "";
        out["stdout"] = "";
        out["diagnostics"] = diagnostics_to_json(dec.diagnostics);
        return make_tool_result(out, false);
    }

    const auto ver = telos::TelosVerifier::verify(dec.value);
    if (!ver.ok || !ver.verified.has_value()) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["synthesized_count"] = 0;
        out["before_coverage"] = coverage_to_json(telos::PathCoverageReport{});
        out["after_coverage"] = coverage_to_json(telos::PathCoverageReport{});
        out["coverage"] = coverage_to_json(telos::PathCoverageReport{});
        out["tests"] = OrderedJson::array();
        out["module"] = "";
        out["stdout"] = "";
        out["diagnostics"] = diagnostics_to_json(ver.diagnostics);
        return make_tool_result(out, false);
    }

    if (!fn_id.empty() && !has_matching_function(ver.verified->module(), fn_id)) {
        return make_tool_error("Unknown function filter '" + fn_id +
                               "' (no matching function id or name in module)");
    }

    const CapturedTestSynthResult cap =
        synthesize_tests_jit_capturing_stdout(*ver.verified, fn_id, cg_opts);
    if (!cap.capture_ok) {
        return make_tool_error("Failed to capture JIT stdout: " + cap.capture_error);
    }
    if (!cap.synth.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["synthesized_count"] = 0;
        out["before_coverage"] = coverage_to_json(cap.synth.before_coverage);
        out["after_coverage"] = coverage_to_json(cap.synth.after_coverage);
        out["coverage"] = coverage_to_json(cap.synth.after_coverage);
        out["tests"] = OrderedJson::array();
        out["module"] = "";
        out["stdout"] = cap.captured_stdout;
        out["error"] = cap.synth.error;
        out["diagnostics"] = OrderedJson::array();
        return make_tool_result(out, false);
    }

    telos::TelosPatch patch;
    patch.upsert_tests = cap.synth.synthesized_tests;
    telos::TelosVerifyOptions post_opts;
    post_opts.require_path_complete_tests = fn_id.empty();

    const telos::PatchOutcome patched =
        telos::TelosVerifier::apply_and_verify_patch(dec.value, patch, post_opts);
    if (!patched.ok || !patched.verified.has_value()) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["synthesized_count"] = cap.synth.synthesized_tests.size();
        out["before_coverage"] = coverage_to_json(cap.synth.before_coverage);
        out["after_coverage"] = coverage_to_json(cap.synth.after_coverage);
        out["coverage"] = coverage_to_json(cap.synth.after_coverage);
        out["tests"] = test_decls_to_json(cap.synth.synthesized_tests);
        out["module"] = "";
        out["stdout"] = cap.captured_stdout;
        out["diagnostics"] = diagnostics_to_json(patched.diagnostics);
        return make_tool_result(out, false);
    }

    const std::string encoded = (out_fmt == "sexpr")
                                    ? telos::encode_sexpr(patched.verified->module())
                                    : telos::encode_json(patched.verified->module());

    OrderedJson out = OrderedJson::object();
    out["ok"] = true;
    out["synthesized_count"] = cap.synth.synthesized_tests.size();
    out["before_coverage"] = coverage_to_json(cap.synth.before_coverage);
    out["after_coverage"] = coverage_to_json(cap.synth.after_coverage);
    out["coverage"] = coverage_to_json(cap.synth.after_coverage);
    out["tests"] = test_decls_to_json(cap.synth.synthesized_tests);
    out["module"] = encoded;
    out["stdout"] = cap.captured_stdout;
    out["diagnostics"] = OrderedJson::array();
    return make_tool_result(out, false);
}

OrderedJson tool_mutate_audit(const Json& args, const SealerConfig& server_sealer_cfg) {
    if (!args.contains("input") || !args["input"].is_string()) {
        return make_tool_error("telos_mutate_audit requires string 'input'");
    }
    const std::string input = args["input"].get<std::string>();
    const std::string trimmed_input = trim_whitespace(input);
    if (trimmed_input.empty()) {
        return make_tool_error("telos_mutate_audit requires non-empty 'input'");
    }

    telos::MutationAuditOptions mut_opts;
    if (args.contains("fn_id")) {
        if (!args["fn_id"].is_string() || args["fn_id"].get<std::string>().empty()) {
            return make_tool_error("'fn_id' must be a non-empty string");
        }
        mut_opts.fn_filter = args["fn_id"].get<std::string>();
    }

    telos::TelosVerifyOptions verify_opts;
    telos::CodegenOptions cg_opts;
    std::string err;
    if (!parse_optional_max_mutants(args, mut_opts.max_mutants_per_fn, err) ||
        !parse_optional_bool(args, "fail_on_ambiguity", mut_opts.fail_on_ambiguity, err) ||
        !parse_mcp_opt_level(args, cg_opts.opt_level, err) ||
        !parse_optional_cpu(args, cg_opts.cpu, err) ||
        !parse_optional_bool(args, "strict_taint", verify_opts.strict_taint, err) ||
        !parse_optional_bool(args, "strict_typestate", verify_opts.strict_typestate, err) ||
        !parse_optional_bool(args, "strict_concurrency", verify_opts.strict_concurrency, err)) {
        return make_tool_error(err);
    }

    std::optional<telos::VerifiedTelosModule> verified;
    const bool is_inline_text =
        trimmed_input.front() == '(' || trimmed_input.front() == ';' || trimmed_input.front() == '{';

    if (is_inline_text) {
        const auto dec = telos::decode_telos_auto(input);
        if (!dec.ok) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(dec.diagnostics);
            return make_tool_result(out, true);
        }
        auto ver = telos::TelosVerifier::verify(dec.value, verify_opts);
        if (!ver.ok || !ver.verified.has_value()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(ver.diagnostics);
            return make_tool_result(out, true);
        }
        verified = std::move(ver.verified);
    } else {
        // Strictly inherit server startup SealerConfig and forbid reading stdin ('-') in MCP mode.
        LoadedVerifiedModule loaded =
            load_and_verify_input(input, server_sealer_cfg, verify_opts, /*allow_stdin=*/false);
        if (!loaded.ok) {
            if (loaded.exit_code == 2) {
                OrderedJson out = OrderedJson::object();
                out["ok"] = false;
                out["diagnostics"] = diagnostics_to_json(loaded.diagnostics);
                return make_tool_result(out, true);
            }
            return make_tool_error(loaded.error);
        }
        verified = std::move(loaded.verified);
    }

    if (!mut_opts.fn_filter.empty() &&
        !has_matching_function(verified->module(), mut_opts.fn_filter)) {
        return make_tool_error("Unknown function filter '" + mut_opts.fn_filter +
                               "' (no matching function id or name in module)");
    }

    mut_opts.smt_timeout_ms = verify_opts.smt_timeout_ms;
    mut_opts.strict_taint = verify_opts.strict_taint;
    mut_opts.strict_typestate = verify_opts.strict_typestate;
    mut_opts.strict_concurrency = verify_opts.strict_concurrency;
    const CapturedMutationAuditResult cap =
        audit_mutations_jit_capturing_stdout(*verified, mut_opts, cg_opts);
    if (!cap.capture_ok) {
        return make_tool_error("Failed to capture JIT stdout during mutation audit: " +
                               cap.capture_error);
    }

    const OrderedJson out =
        mutation_report_to_json(cap.report, std::string_view(cap.captured_stdout));
    return make_tool_result(out, !cap.report.ok);
}

struct WarmWorkspaceEntry {
    std::unique_ptr<telos::TelosWorkspace> ws;
    dev_t store_dev = 0;
    ino_t store_ino = 0;
    bool has_store_stat = false;
};

using WarmWorkspaceMap = std::unordered_map<std::string, WarmWorkspaceEntry>;

bool stat_workspace_store_dir(const std::filesystem::path& root,
                              dev_t& dev_out,
                              ino_t& ino_out) noexcept {
    const std::filesystem::path db_dir = root / telos::kWorkspaceStateDirName / "l3kvg";
    struct stat st {};
    if (::stat(db_dir.c_str(), &st) != 0 || !S_ISDIR(st.st_mode)) {
        return false;
    }
    dev_out = st.st_dev;
    ino_out = st.st_ino;
    return true;
}

void evict_deleted_workspaces(WarmWorkspaceMap& open_workspaces) {
    std::error_code ec;
    for (auto it = open_workspaces.begin(); it != open_workspaces.end();) {
        const std::filesystem::path manifest_path =
            it->second.ws->root_dir() / telos::kWorkspaceManifestFilename;
        if (!std::filesystem::is_regular_file(manifest_path, ec)) {
            it = open_workspaces.erase(it);
        } else {
            ++it;
        }
    }
}

bool parse_ws_verify_opts(const Json& args, telos::TelosVerifyOptions& opts, std::string& err) {
    return parse_optional_bool(args, "strict_dead_branches", opts.strict_dead_branches, err) &&
           parse_optional_bool(args, "strict_dead_code", opts.strict_dead_code, err) &&
           parse_optional_bool(args, "require_path_complete", opts.require_path_complete_tests, err) &&
           parse_optional_bool(args, "strict_overflow_all", opts.verify_all_functions_overflow, err) &&
           parse_optional_bool(
               args, "strict_tautological_ensures", opts.strict_tautological_ensures, err) &&
           parse_optional_bool(args, "strict_taint", opts.strict_taint, err) &&
           parse_optional_bool(args, "strict_typestate", opts.strict_typestate, err) &&
           parse_optional_bool(args, "strict_concurrency", opts.strict_concurrency, err) &&
           parse_optional_bool(args, "auto_synth_invariants", opts.auto_synth_invariants, err);
}

bool parse_optional_string(const Json& args,
                           const char* key,
                           std::optional<std::string>& dst,
                           std::string& err) {
    if (!args.contains(key)) {
        return true;
    }
    if (!args[key].is_string()) {
        err = std::string("'") + key + "' must be a string";
        return false;
    }
    dst = args[key].get<std::string>();
    return true;
}

struct WarmWorkspaceLookup {
    telos::TelosWorkspace* ws = nullptr;
    std::string error;
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

WarmWorkspaceLookup get_or_open_warm_workspace(const Json& args,
                                               WarmWorkspaceMap& open_workspaces,
                                               bool force_rebuild) {
    WarmWorkspaceLookup out;
    // Evict any cached workspaces whose manifest was deleted on disk so l3kvg FDs never leak
    evict_deleted_workspaces(open_workspaces);

    if (!args.contains("workspace_dir") || !args["workspace_dir"].is_string() ||
        args["workspace_dir"].get<std::string>().empty()) {
        out.error = "Missing required non-empty string 'workspace_dir'";
        return out;
    }

    const std::filesystem::path start(args["workspace_dir"].get<std::string>());
    const auto found_root = telos::find_workspace_root(start);
    if (!found_root.has_value()) {
        out.error = "Could not locate '" + std::string(telos::kWorkspaceManifestFilename) +
                    "' from '" + start.string() + "'";
        return out;
    }

    std::error_code ec;
    const std::filesystem::path canon_root = std::filesystem::weakly_canonical(*found_root, ec);
    const std::string key = ec ? found_root->string() : canon_root.string();

    if (auto it = open_workspaces.find(key); it != open_workspaces.end()) {
        // Re-open cleanly if .telos_ws/l3kvg was removed OR replaced (st_dev/st_ino changed)!
        dev_t cur_dev = 0;
        ino_t cur_ino = 0;
        const bool store_alive =
            stat_workspace_store_dir(it->second.ws->root_dir(), cur_dev, cur_ino);
        const bool same_store =
            store_alive && it->second.has_store_stat &&
            cur_dev == it->second.store_dev && cur_ino == it->second.store_ino;
        if (!same_store) {
            open_workspaces.erase(it);
        } else {
            auto sr = it->second.ws->sync(force_rebuild);
            if (!sr.ok) {
                out.diagnostics = std::move(sr.diagnostics);
                out.error = out.diagnostics.empty() ? "Failed syncing workspace"
                                                    : out.diagnostics.front().message;
                return out;
            }
            out.ws = it->second.ws.get();
            return out;
        }
    }

    auto open_res = telos::TelosWorkspace::open(*found_root);
    if (!open_res.ok || !open_res.workspace) {
        out.error = open_res.error.empty() ? "Failed opening workspace" : open_res.error;
        out.diagnostics = std::move(open_res.diagnostics);
        return out;
    }
    if (force_rebuild) {
        auto sr = open_res.workspace->sync(/*force_rebuild=*/true);
        if (!sr.ok) {
            out.diagnostics = std::move(sr.diagnostics);
            out.error = out.diagnostics.empty() ? "Failed rebuilding workspace store"
                                                : out.diagnostics.front().message;
            return out;
        }
    }

    WarmWorkspaceEntry entry;
    entry.has_store_stat =
        stat_workspace_store_dir(open_res.workspace->root_dir(), entry.store_dev, entry.store_ino);
    entry.ws = std::move(open_res.workspace);
    auto [ins_it, _] = open_workspaces.emplace(key, std::move(entry));
    out.ws = ins_it->second.ws.get();
    return out;
}

OrderedJson tool_ws_status(const Json& args, WarmWorkspaceMap& open_workspaces) {
    bool rebuild = false;
    std::string err;
    if (!parse_optional_bool(args, "rebuild", rebuild, err)) {
        return make_tool_error(err);
    }

    WarmWorkspaceLookup lk = get_or_open_warm_workspace(args, open_workspaces, rebuild);
    if (!lk.ws) {
        if (!lk.diagnostics.empty()) {
            return make_tool_result(
                OrderedJson{{"ok", false},
                            {"error", lk.error},
                            {"diagnostics", diagnostics_to_json(lk.diagnostics)}},
                false);
        }
        return make_tool_error(lk.error);
    }

    return make_tool_result(
        workspace_status_to_json(lk.ws->status(), lk.ws->stored_symbols()), false);
}

OrderedJson tool_ws_verify(const Json& args, WarmWorkspaceMap& open_workspaces) {
    telos::TelosVerifyOptions verify_opts;
    std::string err;
    if (!parse_ws_verify_opts(args, verify_opts, err) ||
        !parse_graph_gate_opts(args, verify_opts, err)) {
        return make_tool_error(err);
    }

    WarmWorkspaceLookup lk = get_or_open_warm_workspace(args, open_workspaces, /*rebuild=*/false);
    if (!lk.ws) {
        if (!lk.diagnostics.empty()) {
            return make_tool_result(
                OrderedJson{{"ok", false},
                            {"error", lk.error},
                            {"diagnostics", diagnostics_to_json(lk.diagnostics)}},
                false);
        }
        return make_tool_error(lk.error);
    }

    const auto vo = lk.ws->verify(verify_opts);
    return make_tool_result(workspace_verify_outcome_to_json(vo), false);
}

OrderedJson tool_ws_patch(const Json& args, WarmWorkspaceMap& open_workspaces) {
    if (!args.contains("patch")) {
        return make_tool_error("telos_ws_patch requires 'patch'");
    }
    bool dry_run = false;
    telos::TelosVerifyOptions verify_opts;
    std::string err;
    if (!parse_optional_bool(args, "dry_run", dry_run, err) ||
        !parse_ws_verify_opts(args, verify_opts, err) ||
        !parse_graph_gate_opts(args, verify_opts, err)) {
        return make_tool_error(err);
    }

    WorkspacePatchDecodeResult dec;
    if (args["patch"].is_object()) {
        dec = decode_workspace_patch_json(args["patch"]);
    } else if (args["patch"].is_string()) {
        dec = decode_workspace_patch_text(args["patch"].get<std::string>());
    } else {
        return make_tool_error("'patch' must be a JSON object or JSON string");
    }
    if (!dec.ok) {
        if (!dec.diagnostics.empty()) {
            return make_tool_result(
                OrderedJson{{"ok", false},
                            {"committed", false},
                            {"dry_run", dry_run},
                            {"error", dec.error},
                            {"diagnostics", diagnostics_to_json(dec.diagnostics)}},
                false);
        }
        return make_tool_error(dec.error);
    }

    WarmWorkspaceLookup lk = get_or_open_warm_workspace(args, open_workspaces, /*rebuild=*/false);
    if (!lk.ws) {
        if (!lk.diagnostics.empty()) {
            return make_tool_result(
                OrderedJson{{"ok", false},
                            {"committed", false},
                            {"error", lk.error},
                            {"diagnostics", diagnostics_to_json(lk.diagnostics)}},
                false);
        }
        return make_tool_error(lk.error);
    }

    const auto po = lk.ws->apply_and_verify_patch(dec.patch, verify_opts, dry_run);
    return make_tool_result(workspace_patch_outcome_to_json(po), false);
}

OrderedJson tool_ws_build(const Json& args, WarmWorkspaceMap& open_workspaces) {
    WorkspaceBuildRequest req;
    req.capture_test_stdout = true;  // Critical: NEVER corrupt JSON-RPC stdout framing!

    std::string err;
    if (!parse_ws_verify_opts(args, req.verify_opts, err) ||
        !parse_optional_bool(args, "run_tests", req.run_tests, err) ||
        !parse_optional_cpu(args, req.cpu, err)) {
        return make_tool_error(err);
    }

    if (args.contains("opt_level")) {
        telos::OptLevel ol = telos::OptLevel::O2;
        if (!parse_mcp_opt_level(args, ol, err)) {
            return make_tool_error(err);
        }
        req.opt_level = ol;
    }
    if (args.contains("lto")) {
        bool lto_val = false;
        if (!parse_optional_bool(args, "lto", lto_val, err)) {
            return make_tool_error(err);
        }
        req.lto = lto_val;
    }

    std::optional<std::string> target_triple_opt;
    if (!parse_optional_string(args, "target_triple", target_triple_opt, err) ||
        !parse_optional_string(args, "emit_exe", req.emit_exe, err) ||
        !parse_optional_string(args, "emit_lib", req.emit_lib, err) ||
        !parse_optional_string(args, "emit_header", req.emit_header, err) ||
        !parse_optional_string(args, "depfile", req.depfile, err)) {
        return make_tool_error(err);
    }
    if (req.emit_exe.has_value() && req.emit_exe->empty()) {
        return make_tool_error("'emit_exe' must be a non-empty path string");
    }
    if (req.emit_lib.has_value() && req.emit_lib->empty()) {
        return make_tool_error("'emit_lib' must be a non-empty path string");
    }
    if (req.emit_header.has_value() && req.emit_header->empty()) {
        return make_tool_error("'emit_header' must be a non-empty path string");
    }
    if (req.depfile.has_value() && req.depfile->empty()) {
        return make_tool_error("'depfile' must be a non-empty path string");
    }
    if (target_triple_opt.has_value()) {
        req.target_triple = *target_triple_opt;
    }

    WarmWorkspaceLookup lk = get_or_open_warm_workspace(args, open_workspaces, /*rebuild=*/false);
    if (!lk.ws) {
        if (!lk.diagnostics.empty()) {
            return make_tool_result(
                OrderedJson{{"ok", false},
                            {"error", lk.error},
                            {"diagnostics", diagnostics_to_json(lk.diagnostics)}},
                false);
        }
        return make_tool_error(lk.error);
    }

    const WorkspaceBuildResult bres = build_workspace_with_cache(*lk.ws, req);
    if (!bres.ok && bres.exit_code == 1) {
        return make_tool_error(bres.error);
    }
    return make_tool_result(workspace_build_result_to_json(bres), false);
}

OrderedJson tool_ws_refactor(const Json& args, WarmWorkspaceMap& open_workspaces) {
    if (!args.contains("op") || !args["op"].is_string()) {
        return make_tool_error("telos_ws_refactor requires string 'op'");
    }
    const std::string op = args["op"].get<std::string>();

    bool dry_run = false;
    telos::TelosVerifyOptions verify_opts;
    std::string err;
    if (!parse_optional_bool(args, "dry_run", dry_run, err) ||
        !parse_ws_verify_opts(args, verify_opts, err) ||
        !parse_graph_gate_opts(args, verify_opts, err)) {
        return make_tool_error(err);
    }

    telos::RefactorRequest req;
    if (op == "rename_symbol") {
        std::optional<std::string> mod_name, sym, new_id, new_name;
        bool allow_export_c = false;
        if (!parse_optional_string(args, "module_name", mod_name, err) ||
            !parse_optional_string(args, "symbol_id_or_name", sym, err) ||
            !parse_optional_string(args, "new_id", new_id, err) ||
            !parse_optional_string(args, "new_name", new_name, err) ||
            !parse_optional_bool(args, "allow_export_c_rename", allow_export_c, err)) {
            return make_tool_error(err);
        }
        if (!mod_name.has_value() || mod_name->empty() || !sym.has_value() || sym->empty() ||
            ((!new_id.has_value() || new_id->empty()) &&
             (!new_name.has_value() || new_name->empty()))) {
            return make_tool_error(
                "rename_symbol requires 'module_name', 'symbol_id_or_name', and 'new_id'/'new_name'");
        }
        telos::RenameSymbolRequest r;
        r.module_name = *mod_name;
        r.symbol_id_or_name = *sym;
        r.new_id = new_id.value_or("");
        r.new_name = new_name.value_or("");
        r.allow_export_c_rename = allow_export_c;
        req = telos::RefactorRequest::make_rename(std::move(r));
    } else if (op == "move_symbol") {
        std::optional<std::string> from_mod, to_mod, sym;
        if (!parse_optional_string(args, "from_module", from_mod, err) ||
            !parse_optional_string(args, "to_module", to_mod, err) ||
            !parse_optional_string(args, "symbol_id_or_name", sym, err)) {
            return make_tool_error(err);
        }
        if (!from_mod.has_value() || from_mod->empty() || !to_mod.has_value() || to_mod->empty() ||
            !sym.has_value() || sym->empty()) {
            return make_tool_error(
                "move_symbol requires 'from_module', 'to_module', and 'symbol_id_or_name'");
        }
        telos::MoveSymbolRequest r;
        r.from_module = *from_mod;
        r.to_module = *to_mod;
        r.symbol_id_or_name = *sym;
        req = telos::RefactorRequest::make_move(std::move(r));
    } else if (op == "extract_function") {
        std::optional<std::string> mod_name, fn_id, new_fn_id, new_fn_name;
        std::optional<size_t> stmt_start, stmt_end;
        if (!parse_optional_string(args, "module_name", mod_name, err) ||
            !parse_optional_string(args, "fn_id", fn_id, err) ||
            !parse_optional_string(args, "new_fn_id", new_fn_id, err) ||
            !parse_optional_string(args, "new_fn_name", new_fn_name, err) ||
            !parse_optional_size_t(args, "stmt_start", stmt_start, err) ||
            !parse_optional_size_t(args, "stmt_end", stmt_end, err)) {
            return make_tool_error(err);
        }
        if (!mod_name.has_value() || mod_name->empty() || !fn_id.has_value() || fn_id->empty() ||
            !stmt_start.has_value() || !stmt_end.has_value() || !new_fn_id.has_value() ||
            new_fn_id->empty() || !new_fn_name.has_value() || new_fn_name->empty()) {
            return make_tool_error(
                "extract_function requires 'module_name', 'fn_id', 'stmt_start', 'stmt_end', "
                "'new_fn_id', and 'new_fn_name'");
        }
        telos::ExtractFunctionRequest r;
        r.module_name = *mod_name;
        r.fn_id = *fn_id;
        r.stmt_start = *stmt_start;
        r.stmt_end = *stmt_end;
        r.new_fn_id = *new_fn_id;
        r.new_fn_name = *new_fn_name;
        req = telos::RefactorRequest::make_extract(std::move(r));
    } else if (op == "inline_function") {
        std::optional<std::string> mod_name, target_fn_id, caller_fn_id;
        std::optional<size_t> call_site_index;
        bool remove_if_unused = true;
        if (!parse_optional_string(args, "module_name", mod_name, err) ||
            !parse_optional_string(args, "target_fn_id", target_fn_id, err) ||
            !parse_optional_string(args, "caller_fn_id", caller_fn_id, err) ||
            !parse_optional_size_t(args, "call_site_index", call_site_index, err) ||
            !parse_optional_bool(args, "remove_if_unused", remove_if_unused, err)) {
            return make_tool_error(err);
        }
        if (!mod_name.has_value() || mod_name->empty() || !target_fn_id.has_value() ||
            target_fn_id->empty()) {
            return make_tool_error("inline_function requires 'module_name' and 'target_fn_id'");
        }
        telos::InlineFunctionRequest r;
        r.module_name = *mod_name;
        r.target_fn_id = *target_fn_id;
        r.caller_fn_id = caller_fn_id.value_or("");
        r.call_site_index = call_site_index;
        r.remove_if_unused = remove_if_unused;
        req = telos::RefactorRequest::make_inline(std::move(r));
    } else if (op == "dead_code_elimination") {
        std::optional<std::string> mod_name;
        if (!parse_optional_string(args, "module_name", mod_name, err)) {
            return make_tool_error(err);
        }
        telos::DeadCodeElimRequest r;
        r.module_name = mod_name.value_or("");
        req = telos::RefactorRequest::make_dce(std::move(r));
    } else if (op == "modref_cluster") {
        std::optional<size_t> min_size;
        if (!parse_optional_size_t(args, "min_cluster_size", min_size, err)) {
            return make_tool_error(err);
        }
        if (min_size.has_value() && *min_size == 0) {
            return make_tool_error("'min_cluster_size' must be >= 1");
        }
        req = telos::RefactorRequest::make_modref_cluster(min_size.value_or(2));
    } else {
        return make_tool_error("Unknown refactor op '" + op + "'");
    }

    WarmWorkspaceLookup lk = get_or_open_warm_workspace(args, open_workspaces, /*rebuild=*/false);
    if (!lk.ws) {
        if (!lk.diagnostics.empty()) {
            return make_tool_result(
                OrderedJson{{"ok", false},
                            {"committed", false},
                            {"error", lk.error},
                            {"diagnostics", diagnostics_to_json(lk.diagnostics)}},
                false);
        }
        return make_tool_error(lk.error);
    }

    const auto ro = lk.ws->run_refactor(req, verify_opts, dry_run);
    return make_tool_result(workspace_refactor_outcome_to_json(ro), false);
}

OrderedJson tool_ws_run(const Json& args,
                        WarmWorkspaceMap& open_workspaces,
                        std::optional<std::string>& invalid_params_out) {
    // Reject unknown properties strictly (additionalProperties: false)
    for (auto it = args.begin(); it != args.end(); ++it) {
        const std::string& k = it.key();
        if (k != "workspace_dir" && k != "entry_module" && k != "entry_fn" &&
            k != "opt_level" && k != "cpu" && k != "strict_dead_branches" &&
            k != "strict_dead_code" && k != "require_path_complete" &&
            k != "strict_overflow_all" && k != "strict_tautological_ensures" &&
            k != "strict_taint" && k != "strict_typestate" && k != "strict_concurrency" &&
            k != "auto_synth_invariants") {
            invalid_params_out = "Unknown parameter '" + k + "' for telos_ws_run";
            return {};
        }
    }

    if (!args.contains("workspace_dir") || !args["workspace_dir"].is_string() ||
        args["workspace_dir"].get<std::string>().empty()) {
        invalid_params_out = "Invalid params: 'workspace_dir' must be a non-empty string";
        return {};
    }

    std::optional<std::string> entry_module_opt;
    std::optional<std::string> entry_fn_opt;
    telos::TelosVerifyOptions verify_opts;
    telos::CodegenOptions cg_opts;
    bool explicit_opt = false;
    std::string err;

    if (!parse_optional_string(args, "entry_module", entry_module_opt, err) ||
        !parse_optional_string(args, "entry_fn", entry_fn_opt, err) ||
        !parse_optional_cpu(args, cg_opts.cpu, err) ||
        !parse_ws_verify_opts(args, verify_opts, err)) {
        invalid_params_out = "Invalid params: " + err;
        return {};
    }
    if (entry_module_opt.has_value() && entry_module_opt->empty()) {
        invalid_params_out = "Invalid params: 'entry_module' must not be empty";
        return {};
    }
    if (entry_fn_opt.has_value() && entry_fn_opt->empty()) {
        invalid_params_out = "Invalid params: 'entry_fn' must not be empty";
        return {};
    }
    if (args.contains("opt_level")) {
        if (!parse_mcp_opt_level(args, cg_opts.opt_level, err)) {
            invalid_params_out = "Invalid params: " + err;
            return {};
        }
        explicit_opt = true;
    }

    const std::string entry_fn = entry_fn_opt.value_or("main");

    WarmWorkspaceLookup lk = get_or_open_warm_workspace(args, open_workspaces, /*rebuild=*/false);
    if (!lk.ws) {
        if (!lk.diagnostics.empty()) {
            return make_tool_result(
                OrderedJson{{"ok", false},
                            {"error", lk.error},
                            {"diagnostics", diagnostics_to_json(lk.diagnostics)}},
                false);
        }
        return make_tool_error(lk.error);
    }

    if (!explicit_opt && !lk.ws->manifest().build.opt_level.empty()) {
        if (!parse_opt_level(lk.ws->manifest().build.opt_level, cg_opts.opt_level,
                             /*cli_flag=*/false)) {
            return make_tool_error("Invalid manifest build.opt_level: '" +
                                   lk.ws->manifest().build.opt_level + "'");
        }
    }
    if (cg_opts.cpu.empty() && !lk.ws->manifest().build.cpu.empty()) {
        if (!is_valid_cpu_name(lk.ws->manifest().build.cpu)) {
            return make_tool_error("Invalid manifest build.cpu: '" +
                                   lk.ws->manifest().build.cpu + "'");
        }
        cg_opts.cpu = lk.ws->manifest().build.cpu;
    }

    const auto vo = lk.ws->verify(verify_opts);
    if (!vo.ok || !vo.verified.has_value()) {
        return make_tool_result(workspace_verify_outcome_to_json(vo), false);
    }

    const std::optional<std::string_view> em =
        entry_module_opt.has_value()
            ? std::optional<std::string_view>(*entry_module_opt)
            : std::nullopt;
    const WorkspaceEntryResolution resolved =
        resolve_workspace_entry_module(*vo.verified, em, entry_fn);
    if (!resolved.ok) {
        return make_tool_error(resolved.error);
    }

    const CapturedJitResult cap =
        run_workspace_jit_capturing_stdout(*vo.verified, resolved.entry_module, entry_fn, cg_opts);
    if (!cap.capture_ok) {
        return make_tool_error("Failed to capture JIT stdout: " + cap.capture_error);
    }

    OrderedJson out = OrderedJson::object();
    out["ok"] = cap.jit.ok;
    out["entry_module"] = resolved.entry_module;
    out["entry_fn"] = entry_fn;
    out["exit_value"] = cap.jit.exit_value;
    out["stdout"] = cap.captured_stdout;
    out["error"] = cap.jit.error;
    out["proof_cache_hits"] = vo.proof_cache_hits;
    out["proof_cache_misses"] = vo.proof_cache_misses;
    out["report"] = report_to_json(vo.report);
    out["diagnostics"] = OrderedJson::array();
    return make_tool_result(out, false);
}

OrderedJson tool_ws_lock(const Json& args,
                         WarmWorkspaceMap& open_workspaces,
                         std::optional<std::string>& invalid_params_out) {
    // Reject unknown properties strictly (additionalProperties: false)
    for (auto it = args.begin(); it != args.end(); ++it) {
        const std::string& k = it.key();
        if (k != "workspace_dir" && k != "check") {
            invalid_params_out = "Unknown parameter '" + k + "' for telos_ws_lock";
            return {};
        }
    }

    if (!args.contains("workspace_dir") || !args["workspace_dir"].is_string() ||
        args["workspace_dir"].get<std::string>().empty()) {
        invalid_params_out = "Invalid params: 'workspace_dir' must be a non-empty string";
        return {};
    }

    bool check_only = false;
    std::string err;
    if (!parse_optional_bool(args, "check", check_only, err)) {
        invalid_params_out = "Invalid params: " + err;
        return {};
    }

    WarmWorkspaceLookup lk = get_or_open_warm_workspace(args, open_workspaces, /*rebuild=*/false);
    if (!lk.ws) {
        if (!lk.diagnostics.empty()) {
            return make_tool_result(
                OrderedJson{{"ok", false},
                            {"check", check_only},
                            {"up_to_date", false},
                            {"written", false},
                            {"error", lk.error},
                            {"diagnostics", diagnostics_to_json(lk.diagnostics)}},
                false);
        }
        return make_tool_error(lk.error);
    }

    const telos::WorkspaceLockResult lres =
        check_only ? lk.ws->check_lockfile() : lk.ws->generate_lockfile(/*write_to_disk=*/true);
    return make_tool_result(workspace_lock_result_to_json(lres, check_only), false);
}

OrderedJson tool_explain_contracts(const Json& args,
                                   const SealerConfig& server_sealer_cfg,
                                   WarmWorkspaceMap& open_workspaces) {
    // Reject unknown properties strictly (additionalProperties: false)
    for (auto it = args.begin(); it != args.end(); ++it) {
        const std::string& k = it.key();
        if (k != "workspace_dir" && k != "module" && k != "input" && k != "source" &&
            k != "fn" && k != "include_private" && k != "with_mutations" &&
            k != "max_examples" && k != "max_rejected" && k != "max_mutants" &&
            k != "opt_level" && k != "cpu" && k != "strict_dead_branches" &&
            k != "strict_dead_code" && k != "require_path_complete" &&
            k != "strict_overflow_all" && k != "strict_tautological_ensures" &&
            k != "strict_taint" && k != "strict_typestate" && k != "strict_concurrency" &&
            k != "auto_synth_invariants") {
            return make_tool_error("Unknown parameter '" + k + "' for telos_explain_contracts");
        }
    }

    std::optional<std::string> workspace_dir_opt;
    std::optional<std::string> module_opt;
    std::optional<std::string> input_opt;
    std::optional<std::string> source_opt;
    std::optional<std::string> fn_opt;
    std::optional<size_t> max_examples_opt;
    std::optional<size_t> max_rejected_opt;

    telos::ContractExplainOptions explain_opts;
    telos::TelosVerifyOptions verify_opts;
    telos::CodegenOptions cg_opts;
    bool explicit_opt = false;
    std::string err;

    if (!parse_optional_string(args, "workspace_dir", workspace_dir_opt, err) ||
        !parse_optional_string(args, "module", module_opt, err) ||
        !parse_optional_string(args, "input", input_opt, err) ||
        !parse_optional_string(args, "source", source_opt, err) ||
        !parse_optional_string(args, "fn", fn_opt, err) ||
        !parse_optional_bool(args, "include_private", explain_opts.include_private, err) ||
        !parse_optional_bool(args, "with_mutations", explain_opts.with_mutations, err) ||
        !parse_optional_size_t(args, "max_examples", max_examples_opt, err) ||
        !parse_optional_size_t(args, "max_rejected", max_rejected_opt, err) ||
        !parse_optional_max_mutants(args, explain_opts.max_mutants_per_fn, err) ||
        !parse_optional_cpu(args, cg_opts.cpu, err) ||
        !parse_ws_verify_opts(args, verify_opts, err)) {
        return make_tool_error(err);
    }

    if (args.contains("opt_level")) {
        if (!parse_mcp_opt_level(args, cg_opts.opt_level, err)) {
            return make_tool_error(err);
        }
        explicit_opt = true;
    }

    if (max_examples_opt.has_value()) {
        if (*max_examples_opt > kMaxExplainExamplesUpperBound) {
            return make_tool_error("'max_examples' must be an integer in [0, " +
                                   std::to_string(kMaxExplainExamplesUpperBound) + "]");
        }
        explain_opts.max_valid_examples = *max_examples_opt;
    }
    if (max_rejected_opt.has_value()) {
        if (*max_rejected_opt > kMaxExplainExamplesUpperBound) {
            return make_tool_error("'max_rejected' must be an integer in [0, " +
                                   std::to_string(kMaxExplainExamplesUpperBound) + "]");
        }
        explain_opts.max_rejected_examples = *max_rejected_opt;
    }

    if (fn_opt.has_value()) {
        if (fn_opt->empty()) {
            return make_tool_error("'fn' must be a non-empty string");
        }
        explain_opts.fn_filter = *fn_opt;
    }
    if (module_opt.has_value() && module_opt->empty()) {
        return make_tool_error("'module' must be a non-empty string");
    }

    const bool has_ws = workspace_dir_opt.has_value();
    const bool has_input = input_opt.has_value();
    const bool has_source = source_opt.has_value();

    if (has_input && has_source) {
        return make_tool_error("Specify either 'input' or 'source', not both");
    }
    const bool has_single = has_input || has_source;
    if (has_ws && has_single) {
        return make_tool_error(
            "Specify either 'workspace_dir' (workspace mode) or 'input'/'source' (single-module mode), not both");
    }
    if (!has_ws && !has_single) {
        return make_tool_error(
            "telos_explain_contracts requires either 'workspace_dir' or 'input'/'source'");
    }
    if (!has_ws && module_opt.has_value()) {
        return make_tool_error("'module' is only valid when 'workspace_dir' is specified");
    }

    if (has_ws) {
        if (workspace_dir_opt->empty()) {
            return make_tool_error("'workspace_dir' must be a non-empty string");
        }
        WarmWorkspaceLookup lk =
            get_or_open_warm_workspace(args, open_workspaces, /*force_rebuild=*/false);
        if (!lk.ws) {
            if (!lk.diagnostics.empty()) {
                return make_tool_result(
                    OrderedJson{{"ok", false},
                                {"error", lk.error},
                                {"diagnostics", diagnostics_to_json(lk.diagnostics)}},
                    true);
            }
            return make_tool_error(lk.error);
        }

        if (!explicit_opt && !lk.ws->manifest().build.opt_level.empty()) {
            if (!parse_opt_level(lk.ws->manifest().build.opt_level, cg_opts.opt_level,
                                 /*cli_flag=*/false)) {
                return make_tool_error("Invalid manifest build.opt_level: '" +
                                       lk.ws->manifest().build.opt_level + "'");
            }
        }
        if (cg_opts.cpu.empty() && !lk.ws->manifest().build.cpu.empty()) {
            if (!is_valid_cpu_name(lk.ws->manifest().build.cpu)) {
                return make_tool_error("Invalid manifest build.cpu: '" +
                                       lk.ws->manifest().build.cpu + "'");
            }
            cg_opts.cpu = lk.ws->manifest().build.cpu;
        }
        {
            const auto& mb = lk.ws->manifest().build;
            cg_opts.jit_link_opts.link_libs.insert(
                cg_opts.jit_link_opts.link_libs.begin(), mb.link_libs.begin(), mb.link_libs.end());
            cg_opts.jit_link_opts.link_dirs.insert(
                cg_opts.jit_link_opts.link_dirs.begin(), mb.link_dirs.begin(), mb.link_dirs.end());
            cg_opts.jit_link_opts.pkg_config.insert(
                cg_opts.jit_link_opts.pkg_config.begin(), mb.pkg_config.begin(),
                mb.pkg_config.end());
            cg_opts.jit_link_opts.extra_objs.insert(
                cg_opts.jit_link_opts.extra_objs.begin(), mb.extra_objs.begin(),
                mb.extra_objs.end());
        }

        const auto vo = lk.ws->verify(verify_opts);
        if (!vo.ok || !vo.verified.has_value()) {
            return make_tool_result(workspace_verify_outcome_to_json(vo), true);
        }

        const std::string_view mod_filter =
            module_opt.has_value() ? std::string_view(*module_opt) : std::string_view{};
        const CapturedContractExplainResult cap = explain_workspace_contracts_jit_capturing_stdout(
            *vo.verified, mod_filter, explain_opts, cg_opts);
        if (!cap.capture_ok) {
            return make_tool_error("Failed to capture JIT stdout during contract explanation: " +
                                   cap.capture_error);
        }
        if (!cap.report.ok) {
            return make_tool_error(cap.report.error);
        }

        const nlohmann::json report_j = telos::contract_explanation_to_json(cap.report);
        const std::string markdown = telos::contract_explanation_to_markdown(cap.report);

        OrderedJson out = OrderedJson::object();
        out["ok"] = true;
        out["report"] = OrderedJson::parse(
            report_j.dump(-1, ' ', false, nlohmann::json::error_handler_t::replace));
        out["markdown"] = markdown;
        out["proof_cache_hits"] = vo.proof_cache_hits;
        out["proof_cache_misses"] = vo.proof_cache_misses;
        return make_tool_result(out, false);
    }

    // Single-module mode via 'input' or 'source'
    const std::string raw_input = has_input ? *input_opt : *source_opt;
    const std::string trimmed_input = trim_whitespace(raw_input);
    if (trimmed_input.empty()) {
        return make_tool_error("telos_explain_contracts requires non-empty 'input'/'source'");
    }

    std::optional<telos::VerifiedTelosModule> verified;
    const bool is_inline_text =
        trimmed_input.front() == '(' || trimmed_input.front() == ';' || trimmed_input.front() == '{';

    if (is_inline_text) {
        const auto dec = telos::decode_telos_auto(raw_input);
        if (!dec.ok) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(dec.diagnostics);
            return make_tool_result(out, true);
        }
        auto ver = telos::TelosVerifier::verify(dec.value, verify_opts);
        if (!ver.ok || !ver.verified.has_value()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(ver.diagnostics);
            return make_tool_result(out, true);
        }
        verified = std::move(ver.verified);
    } else {
        LoadedVerifiedModule loaded =
            load_and_verify_input(raw_input, server_sealer_cfg, verify_opts, /*allow_stdin=*/false);
        if (!loaded.ok) {
            if (loaded.exit_code == 2) {
                OrderedJson out = OrderedJson::object();
                out["ok"] = false;
                out["diagnostics"] = diagnostics_to_json(loaded.diagnostics);
                return make_tool_result(out, true);
            }
            return make_tool_error(loaded.error);
        }
        verified = std::move(loaded.verified);
    }

    if (!explain_opts.fn_filter.empty() &&
        !has_matching_function(verified->module(), explain_opts.fn_filter)) {
        return make_tool_error("Unknown function filter '" + explain_opts.fn_filter +
                               "' (no matching function id or name in module)");
    }

    const CapturedContractExplainResult cap =
        explain_module_contracts_jit_capturing_stdout(*verified, explain_opts, cg_opts);
    if (!cap.capture_ok) {
        return make_tool_error("Failed to capture JIT stdout during contract explanation: " +
                               cap.capture_error);
    }
    if (!cap.report.ok) {
        return make_tool_error(cap.report.error);
    }

    const nlohmann::json report_j = telos::contract_explanation_to_json(cap.report);
    const std::string markdown = telos::contract_explanation_to_markdown(cap.report);

    OrderedJson out = OrderedJson::object();
    out["ok"] = true;
    out["report"] = OrderedJson::parse(
        report_j.dump(-1, ' ', false, nlohmann::json::error_handler_t::replace));
    out["markdown"] = markdown;
    return make_tool_result(out, false);
}

OrderedJson tool_synth_invariants(const Json& args, WarmWorkspaceMap& open_workspaces) {
    // Reject unknown properties strictly (additionalProperties: false)
    for (auto it = args.begin(); it != args.end(); ++it) {
        const std::string& k = it.key();
        if (k != "workspace_dir" && k != "module" && k != "input" && k != "source" &&
            k != "write" && k != "timeout_ms" && k != "strict_dead_branches" &&
            k != "strict_dead_code" && k != "require_path_complete" &&
            k != "strict_overflow_all" && k != "strict_tautological_ensures" &&
            k != "strict_taint" && k != "strict_typestate" && k != "strict_concurrency") {
            return make_tool_error("Unknown parameter '" + k + "' for telos_synth_invariants");
        }
    }

    std::optional<std::string> workspace_dir_opt;
    std::optional<std::string> module_opt;
    std::optional<std::string> input_opt;
    std::optional<std::string> source_opt;
    bool write_back = false;
    std::optional<size_t> timeout_ms_opt;
    telos::TelosVerifyOptions verify_opts;
    std::string err;

    if (!parse_optional_string(args, "workspace_dir", workspace_dir_opt, err) ||
        !parse_optional_string(args, "module", module_opt, err) ||
        !parse_optional_string(args, "input", input_opt, err) ||
        !parse_optional_string(args, "source", source_opt, err) ||
        !parse_optional_bool(args, "write", write_back, err) ||
        !parse_optional_size_t(args, "timeout_ms", timeout_ms_opt, err) ||
        !parse_ws_verify_opts(args, verify_opts, err)) {
        return make_tool_error(err);
    }

    size_t timeout_ms = 2000;
    if (timeout_ms_opt.has_value()) {
        if (*timeout_ms_opt > kMaxSynthTimeoutMs) {
            return make_tool_error("'timeout_ms' must be an integer in [0, " +
                                   std::to_string(kMaxSynthTimeoutMs) + "]");
        }
        timeout_ms = *timeout_ms_opt;
    }

    if (module_opt.has_value() && module_opt->empty()) {
        return make_tool_error("'module' must be a non-empty string");
    }

    const bool has_ws = workspace_dir_opt.has_value();
    const bool has_input = input_opt.has_value();
    const bool has_source = source_opt.has_value();
    if (has_input && has_source) {
        return make_tool_error("Specify either 'input' or 'source', not both");
    }
    const bool has_single = has_input || has_source;
    if (has_ws && has_single) {
        return make_tool_error(
            "Specify either 'workspace_dir' (workspace mode) or 'input'/'source' "
            "(single-module mode), not both");
    }
    if (!has_ws && !has_single) {
        return make_tool_error(
            "telos_synth_invariants requires either 'workspace_dir' or 'input'/'source'");
    }
    if (!has_ws && module_opt.has_value()) {
        return make_tool_error("'module' is only valid when 'workspace_dir' is specified");
    }

    verify_opts.auto_synth_invariants = true;
    verify_opts.synth_timeout_ms = static_cast<unsigned>(timeout_ms);

    if (has_ws) {
        if (workspace_dir_opt->empty()) {
            return make_tool_error("'workspace_dir' must be a non-empty string");
        }
        WarmWorkspaceLookup lk =
            get_or_open_warm_workspace(args, open_workspaces, /*force_rebuild=*/false);
        if (!lk.ws) {
            if (!lk.diagnostics.empty()) {
                return make_tool_result(
                    OrderedJson{{"ok", false},
                                {"written", false},
                                {"modules_updated", OrderedJson::array()},
                                {"loops_synthesized", 0},
                                {"synthesized_invariants", OrderedJson::array()},
                                {"error", lk.error},
                                {"diagnostics", diagnostics_to_json(lk.diagnostics)}},
                    false);
            }
            return make_tool_error(lk.error);
        }

        const std::optional<std::string_view> mod_sv =
            module_opt.has_value() ? std::optional<std::string_view>(*module_opt) : std::nullopt;
        const WorkspaceSynthInvariantsResult res =
            run_workspace_synth_invariants(*lk.ws, mod_sv, write_back, verify_opts);
        if (!res.ok && res.exit_code == 1) {
            return make_tool_error(res.error);
        }
        return make_tool_result(workspace_synth_invariants_result_to_json(res), false);
    }

    // Single-module mode via 'input' or 'source'
    const std::string raw_input = has_input ? *input_opt : *source_opt;
    const std::string trimmed_input = trim_whitespace(raw_input);
    if (trimmed_input.empty()) {
        return make_tool_error("telos_synth_invariants requires non-empty 'input'/'source'");
    }

    const bool is_inline_text =
        trimmed_input.front() == '(' || trimmed_input.front() == ';' || trimmed_input.front() == '{';
    if (write_back && is_inline_text) {
        return make_tool_error(
            "'write: true' in single-module mode requires 'input'/'source' to be a file path");
    }

    std::string source_text;
    bool is_sexpr = true;
    if (is_inline_text) {
        source_text = raw_input;
        is_sexpr = looks_like_sexpr_text(source_text);
    } else {
        const ReadResult rr =
            read_file_bounded(raw_input, telos::kMaxWireBytes, /*allow_stdin=*/false);
        if (!rr.ok) {
            return make_tool_error(rr.error);
        }
        source_text.assign(reinterpret_cast<const char*>(rr.bytes.data()), rr.bytes.size());
        is_sexpr = has_extension_ci(raw_input, ".telos") || has_extension_ci(raw_input, ".sexpr") ||
                   (!has_extension_ci(raw_input, ".json") && looks_like_sexpr_text(source_text));
    }

    const auto dec = telos::decode_telos_auto(source_text);
    if (!dec.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["written"] = false;
        out["loops_synthesized"] = 0;
        out["synthesized_invariants"] = OrderedJson::array();
        out["updated_source"] = "";
        out["diagnostics"] = diagnostics_to_json(dec.diagnostics);
        return make_tool_result(out, false);
    }

    const auto ver = telos::TelosVerifier::verify(dec.value, verify_opts);
    if (!ver.ok || !ver.verified.has_value()) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["written"] = false;
        out["loops_synthesized"] = 0;
        out["synthesized_invariants"] = OrderedJson::array();
        out["updated_source"] = "";
        out["diagnostics"] = diagnostics_to_json(ver.diagnostics);
        return make_tool_result(out, false);
    }

    const auto& synth = ver.report.synthesized_invariants;
    telos::TelosModule final_mod = dec.value;
    bool written = false;

    if (!synth.empty()) {
        final_mod = telos::InvariantSynthesizer::apply_synthesized_invariants(dec.value, synth);

        // Fail-closed re-verification gate WITHOUT runtime synthesis (zero disk mutations on failure!)
        telos::TelosVerifyOptions strict_no_synth = verify_opts;
        strict_no_synth.auto_synth_invariants = false;
        const auto recheck = telos::TelosVerifier::verify(final_mod, strict_no_synth);
        if (!recheck.ok || !recheck.verified.has_value()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["written"] = false;
            out["loops_synthesized"] = synth.size();
            out["synthesized_invariants"] = synthesized_invariants_to_json(synth);
            out["updated_source"] = "";
            out["error"] =
                "Fail-closed re-verification without invariant synthesis failed; file untouched";
            out["diagnostics"] = diagnostics_to_json(recheck.diagnostics);
            return make_tool_result(out, false);
        }
    }

    const std::string updated_source =
        is_sexpr ? telos::encode_sexpr(final_mod) : telos::encode_json(final_mod);

    if (write_back && !synth.empty()) {
        const auto wres = telos::write_file_atomic(std::filesystem::path(raw_input), updated_source);
        if (!wres.ok) {
            return make_tool_error(wres.error);
        }
        written = true;
    }

    OrderedJson out = OrderedJson::object();
    out["ok"] = true;
    out["written"] = written;
    out["loops_synthesized"] = synth.size();
    out["synthesized_invariants"] = synthesized_invariants_to_json(synth);
    out["updated_source"] = updated_source;
    out["diagnostics"] = OrderedJson::array();
    return make_tool_result(out, false);
}

OrderedJson handle_tool_call(const std::string& name,
                             const Json& args,
                             const dendron::synth::IBundleSealer* sealer,
                             const std::string& sealer_error,
                             const SealerConfig& server_sealer_cfg,
                             WarmWorkspaceMap& open_workspaces,
                             bool& unknown_tool_out,
                             std::optional<std::string>& invalid_params_out) {
    unknown_tool_out = false;
    invalid_params_out.reset();
    if (!args.is_object()) {
        if (name == "telos_ws_run" || name == "telos_ws_lock") {
            invalid_params_out = "Invalid params: tool 'arguments' must be a JSON object";
            return {};
        }
        return make_tool_error("Tool 'arguments' must be a JSON object");
    }

    if (name == "telos_get_schema") {
        return tool_get_schema(args);
    }
    if (name == "telos_convert_format") {
        return tool_convert_format(args);
    }
    if (name == "telos_verify") {
        return tool_verify(args, sealer, sealer_error);
    }
    if (name == "telos_patch_and_verify") {
        return tool_patch_and_verify(args);
    }
    if (name == "telos_run_jit") {
        return tool_run_jit(args);
    }
    if (name == "telos_build_native") {
        return tool_build_native(args);
    }
    if (name == "telos_inspect_graph") {
        return tool_inspect_graph(args);
    }
    if (name == "telos_run_tests") {
        return tool_run_tests(args);
    }
    if (name == "telos_synth_tests") {
        return tool_synth_tests(args);
    }
    if (name == "telos_mutate_audit") {
        return tool_mutate_audit(args, server_sealer_cfg);
    }
    if (name == "telos_ws_status") {
        return tool_ws_status(args, open_workspaces);
    }
    if (name == "telos_ws_verify") {
        return tool_ws_verify(args, open_workspaces);
    }
    if (name == "telos_ws_patch") {
        return tool_ws_patch(args, open_workspaces);
    }
    if (name == "telos_ws_build") {
        return tool_ws_build(args, open_workspaces);
    }
    if (name == "telos_ws_refactor") {
        return tool_ws_refactor(args, open_workspaces);
    }
    if (name == "telos_ws_run") {
        return tool_ws_run(args, open_workspaces, invalid_params_out);
    }
    if (name == "telos_ws_lock") {
        return tool_ws_lock(args, open_workspaces, invalid_params_out);
    }
    if (name == "telos_explain_contracts") {
        return tool_explain_contracts(args, server_sealer_cfg, open_workspaces);
    }
    if (name == "telos_synth_invariants") {
        return tool_synth_invariants(args, open_workspaces);
    }

    unknown_tool_out = true;
    return {};
}

}  // namespace

int run_mcp_stdio(const SealerConfig& sealer_cfg) {
    // Resolve sealer upfront: conflicting flags or explicit invalid --key-file fail fast;
    // missing key still allows read-only tools while telos_verify fails closed.
    const ResolvedSealer sr = resolve_sealer(sealer_cfg, /*required=*/false);
    if (!sr.ok) {
        std::cerr << "Error: " << sr.error << "\n";
        return 1;
    }

    // Ignore SIGPIPE so closed client stdout breaks cleanly instead of terminating the process
    std::signal(SIGPIPE, SIG_IGN);

    BoundedLineReader reader(STDIN_FILENO, kMaxMcpLineBytes);
    std::string line;
    WarmWorkspaceMap open_workspaces;

    for (;;) {
        const LineReadStatus st = reader.read_line(line);
        if (st == LineReadStatus::Eof) {
            break;
        }
        if (st == LineReadStatus::IoError) {
            std::cerr << "MCP stdio read error: " << std::strerror(errno) << "\n";
            return 1;
        }
        if (st == LineReadStatus::LineTooLong) {
            if (!send_rpc_error(Json(nullptr), -32600,
                                "Invalid Request: line exceeds 1 MiB limit")) {
                break;
            }
            continue;
        }

        if (trim_whitespace(line).empty()) {
            continue;
        }

        if (!check_mcp_json_nesting(line, kMaxMcpJsonNestingDepth)) {
            if (!send_rpc_error(Json(nullptr), -32600,
                                "Invalid Request: JSON nesting depth exceeds limit")) {
                break;
            }
            continue;
        }

        const Json req = Json::parse(line, nullptr, false);
        if (req.is_discarded()) {
            if (!send_rpc_error(Json(nullptr), -32700, "Parse error: invalid JSON")) {
                break;
            }
            continue;
        }
        if (!req.is_object()) {
            if (!send_rpc_error(Json(nullptr), -32600, "Invalid Request: expected JSON object")) {
                break;
            }
            continue;
        }

        const bool has_id = req.contains("id");
        const Json id = has_id ? req["id"] : Json(nullptr);

        if (!req.contains("jsonrpc") || !req["jsonrpc"].is_string() ||
            req["jsonrpc"].get<std::string>() != "2.0" || !req.contains("method") ||
            !req["method"].is_string()) {
            const Json err_id = has_id ? id : Json(nullptr);
            if (!send_rpc_error(err_id, -32600,
                                "Invalid Request: missing jsonrpc '2.0' or method")) {
                break;
            }
            continue;
        }

        const std::string method = req["method"].get<std::string>();
        const Json params = req.contains("params") ? req["params"] : Json::object();

        // Notifications have no id and MUST NOT produce a response
        if (!has_id) {
            continue;
        }

        bool write_ok = true;
        try {
            if (method == "initialize") {
                OrderedJson result = OrderedJson::object();
                result["protocolVersion"] = "2024-11-05";
                result["capabilities"] = OrderedJson{
                    {"tools", OrderedJson::object()},
                    {"resources", OrderedJson::object()},
                };
                result["serverInfo"] = OrderedJson{
                    {"name", "telos"},
                    {"version", kTelosVersion},
                };
                write_ok = send_rpc_result(id, std::move(result));
            } else if (method == "ping") {
                write_ok = send_rpc_result(id, OrderedJson::object());
            } else if (method == "resources/list") {
                write_ok = send_rpc_result(id, build_resources_list());
            } else if (method == "resources/read") {
                if (!params.is_object() || !params.contains("uri") || !params["uri"].is_string()) {
                    write_ok = send_rpc_error(id, -32602, "Invalid params: 'uri' string is required");
                } else {
                    const std::string uri = params["uri"].get<std::string>();
                    if (uri == "telos://schema") {
                        OrderedJson res = OrderedJson::object();
                        res["contents"] = OrderedJson::array({
                            OrderedJson{
                                {"uri", uri},
                                {"mimeType", "application/schema+json"},
                                {"text", telos::build_telos_json_schema()},
                            },
                        });
                        write_ok = send_rpc_result(id, std::move(res));
                    } else if (uri == "telos://sexpr-grammar") {
                        OrderedJson res = OrderedJson::object();
                        res["contents"] = OrderedJson::array({
                            OrderedJson{
                                {"uri", uri},
                                {"mimeType", "text/plain"},
                                {"text", telos::sexpr_grammar_spec()},
                            },
                        });
                        write_ok = send_rpc_result(id, std::move(res));
                    } else {
                        write_ok = send_rpc_error(id, -32602, "Unknown resource URI: " + uri);
                    }
                }
            } else if (method == "tools/list") {
                write_ok = send_rpc_result(id, build_tools_list());
            } else if (method == "tools/call") {
                if (!params.is_object() || !params.contains("name") || !params["name"].is_string()) {
                    write_ok =
                        send_rpc_error(id, -32602, "Invalid params: tool 'name' string is required");
                } else {
                    const std::string tool_name = params["name"].get<std::string>();
                    const Json tool_args =
                        params.contains("arguments") ? params["arguments"] : Json::object();

                    bool unknown_tool = false;
                    std::optional<std::string> invalid_params_err;
                    OrderedJson tool_res = handle_tool_call(
                        tool_name, tool_args, sr.sealer.get(), sr.error, sealer_cfg,
                        open_workspaces, unknown_tool, invalid_params_err);
                    if (unknown_tool) {
                        write_ok = send_rpc_error(id, -32602, "Unknown tool: " + tool_name);
                    } else if (invalid_params_err.has_value()) {
                        write_ok = send_rpc_error(id, -32602, *invalid_params_err);
                    } else {
                        write_ok = send_rpc_result(id, std::move(tool_res));
                    }
                }
            } else {
                write_ok = send_rpc_error(id, -32601, "Method not found: " + method);
            }
        } catch (const std::exception& ex) {
            std::cerr << "MCP internal error handling '" << method << "': " << ex.what() << "\n";
            write_ok = send_rpc_error(id, -32603, std::string("Internal error: ") + ex.what());
        }

        if (!write_ok) {
            break;
        }
    }

    return 0;
}

}  // namespace telos::cli
