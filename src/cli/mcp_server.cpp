#include "mcp_server.hpp"

#include "telos/codec.hpp"
#include "telos/graph_lower.hpp"
#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/mutator.hpp"
#include "telos/synth_profile.hpp"
#include "telos/verifier.hpp"

#include "dendron/synth.hpp"

#include <cerrno>
#include <csignal>
#include <cstring>
#include <exception>
#include <filesystem>
#include <iostream>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unistd.h>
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
         "Return the canonical Telos IR v1 JSON Schema or lossless S-expression grammar specification."},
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
         "Z3 SMT contracts/loops/overflow/slice-bounds + test soundness + optional zero-SpecAmbiguity "
         "mutation gate, and seal a cryptographically verifiable ExecutableBundle (telos.ir.v1)."},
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
                  {"strict_dead_branches", {{"type", "boolean"}, {"default", true}}},
                  {"strict_dead_code", {{"type", "boolean"}, {"default", true}}},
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
                  {"key_file", {{"type", "string"}}},
                  {"key_id", {{"type", "string"}}},
                  {"allow_unkeyed", {{"type", "boolean"}}},
              }},
             {"required", OrderedJson::array({"input"})},
             {"additionalProperties", false},
         }},
    });

    return OrderedJson{{"tools", std::move(tools)}};
}

OrderedJson build_resources_list() {
    OrderedJson resources = OrderedJson::array({
        OrderedJson{
            {"uri", "telos://schema"},
            {"name", "Telos IR v1 JSON Schema"},
            {"description", "Draft-2020-12 JSON Schema for canonical TelosModule (telos.ir.v1)"},
            {"mimeType", "application/schema+json"},
        },
        OrderedJson{
            {"uri", "telos://sexpr-grammar"},
            {"name", "Telos IR v0.3 S-Expression Grammar"},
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

bool parse_mcp_opt_level(const Json& args, telos::OptLevel& dst, std::string& err) {
    if (!args.contains("opt_level") || args["opt_level"].is_null()) {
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
    if (!args.contains("cpu") || args["cpu"].is_null()) {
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
    if (!args.contains("max_mutants") || args["max_mutants"].is_null()) {
        return true;
    }
    if (!args["max_mutants"].is_number_integer()) {
        err = "'max_mutants' must be an integer in [1, " +
              std::to_string(kMaxMutantsUpperBound) + "]";
        return false;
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
        !parse_optional_bool(
            args, "require_zero_spec_ambiguity", verify_opts.require_zero_spec_ambiguity, err) ||
        !parse_optional_max_mutants(args, max_mutants, err) ||
        !parse_mcp_opt_level(args, cg_opts.opt_level, err) ||
        !parse_optional_cpu(args, cg_opts.cpu, err)) {
        return make_tool_error(err);
    }

    telos::TelosVerificationReport report;
    dendron::synth::SynthesisRegistry registry;
    telos::register_telos_synth_profile(
        registry,
        verify_opts,
        [&report](const telos::TelosVerificationReport& r) { report = r; });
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
        out["diagnostics"] = diagnostics_to_json(synth_res.diagnostics);
        return make_tool_result(out, false);
    }

    std::optional<OrderedJson> mutation_audit_json;
    if (verify_opts.require_zero_spec_ambiguity) {
        const auto dec = telos::decode_telos_auto(input);
        if (!dec.ok) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(dec.diagnostics);
            return make_tool_result(out, true);
        }
        const auto ver = telos::TelosVerifier::verify(dec.value, verify_opts);
        if (!ver.ok || !ver.verified.has_value()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(ver.diagnostics);
            return make_tool_result(out, true);
        }

        telos::MutationAuditOptions mut_opts;
        mut_opts.max_mutants_per_fn = max_mutants;
        mut_opts.smt_timeout_ms = verify_opts.smt_timeout_ms;
        mut_opts.fail_on_ambiguity = true;

        const CapturedMutationAuditResult mut_cap =
            audit_mutations_jit_capturing_stdout(*ver.verified, mut_opts, cg_opts);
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
    if (!parse_optional_bool(args, "strict_dead_branches", verify_opts.strict_dead_branches, err) ||
        !parse_optional_bool(args, "strict_dead_code", verify_opts.strict_dead_code, err)) {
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
    if (args.contains("fn_id") && !args["fn_id"].is_null()) {
        if (!args["fn_id"].is_string()) {
            return make_tool_error("'fn_id' must be a string");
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

    telos::MutationAuditOptions mut_opts;
    if (args.contains("fn_id") && !args["fn_id"].is_null()) {
        if (!args["fn_id"].is_string()) {
            return make_tool_error("'fn_id' must be a string");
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
        !parse_optional_bool(args, "strict_typestate", verify_opts.strict_typestate, err)) {
        return make_tool_error(err);
    }

    SealerConfig effective_sealer = server_sealer_cfg;
    bool has_override_sealer = false;
    if (args.contains("key_file") && !args["key_file"].is_null()) {
        if (!args["key_file"].is_string() || args["key_file"].get<std::string>().empty()) {
            return make_tool_error("'key_file' must be a non-empty string");
        }
        if (!has_override_sealer) {
            effective_sealer = SealerConfig{};
            has_override_sealer = true;
        }
        effective_sealer.key_file = args["key_file"].get<std::string>();
    }
    if (args.contains("key_id") && !args["key_id"].is_null()) {
        if (!args["key_id"].is_string() || args["key_id"].get<std::string>().empty()) {
            return make_tool_error("'key_id' must be a non-empty string");
        }
        effective_sealer.key_id = args["key_id"].get<std::string>();
    }
    if (args.contains("allow_unkeyed") && !args["allow_unkeyed"].is_null()) {
        if (!args["allow_unkeyed"].is_boolean()) {
            return make_tool_error("'allow_unkeyed' must be a boolean");
        }
        const bool au = args["allow_unkeyed"].get<bool>();
        if (au && !has_override_sealer) {
            effective_sealer.key_file.reset();
        }
        effective_sealer.allow_unkeyed = au;
    }
    if (effective_sealer.key_file.has_value() && effective_sealer.allow_unkeyed) {
        return make_tool_error("Cannot specify both 'key_file' and 'allow_unkeyed'");
    }

    std::optional<telos::VerifiedTelosModule> verified;
    const std::span<const uint8_t> raw_bytes(
        reinterpret_cast<const uint8_t*>(input.data()), input.size());
    std::error_code ec;
    const bool is_inline_text = looks_like_text_telos(raw_bytes);
    const bool is_file_path =
        !is_inline_text && !input.empty() && std::filesystem::is_regular_file(input, ec) && !ec;

    if (is_file_path) {
        LoadedVerifiedModule loaded = load_and_verify_input(input, effective_sealer, verify_opts);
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
    } else {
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
    }

    if (!mut_opts.fn_filter.empty() &&
        !has_matching_function(verified->module(), mut_opts.fn_filter)) {
        return make_tool_error("Unknown function filter '" + mut_opts.fn_filter +
                               "' (no matching function id or name in module)");
    }

    mut_opts.smt_timeout_ms = verify_opts.smt_timeout_ms;
    const CapturedMutationAuditResult cap =
        audit_mutations_jit_capturing_stdout(*verified, mut_opts, cg_opts);
    if (!cap.capture_ok) {
        return make_tool_error("Failed to capture JIT stdout during mutation audit: " +
                               cap.capture_error);
    }

    OrderedJson report_json = mutation_report_to_json(cap.report);
    OrderedJson out = OrderedJson::object();
    out["ok"] = report_json["ok"];
    out["total_mutants"] = report_json["total_mutants"];
    out["equivalent_mutants"] = report_json["equivalent_mutants"];
    out["killed_by_contract"] = report_json["killed_by_contract"];
    out["killed_by_test"] = report_json["killed_by_test"];
    out["survived_ambiguities"] = report_json["survived_ambiguities"];
    out["mutation_score_pct"] = report_json["mutation_score_pct"];
    out["contract_weaknesses"] = std::move(report_json["contract_weaknesses"]);
    out["spec_ambiguities"] = std::move(report_json["spec_ambiguities"]);
    out["stdout"] = cap.captured_stdout;
    out["diagnostics"] = std::move(report_json["diagnostics"]);

    const bool is_err = !cap.report.ok || !cap.capture_ok;
    return make_tool_result(out, is_err);
}

OrderedJson handle_tool_call(const std::string& name,
                             const Json& args,
                             const dendron::synth::IBundleSealer* sealer,
                             const std::string& sealer_error,
                             const SealerConfig& server_sealer_cfg,
                             bool& unknown_tool_out) {
    unknown_tool_out = false;
    if (!args.is_object()) {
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
                    OrderedJson tool_res = handle_tool_call(
                        tool_name, tool_args, sr.sealer.get(), sr.error, sealer_cfg, unknown_tool);
                    if (unknown_tool) {
                        write_ok = send_rpc_error(id, -32602, "Unknown tool: " + tool_name);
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
