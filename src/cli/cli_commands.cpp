#include "cli_commands.hpp"

#include "cli_common.hpp"

#include "telos/codec.hpp"
#include "telos/invariant_synth.hpp"
#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/mutator.hpp"
#include "telos/synth_profile.hpp"
#include "telos/verifier.hpp"

#include "dendron/synth.hpp"

#include <cstdio>
#include <filesystem>
#include <iostream>
#include <optional>
#include <span>
#include <string>
#include <string_view>

namespace telos::cli {

// ============================================================================
// CLI Usage Help
// ============================================================================

void print_usage(std::ostream& os) {
    os << "telos " << kTelosVersion << " — Zero-Human-Review AST-to-LLVM Synthesis Compiler\n\n"
       << "Usage:\n"
       << "  telos schema [--format json-schema|sexpr-spec]\n"
       << "  telos fmt --input <file|-> --to json|sexpr|lite3 [--out <file>]\n"
       << "  telos verify --input <file|-> [--json] [--author <id>] [--key-file <path> | --allow-unkeyed]\n"
       << "               [--key-id <id>] [--out <bundle.l3b>]\n"
       << "               [--require-path-complete] [--require-zero-spec-ambiguity]\n"
       << "               [--max-mutants <1..128>] [-O0|-O2|-O3] [--cpu <name>]\n"
       << "               [--strict-overflow-all] [--no-strict-tautological-ensures]\n"
       << "               [--no-strict-taint] [--no-strict-typestate] [--no-strict-concurrency]\n"
       << "               [--no-strict-dead-branches] [--no-strict-dead-code] [--no-synth-invariants]\n"
       << "               [--no-constant-time] [--no-mutual-recursion] [--no-lock-hazards]\n"
       << "               [--strict-lock-blocking] [--strict-lock-alloc] [--strict-hot-loops]\n"
       << "               [--max-stack-depth <N>] [--max-coupling <N>]\n"
       << "  telos patch --base <file> --patch <file> [--to json|sexpr] [--out <file>]\n"
       << "              [--no-strict-taint] [--no-strict-typestate] [--no-strict-concurrency]\n"
       << "              [--no-strict-dead-branches] [--no-strict-dead-code] [--no-synth-invariants]\n"
       << "  telos run --input <file|bundle.l3b> [--fn main] [--key-file <path> | --allow-unkeyed]\n"
       << "            [--key-id <id>] [-O0|-O2|-O3] [--cpu <name>] [--no-strict-concurrency]\n"
       << "            [--no-synth-invariants]\n"
       << "  telos build --input <file|bundle.l3b> [--out|--emit-exe <bin>] [--emit-ir <out.ll>]\n"
       << "              [--emit-obj <out.o>] [--emit-header|--header <out.h>] [--target <triple>]\n"
       << "              [-O0|-O2|-O3] [--cpu <name>] [--no-strict-concurrency] [--no-synth-invariants]\n"
       << "              [--key-file <path> | --allow-unkeyed] [--key-id <id>]\n"
       << "  telos test --input <file|bundle.l3b> [--require-path-complete] [--strict-overflow-all]\n"
       << "             [--no-strict-concurrency] [--no-synth-invariants]\n"
       << "             [--key-file <path> | --allow-unkeyed] [--key-id <id>] [-O0|-O2|-O3] [--cpu <name>]\n"
       << "  telos synth-tests --input <file> [--fn <symbol_id>] [--out <file>]\n"
       << "                    [--to sexpr|json] [-O0|-O2|-O3] [--cpu <name>] [--no-strict-concurrency]\n"
       << "  telos synth-invariants --input <file.telos|.json> [--write] [--timeout-ms <N>] [--json]\n"
       << "  telos mutate --input <file|bundle.l3b> [--fn <symbol_id>] [--max-mutants <1..128>]\n"
       << "               [--fail-on-ambiguity] [-O0|-O2|-O3] [--cpu <name>] [--no-strict-concurrency]\n"
       << "               [--key-file <path> | --allow-unkeyed] [--key-id <id>]\n"
       << "  telos explain --input <file.telos|.json|bundle.l3b> [--fn <name_or_id>] [--include-private]\n"
       << "                [--with-mutations] [--max-examples <0..64>] [--max-rejected <0..64>]\n"
       << "                [--max-mutants <1..128>] [--json | --markdown]\n"
       << "  telos ws <init|sync|status|verify|build|run|test|patch|refactor|lock|explain|synth-invariants> [--dir <path>] [options]\n"
       << "  telos [mcp] --stdio [--key-file <path> | --allow-unkeyed] [--key-id <id>]\n";
}

// ============================================================================
// Subcommand 1: telos schema
// ============================================================================

int cmd_schema(int argc, char** argv) {
    std::string format = "json-schema";
    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--format") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --format requires an argument\n";
                return 1;
            }
            format = argv[++i];
        } else if (arg == "-h" || arg == "--help") {
            print_usage(std::cout);
            return 0;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'schema'\n";
            return 1;
        }
    }

    if (format == "json-schema") {
        std::cout << telos::build_telos_json_schema() << "\n";
        return 0;
    }
    if (format == "sexpr-spec") {
        std::cout << telos::sexpr_grammar_spec();
        if (!telos::sexpr_grammar_spec().empty() && telos::sexpr_grammar_spec().back() != '\n') {
            std::cout << "\n";
        }
        return 0;
    }

    std::cerr << "Error: unknown schema format '" << format
              << "' (expected 'json-schema' or 'sexpr-spec')\n";
    return 1;
}

// ============================================================================
// Subcommand 2: telos fmt
// ============================================================================

int cmd_fmt(int argc, char** argv) {
    std::string input;
    std::string to_format;
    std::optional<std::string> out_path;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a path or '-'\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--to") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --to requires json|sexpr|lite3\n";
                return 1;
            }
            to_format = argv[++i];
        } else if (arg == "--out" || arg == "-o") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --out requires a file path\n";
                return 1;
            }
            out_path = argv[++i];
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'fmt'\n";
            return 1;
        }
    }

    if (input.empty() || to_format.empty()) {
        std::cerr << "Error: 'telos fmt' requires --input <file|-> and --to json|sexpr|lite3\n";
        return 1;
    }
    if (to_format != "json" && to_format != "sexpr" && to_format != "lite3") {
        std::cerr << "Error: invalid --to format '" << to_format
                  << "' (expected json, sexpr, or lite3)\n";
        return 1;
    }

    const ReadResult rr = read_file_bounded(input, telos::kMaxWireBytes);
    if (!rr.ok) {
        std::cerr << "Error: " << rr.error << "\n";
        return 1;
    }

    const std::span<const uint8_t> bytes(rr.bytes.data(), rr.bytes.size());
    const bool is_lite3 = !has_text_telos_extension(input) &&
                          (has_lite3_module_extension(input) || !looks_like_text_telos(bytes));

    telos::CodecResult<telos::TelosModule> decoded =
        is_lite3 ? telos::decode_lite3(bytes)
                 : telos::decode_telos_auto(
                       std::string_view(reinterpret_cast<const char*>(bytes.data()), bytes.size()));

    if (!decoded.ok) {
        std::cerr << dendron::synth::repair_diagnostics_to_json(decoded.diagnostics) << "\n";
        return 2;
    }

    if (to_format == "lite3") {
        const auto enc = telos::encode_lite3(decoded.value);
        if (!enc.ok) {
            std::cerr << dendron::synth::repair_diagnostics_to_json(enc.diagnostics) << "\n";
            return 2;
        }
        const std::span<const uint8_t> out_bytes(enc.value.data(), enc.value.size());
        if (out_path.has_value()) {
            std::string err;
            if (!write_file_bytes(*out_path, out_bytes, err)) {
                std::cerr << "Error: " << err << "\n";
                return 1;
            }
        } else {
            std::cout.write(reinterpret_cast<const char*>(out_bytes.data()),
                            static_cast<std::streamsize>(out_bytes.size()));
            std::cout.flush();
        }
        return 0;
    }

    const std::string formatted =
        (to_format == "json") ? telos::encode_json(decoded.value)
                              : telos::encode_sexpr(decoded.value);

    if (out_path.has_value()) {
        std::string err;
        if (!write_file_text(*out_path, formatted, err)) {
            std::cerr << "Error: " << err << "\n";
            return 1;
        }
    } else {
        std::cout << formatted;
        if (!formatted.empty() && formatted.back() != '\n') {
            std::cout << "\n";
        }
    }
    return 0;
}

// ============================================================================
// Subcommand 3: telos verify
// ============================================================================

int cmd_verify(int argc, char** argv) {
    std::string input;
    std::string author = "cli-user";
    bool explicit_author = false;
    SealerConfig sealer_cfg;
    std::optional<std::string> out_path;
    telos::TelosVerifyOptions verify_opts;
    telos::CodegenOptions codegen_opts;
    size_t max_mutants = telos::kMaxMutantsPerFn;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a path or '-'\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--author") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --author requires an identifier\n";
                return 1;
            }
            author = argv[++i];
            explicit_author = true;
        } else if (arg == "--key-file") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-file requires a path\n";
                return 1;
            }
            sealer_cfg.key_file = argv[++i];
        } else if (arg == "--key-id") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-id requires a string\n";
                return 1;
            }
            sealer_cfg.key_id = argv[++i];
        } else if (arg == "--allow-unkeyed") {
            sealer_cfg.allow_unkeyed = true;
        } else if (arg == "--out" || arg == "-o") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --out requires a file path\n";
                return 1;
            }
            out_path = argv[++i];
        } else if (arg == "--require-path-complete") {
            verify_opts.require_path_complete_tests = true;
        } else if (arg == "--require-zero-spec-ambiguity") {
            verify_opts.require_zero_spec_ambiguity = true;
        } else if (arg == "--max-mutants") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --max-mutants requires an integer in [1, "
                          << kMaxMutantsUpperBound << "]\n";
                return 1;
            }
            if (!parse_max_mutants_value(argv[++i], max_mutants)) {
                std::cerr << "Error: invalid --max-mutants value (expected integer in [1, "
                          << kMaxMutantsUpperBound << "])\n";
                return 1;
            }
        } else if (parse_opt_level(arg, codegen_opts.opt_level, /*cli_flag=*/true)) {
            // parsed into codegen_opts.opt_level
        } else if (arg == "--cpu") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --cpu requires a CPU name\n";
                return 1;
            }
            const std::string_view cpu_val = argv[++i];
            if (!is_valid_cpu_name(cpu_val)) {
                std::cerr << "Error: invalid --cpu value '" << cpu_val << "'\n";
                return 1;
            }
            codegen_opts.cpu = std::string(cpu_val);
        } else if (arg == "--strict-overflow-all") {
            verify_opts.verify_all_functions_overflow = true;
        } else if (arg == "--no-strict-tautological-ensures") {
            verify_opts.strict_tautological_ensures = false;
        } else if (arg == "--no-strict-taint") {
            verify_opts.strict_taint = false;
        } else if (arg == "--no-strict-typestate") {
            verify_opts.strict_typestate = false;
        } else if (arg == "--no-strict-concurrency") {
            verify_opts.strict_concurrency = false;
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else if (arg == "--no-synth-invariants") {
            verify_opts.auto_synth_invariants = false;
        } else if (arg == "--json") {
            // `telos verify` emits JSON by default; accept explicit --json flag.
        } else {
            std::string flag_err;
            const CliFlagParseStatus status =
                try_parse_graph_gate_cli_flag(argc, argv, i, verify_opts, flag_err);
            if (status == CliFlagParseStatus::Matched) {
                continue;
            }
            if (status == CliFlagParseStatus::Error) {
                std::cerr << "Error: " << flag_err << "\n";
                return 1;
            }
            std::cerr << "Error: unknown argument '" << arg << "' for 'verify'\n";
            return 1;
        }
    }

    if (input.empty()) {
        std::cerr << "Error: 'telos verify' requires --input <file|->\n";
        return 1;
    }
    if (explicit_author && author.empty()) {
        std::cerr << "Error: --author must not be empty\n";
        return 1;
    }

    const ResolvedSealer sr = resolve_sealer(sealer_cfg, true);
    if (!sr.ok) {
        std::cerr << "Error: " << sr.error << "\n";
        return 1;
    }

    const ReadResult rr = read_file_bounded(input, telos::kMaxWireBytes);
    if (!rr.ok) {
        std::cerr << "Error: " << rr.error << "\n";
        return 1;
    }

    const std::span<const uint8_t> bytes(rr.bytes.data(), rr.bytes.size());
    const bool is_lite3 = !has_text_telos_extension(input) &&
                          (has_lite3_module_extension(input) || !looks_like_text_telos(bytes));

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
    req.author_id = author;
    if (is_lite3) {
        req.payload_lite3 = rr.bytes;
    } else {
        req.payload_json.assign(reinterpret_cast<const char*>(bytes.data()), bytes.size());
    }

    const dendron::synth::SynthesisResult synth_res =
        pipeline.verify_and_package(req, *sr.sealer, current_time_ms());

    if (!synth_res.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["report"] = report_to_json(report);
        out["diagnostics"] = diagnostics_to_json(synth_res.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    std::optional<OrderedJson> mutation_audit_json;
    if (verify_opts.require_zero_spec_ambiguity) {
        if (!verified_mod) {
            std::cerr << "Error: Internal error: missing VerifiedTelosModule for mutation audit\n";
            return 1;
        }

        telos::MutationAuditOptions mut_opts;
        mut_opts.max_mutants_per_fn = max_mutants;
        mut_opts.smt_timeout_ms = verify_opts.smt_timeout_ms;
        mut_opts.fail_on_ambiguity = true;
        mut_opts.strict_taint = verify_opts.strict_taint;
        mut_opts.strict_typestate = verify_opts.strict_typestate;
        mut_opts.strict_concurrency = verify_opts.strict_concurrency;

        const CapturedMutationAuditResult mut_cap =
            audit_mutations_jit_capturing_stdout(*verified_mod, mut_opts, codegen_opts);
        if (!mut_cap.capture_ok) {
            std::cerr << "Error: Failed to capture JIT stdout during mutation audit: "
                      << mut_cap.capture_error << "\n";
            return 1;
        }
        if (has_mutation_jit_infra_error(mut_cap.report)) {
            std::cerr << "Error: JIT infrastructure error during mutation audit: "
                      << format_mutation_jit_infra_errors(mut_cap.report) << "\n";
            return 1;
        }

        mutation_audit_json = mutation_report_to_json(mut_cap.report);
        if (mut_cap.report.survived_ambiguities > 0 || !mut_cap.report.ok) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["report"] = report_to_json(report);
            out["mutation_audit"] = *mutation_audit_json;
            out["diagnostics"] = diagnostics_to_json(mut_cap.report.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
    }

    if (out_path.has_value()) {
        std::string err;
        if (!write_file_bytes(*out_path, synth_res.bundle_lite3, err)) {
            std::cerr << "Error: " << err << "\n";
            return 1;
        }
    }

    OrderedJson out = OrderedJson::object();
    out["ok"] = true;
    out["bundle_id"] = synth_res.bundle_id;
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
    std::cout << out.dump(2) << "\n";
    return 0;
}

// ============================================================================
// Subcommand 4: telos patch
// ============================================================================

int cmd_patch(int argc, char** argv) {
    std::string base_path;
    std::string patch_path;
    std::optional<std::string> to_format;
    std::optional<std::string> out_path;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--base") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --base requires a file path\n";
                return 1;
            }
            base_path = argv[++i];
        } else if (arg == "--patch") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --patch requires a file path\n";
                return 1;
            }
            patch_path = argv[++i];
        } else if (arg == "--to") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --to requires json|sexpr\n";
                return 1;
            }
            to_format = argv[++i];
        } else if (arg == "--out" || arg == "-o") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --out requires a file path\n";
                return 1;
            }
            out_path = argv[++i];
        } else if (arg == "--no-strict-taint") {
            verify_opts.strict_taint = false;
        } else if (arg == "--no-strict-typestate") {
            verify_opts.strict_typestate = false;
        } else if (arg == "--no-strict-concurrency") {
            verify_opts.strict_concurrency = false;
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else if (arg == "--no-synth-invariants") {
            verify_opts.auto_synth_invariants = false;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'patch'\n";
            return 1;
        }
    }

    if (base_path.empty() || patch_path.empty()) {
        std::cerr << "Error: 'telos patch' requires --base <file> and --patch <file>\n";
        return 1;
    }
    if (to_format.has_value() && *to_format != "json" && *to_format != "sexpr") {
        std::cerr << "Error: invalid --to format '" << *to_format
                  << "' (expected 'json' or 'sexpr')\n";
        return 1;
    }

    const ReadResult base_rr = read_file_bounded(base_path, telos::kMaxWireBytes);
    if (!base_rr.ok) {
        std::cerr << "Error: " << base_rr.error << "\n";
        return 1;
    }
    const ReadResult patch_rr = read_file_bounded(patch_path, telos::kMaxWireBytes);
    if (!patch_rr.ok) {
        std::cerr << "Error: " << patch_rr.error << "\n";
        return 1;
    }

    const std::string_view base_text(
        reinterpret_cast<const char*>(base_rr.bytes.data()), base_rr.bytes.size());
    const std::string_view patch_text(
        reinterpret_cast<const char*>(patch_rr.bytes.data()), patch_rr.bytes.size());

    const auto base_dec = telos::decode_telos_auto(base_text);
    if (!base_dec.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["diagnostics"] = diagnostics_to_json(base_dec.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    const auto patch_dec = telos::decode_patch_json(patch_text);
    if (!patch_dec.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["diagnostics"] = diagnostics_to_json(patch_dec.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    const telos::PatchOutcome patch_out =
        telos::TelosVerifier::apply_and_verify_patch(base_dec.value, patch_dec.value, verify_opts);

    if (!patch_out.ok || !patch_out.verified.has_value()) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["blast_radius"] = blast_radius_to_json(patch_out.blast_radius);
        out["diagnostics"] = diagnostics_to_json(patch_out.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    const std::string chosen_fmt =
        to_format.value_or(looks_like_sexpr_text(base_text) ? "sexpr" : "json");
    const std::string encoded = (chosen_fmt == "sexpr")
                                    ? telos::encode_sexpr(patch_out.verified->module())
                                    : telos::encode_json(patch_out.verified->module());

    if (out_path.has_value()) {
        std::string err;
        if (!write_file_text(*out_path, encoded, err)) {
            std::cerr << "Error: " << err << "\n";
            return 1;
        }
    }

    OrderedJson out = OrderedJson::object();
    out["ok"] = true;
    out["blast_radius"] = blast_radius_to_json(patch_out.blast_radius);
    if (chosen_fmt == "sexpr") {
        out["module_sexpr"] = encoded;
    } else {
        out["module_json"] = encoded;
    }
    std::cout << out.dump(2) << "\n";
    return 0;
}

// ============================================================================
// Subcommand 5: telos run
// ============================================================================

int cmd_run(int argc, char** argv) {
    std::string input;
    std::string fn_name = "main";
    SealerConfig sealer_cfg;
    telos::CodegenOptions codegen_opts;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a file path\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--fn") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --fn requires a function name\n";
                return 1;
            }
            fn_name = argv[++i];
        } else if (arg == "--key-file") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-file requires a path\n";
                return 1;
            }
            sealer_cfg.key_file = argv[++i];
        } else if (arg == "--key-id") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-id requires a string\n";
                return 1;
            }
            sealer_cfg.key_id = argv[++i];
        } else if (arg == "--allow-unkeyed") {
            sealer_cfg.allow_unkeyed = true;
        } else if (parse_opt_level(arg, codegen_opts.opt_level, /*cli_flag=*/true)) {
            // parsed into codegen_opts.opt_level
        } else if (arg == "--cpu") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --cpu requires a CPU name\n";
                return 1;
            }
            const std::string_view cpu_val = argv[++i];
            if (!is_valid_cpu_name(cpu_val)) {
                std::cerr << "Error: invalid --cpu value '" << cpu_val << "'\n";
                return 1;
            }
            codegen_opts.cpu = std::string(cpu_val);
        } else if (arg == "-l" || arg == "--link-lib") {
            if (i + 1 >= argc) { std::cerr << "Error: " << arg << " requires a library name\n"; return 1; }
            codegen_opts.jit_link_opts.link_libs.push_back(argv[++i]);
        } else if (arg.size() > 2 && arg.rfind("-l", 0) == 0) {
            codegen_opts.jit_link_opts.link_libs.push_back(std::string(arg.substr(2)));
        } else if (arg == "-L" || arg == "--link-dir") {
            if (i + 1 >= argc) { std::cerr << "Error: " << arg << " requires a directory path\n"; return 1; }
            codegen_opts.jit_link_opts.link_dirs.push_back(argv[++i]);
        } else if (arg.size() > 2 && arg.rfind("-L", 0) == 0) {
            codegen_opts.jit_link_opts.link_dirs.push_back(std::string(arg.substr(2)));
        } else if (arg == "--pkg-config") {
            if (i + 1 >= argc) { std::cerr << "Error: --pkg-config requires a package name\n"; return 1; }
            codegen_opts.jit_link_opts.pkg_config.push_back(argv[++i]);
        } else if (arg == "--link-obj") {
            if (i + 1 >= argc) { std::cerr << "Error: --link-obj requires a file path\n"; return 1; }
            codegen_opts.jit_link_opts.extra_objs.push_back(argv[++i]);
        } else if (arg == "--no-strict-taint") {
            verify_opts.strict_taint = false;
        } else if (arg == "--no-strict-typestate") {
            verify_opts.strict_typestate = false;
        } else if (arg == "--no-strict-concurrency") {
            verify_opts.strict_concurrency = false;
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else if (arg == "--no-synth-invariants") {
            verify_opts.auto_synth_invariants = false;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'run'\n";
            return 1;
        }
    }

    if (input.empty()) {
        std::cerr << "Error: 'telos run' requires --input <file|bundle.l3b>\n";
        return 1;
    }

    const LoadedVerifiedModule loaded = load_and_verify_input(input, sealer_cfg, verify_opts);
    if (!loaded.ok) {
        if (loaded.exit_code == 2) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(loaded.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << loaded.error << "\n";
        return 1;
    }

    const telos::JitRunResult jit_res =
        telos::TelosLlvmBackend::run_jit(*loaded.verified, fn_name, codegen_opts);
    std::fflush(stdout);
    if (!jit_res.ok) {
        std::cerr << "Error: JIT execution failed: " << jit_res.error << "\n";
        return 1;
    }

    return static_cast<int>(jit_res.exit_value);
}

// ============================================================================
// Subcommand 6: telos build
// ============================================================================

int cmd_build(int argc, char** argv) {
    std::string input;
    std::optional<std::string> out_bin;
    std::optional<std::string> emit_shared_path;
    std::optional<std::string> emit_ir_path;
    std::optional<std::string> emit_obj_path;
    std::optional<std::string> emit_header_path;
    telos::LinkOptions link_opts;
    SealerConfig sealer_cfg;
    telos::CodegenOptions codegen_opts;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a file path\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--out" || arg == "-o" || arg == "--emit-exe") {
            if (i + 1 >= argc) {
                std::cerr << "Error: " << arg << " requires an executable path\n";
                return 1;
            }
            out_bin = argv[++i];
        } else if (arg == "--emit-shared") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --emit-shared requires a shared library path (.so)\n";
                return 1;
            }
            emit_shared_path = argv[++i];
        } else if (arg == "-l" || arg == "--link-lib") {
            if (i + 1 >= argc) { std::cerr << "Error: " << arg << " requires a library name\n"; return 1; }
            link_opts.link_libs.push_back(argv[++i]);
        } else if (arg.size() > 2 && arg.rfind("-l", 0) == 0) {
            link_opts.link_libs.push_back(std::string(arg.substr(2)));
        } else if (arg == "-L" || arg == "--link-dir") {
            if (i + 1 >= argc) { std::cerr << "Error: " << arg << " requires a directory path\n"; return 1; }
            link_opts.link_dirs.push_back(argv[++i]);
        } else if (arg.size() > 2 && arg.rfind("-L", 0) == 0) {
            link_opts.link_dirs.push_back(std::string(arg.substr(2)));
        } else if (arg == "--pkg-config") {
            if (i + 1 >= argc) { std::cerr << "Error: --pkg-config requires a package name\n"; return 1; }
            link_opts.pkg_config.push_back(argv[++i]);
        } else if (arg == "--link-obj") {
            if (i + 1 >= argc) { std::cerr << "Error: --link-obj requires a file path\n"; return 1; }
            link_opts.extra_objs.push_back(argv[++i]);
        } else if (arg == "--emit-ir") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --emit-ir requires a file path\n";
                return 1;
            }
            emit_ir_path = argv[++i];
        } else if (arg == "--emit-obj") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --emit-obj requires a file path\n";
                return 1;
            }
            emit_obj_path = argv[++i];
        } else if (arg == "--emit-header" || arg == "--header") {
            if (i + 1 >= argc) {
                std::cerr << "Error: " << arg << " requires a file path\n";
                return 1;
            }
            emit_header_path = argv[++i];
        } else if (arg == "--target") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --target requires a target triple\n";
                return 1;
            }
            codegen_opts.target_triple = argv[++i];
        } else if (parse_opt_level(arg, codegen_opts.opt_level, /*cli_flag=*/true)) {
            // parsed into codegen_opts.opt_level
        } else if (arg == "--cpu") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --cpu requires a CPU name\n";
                return 1;
            }
            const std::string_view cpu_val = argv[++i];
            if (!is_valid_cpu_name(cpu_val)) {
                std::cerr << "Error: invalid --cpu value '" << cpu_val << "'\n";
                return 1;
            }
            codegen_opts.cpu = std::string(cpu_val);
        } else if (arg == "--key-file") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-file requires a path\n";
                return 1;
            }
            sealer_cfg.key_file = argv[++i];
        } else if (arg == "--key-id") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-id requires a string\n";
                return 1;
            }
            sealer_cfg.key_id = argv[++i];
        } else if (arg == "--allow-unkeyed") {
            sealer_cfg.allow_unkeyed = true;
        } else if (arg == "--no-strict-taint") {
            verify_opts.strict_taint = false;
        } else if (arg == "--no-strict-typestate") {
            verify_opts.strict_typestate = false;
        } else if (arg == "--no-strict-concurrency") {
            verify_opts.strict_concurrency = false;
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else if (arg == "--no-synth-invariants") {
            verify_opts.auto_synth_invariants = false;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'build'\n";
            return 1;
        }
    }

    if (input.empty()) {
        std::cerr << "Error: 'telos build' requires --input <file|bundle.l3b>\n";
        return 1;
    }
    if (!out_bin.has_value() && !emit_shared_path.has_value() && !emit_ir_path.has_value() &&
        !emit_obj_path.has_value() && !emit_header_path.has_value()) {
        std::cerr << "Error: 'telos build' requires at least one output (--out, --emit-shared, --emit-ir, "
                     "--emit-obj, or --emit-header)\n";
        return 1;
    }

    const LoadedVerifiedModule loaded = load_and_verify_input(input, sealer_cfg, verify_opts);
    if (!loaded.ok) {
        if (loaded.exit_code == 2) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(loaded.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << loaded.error << "\n";
        return 1;
    }

    if (emit_header_path.has_value()) {
        const std::string hdr = telos::TelosLlvmBackend::emit_c_header(*loaded.verified);
        std::string err;
        if (!write_file_text(*emit_header_path, hdr, err)) {
            std::cerr << "Error: " << err << "\n";
            return 1;
        }
    }

    const bool need_obj = emit_obj_path.has_value() || out_bin.has_value() || emit_shared_path.has_value();
    if (need_obj) {
        TempObjFileGuard temp_obj;
        std::string obj_path;
        if (emit_obj_path.has_value()) {
            obj_path = *emit_obj_path;
        } else {
            std::string err;
            if (!temp_obj.create(err)) {
                std::cerr << "Error: " << err << "\n";
                return 1;
            }
            obj_path = temp_obj.path;
        }

        const telos::CodegenResult obj_res =
            telos::TelosLlvmBackend::emit_object(*loaded.verified, obj_path, codegen_opts);
        if (!obj_res.ok) {
            std::cerr << "Error: " << obj_res.error << "\n";
            return 1;
        }

        if (emit_ir_path.has_value()) {
            std::string err;
            if (!write_file_text(*emit_ir_path, obj_res.llvm_ir, err)) {
                std::cerr << "Error: " << err << "\n";
                return 1;
            }
        }

        if (out_bin.has_value()) {
            const telos::LinkResult link_res =
                telos::TelosLlvmBackend::link_executable(obj_path, *out_bin, link_opts);
            if (!link_res.ok) {
                std::cerr << "Error: " << link_res.error << "\n";
                return 1;
            }
        }
        if (emit_shared_path.has_value()) {
            const telos::LinkResult link_res =
                telos::TelosLlvmBackend::link_objects_to_shared_lib({obj_path}, *emit_shared_path, link_opts);
            if (!link_res.ok) {
                std::cerr << "Error: " << link_res.error << "\n";
                return 1;
            }
        }
    } else if (emit_ir_path.has_value()) {
        const telos::CodegenResult ir_res =
            telos::TelosLlvmBackend::emit_ir(*loaded.verified, codegen_opts);
        if (!ir_res.ok) {
            std::cerr << "Error: " << ir_res.error << "\n";
            return 1;
        }
        std::string err;
        if (!write_file_text(*emit_ir_path, ir_res.llvm_ir, err)) {
            std::cerr << "Error: " << err << "\n";
            return 1;
        }
    }

    return 0;
}

// ============================================================================
// Subcommand 7: telos test
// ============================================================================

int cmd_test(int argc, char** argv) {
    std::string input;
    SealerConfig sealer_cfg;
    telos::CodegenOptions codegen_opts;
    telos::TelosVerifyOptions verify_opts;
    bool require_path_complete = false;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a file path\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--require-path-complete") {
            require_path_complete = true;
            verify_opts.require_path_complete_tests = true;
        } else if (arg == "--strict-overflow-all") {
            verify_opts.verify_all_functions_overflow = true;
        } else if (arg == "--no-strict-tautological-ensures") {
            verify_opts.strict_tautological_ensures = false;
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else if (arg == "--key-file") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-file requires a path\n";
                return 1;
            }
            sealer_cfg.key_file = argv[++i];
        } else if (arg == "--key-id") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-id requires a string\n";
                return 1;
            }
            sealer_cfg.key_id = argv[++i];
        } else if (arg == "--allow-unkeyed") {
            sealer_cfg.allow_unkeyed = true;
        } else if (parse_opt_level(arg, codegen_opts.opt_level, /*cli_flag=*/true)) {
            // parsed into codegen_opts.opt_level
        } else if (arg == "--cpu") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --cpu requires a CPU name\n";
                return 1;
            }
            const std::string_view cpu_val = argv[++i];
            if (!is_valid_cpu_name(cpu_val)) {
                std::cerr << "Error: invalid --cpu value '" << cpu_val << "'\n";
                return 1;
            }
            codegen_opts.cpu = std::string(cpu_val);
        } else if (arg == "--no-strict-taint") {
            verify_opts.strict_taint = false;
        } else if (arg == "--no-strict-typestate") {
            verify_opts.strict_typestate = false;
        } else if (arg == "--no-strict-concurrency") {
            verify_opts.strict_concurrency = false;
        } else if (arg == "--no-synth-invariants") {
            verify_opts.auto_synth_invariants = false;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'test'\n";
            return 1;
        }
    }

    if (input.empty()) {
        std::cerr << "Error: 'telos test' requires --input <file|bundle.l3b>\n";
        return 1;
    }

    const LoadedVerifiedModule loaded = load_and_verify_input(input, sealer_cfg, verify_opts);
    if (!loaded.ok) {
        if (loaded.exit_code == 2) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(loaded.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << loaded.error << "\n";
        return 1;
    }

    const CapturedTestSuiteResult cap =
        run_tests_jit_capturing_stdout(*loaded.verified, codegen_opts);
    if (!cap.capture_ok) {
        std::cerr << "Error: Failed to capture JIT stdout: " << cap.capture_error << "\n";
        return 1;
    }
    if (!cap.run.error.empty()) {
        std::cerr << "Error: JIT test execution failed: " << cap.run.error << "\n";
        return 1;
    }

    const bool overall_ok =
        cap.run.ok && (!require_path_complete || cap.run.coverage.uncovered_paths.empty());

    OrderedJson out = test_suite_result_to_json(cap.run);
    out["ok"] = overall_ok;
    out["stdout"] = cap.captured_stdout;
    out["report"] = report_to_json(loaded.verified->report());
    out["diagnostics"] = OrderedJson::array();
    std::cout << out.dump(2) << "\n";
    return overall_ok ? 0 : 2;
}

// ============================================================================
// Subcommand 8: telos synth-tests
// ============================================================================

int cmd_synth_tests(int argc, char** argv) {
    std::string input;
    std::string fn_filter;
    std::optional<std::string> out_path;
    std::optional<std::string> to_format;
    telos::CodegenOptions codegen_opts;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a file path\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--fn") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --fn requires a function symbol id\n";
                return 1;
            }
            const std::string_view fn_val = argv[++i];
            if (fn_val.empty()) {
                std::cerr << "Error: --fn must not be empty\n";
                return 1;
            }
            fn_filter = std::string(fn_val);
        } else if (arg == "--out" || arg == "-o") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --out requires a file path\n";
                return 1;
            }
            out_path = argv[++i];
        } else if (arg == "--to") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --to requires sexpr|json\n";
                return 1;
            }
            to_format = argv[++i];
        } else if (parse_opt_level(arg, codegen_opts.opt_level, /*cli_flag=*/true)) {
            // parsed into codegen_opts.opt_level
        } else if (arg == "--cpu") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --cpu requires a CPU name\n";
                return 1;
            }
            const std::string_view cpu_val = argv[++i];
            if (!is_valid_cpu_name(cpu_val)) {
                std::cerr << "Error: invalid --cpu value '" << cpu_val << "'\n";
                return 1;
            }
            codegen_opts.cpu = std::string(cpu_val);
        } else if (arg == "--strict-overflow-all") {
            verify_opts.verify_all_functions_overflow = true;
        } else if (arg == "--no-strict-tautological-ensures") {
            verify_opts.strict_tautological_ensures = false;
        } else if (arg == "--no-strict-taint") {
            verify_opts.strict_taint = false;
        } else if (arg == "--no-strict-typestate") {
            verify_opts.strict_typestate = false;
        } else if (arg == "--no-strict-concurrency") {
            verify_opts.strict_concurrency = false;
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else if (arg == "--no-synth-invariants") {
            verify_opts.auto_synth_invariants = false;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'synth-tests'\n";
            return 1;
        }
    }

    if (input.empty()) {
        std::cerr << "Error: 'telos synth-tests' requires --input <file>\n";
        return 1;
    }
    if (to_format.has_value() && *to_format != "sexpr" && *to_format != "json") {
        std::cerr << "Error: invalid --to format '" << *to_format
                  << "' (expected 'sexpr' or 'json')\n";
        return 1;
    }

    const ReadResult rr = read_file_bounded(input, telos::kMaxWireBytes);
    if (!rr.ok) {
        std::cerr << "Error: " << rr.error << "\n";
        return 1;
    }

    const std::string_view text(reinterpret_cast<const char*>(rr.bytes.data()), rr.bytes.size());
    const auto dec = telos::decode_telos_auto(text);
    if (!dec.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["diagnostics"] = diagnostics_to_json(dec.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    const auto ver = telos::TelosVerifier::verify(dec.value, verify_opts);
    if (!ver.ok || !ver.verified.has_value()) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["diagnostics"] = diagnostics_to_json(ver.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    if (!fn_filter.empty() && !has_matching_function(ver.verified->module(), fn_filter)) {
        std::cerr << "Error: Unknown function filter '" << fn_filter
                  << "' (no matching function id or name in module)\n";
        return 1;
    }

    const CapturedTestSynthResult cap =
        synthesize_tests_jit_capturing_stdout(*ver.verified, fn_filter, codegen_opts);
    if (!cap.capture_ok) {
        std::cerr << "Error: Failed to capture JIT stdout: " << cap.capture_error << "\n";
        return 1;
    }
    if (!cap.synth.ok) {
        std::cerr << "Error: Test synthesis failed: " << cap.synth.error << "\n";
        return 1;
    }

    telos::TelosPatch patch;
    patch.upsert_tests = cap.synth.synthesized_tests;
    telos::TelosVerifyOptions post_opts = verify_opts;
    post_opts.require_path_complete_tests = fn_filter.empty();

    const telos::PatchOutcome patched =
        telos::TelosVerifier::apply_and_verify_patch(dec.value, patch, post_opts);
    if (!patched.ok || !patched.verified.has_value()) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["diagnostics"] = diagnostics_to_json(patched.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    const std::string chosen_fmt =
        to_format.value_or(looks_like_sexpr_text(text) ? "sexpr" : "json");
    const std::string encoded = (chosen_fmt == "sexpr")
                                    ? telos::encode_sexpr(patched.verified->module())
                                    : telos::encode_json(patched.verified->module());

    if (out_path.has_value()) {
        std::string err;
        if (!write_file_text(*out_path, encoded, err)) {
            std::cerr << "Error: " << err << "\n";
            return 1;
        }
    }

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
    std::cout << out.dump(2) << "\n";
    return 0;
}

// ============================================================================
// Subcommand 9: telos mutate
// ============================================================================

int cmd_mutate(int argc, char** argv) {
    std::string input;
    SealerConfig sealer_cfg;
    telos::MutationAuditOptions mut_opts;
    telos::CodegenOptions codegen_opts;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a file path\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--fn") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --fn requires a function symbol id\n";
                return 1;
            }
            const std::string_view fn_val = argv[++i];
            if (fn_val.empty()) {
                std::cerr << "Error: --fn must not be empty\n";
                return 1;
            }
            mut_opts.fn_filter = std::string(fn_val);
        } else if (arg == "--max-mutants") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --max-mutants requires an integer in [1, "
                          << kMaxMutantsUpperBound << "]\n";
                return 1;
            }
            if (!parse_max_mutants_value(argv[++i], mut_opts.max_mutants_per_fn)) {
                std::cerr << "Error: invalid --max-mutants value (expected integer in [1, "
                          << kMaxMutantsUpperBound << "])\n";
                return 1;
            }
        } else if (arg == "--fail-on-ambiguity") {
            mut_opts.fail_on_ambiguity = true;
        } else if (parse_opt_level(arg, codegen_opts.opt_level, /*cli_flag=*/true)) {
            // parsed into codegen_opts.opt_level
        } else if (arg == "--cpu") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --cpu requires a CPU name\n";
                return 1;
            }
            const std::string_view cpu_val = argv[++i];
            if (!is_valid_cpu_name(cpu_val)) {
                std::cerr << "Error: invalid --cpu value '" << cpu_val << "'\n";
                return 1;
            }
            codegen_opts.cpu = std::string(cpu_val);
        } else if (arg == "--key-file") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-file requires a path\n";
                return 1;
            }
            sealer_cfg.key_file = argv[++i];
        } else if (arg == "--key-id") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-id requires a string\n";
                return 1;
            }
            sealer_cfg.key_id = argv[++i];
        } else if (arg == "--allow-unkeyed") {
            sealer_cfg.allow_unkeyed = true;
        } else if (arg == "--strict-overflow-all") {
            verify_opts.verify_all_functions_overflow = true;
        } else if (arg == "--no-strict-tautological-ensures") {
            verify_opts.strict_tautological_ensures = false;
        } else if (arg == "--no-strict-taint") {
            verify_opts.strict_taint = false;
        } else if (arg == "--no-strict-typestate") {
            verify_opts.strict_typestate = false;
        } else if (arg == "--no-strict-concurrency") {
            verify_opts.strict_concurrency = false;
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else if (arg == "--no-synth-invariants") {
            verify_opts.auto_synth_invariants = false;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'mutate'\n";
            return 1;
        }
    }

    if (input.empty()) {
        std::cerr << "Error: 'telos mutate' requires --input <file|bundle.l3b>\n";
        return 1;
    }

    const LoadedVerifiedModule loaded = load_and_verify_input(input, sealer_cfg, verify_opts);
    if (!loaded.ok) {
        if (loaded.exit_code == 2) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["diagnostics"] = diagnostics_to_json(loaded.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << loaded.error << "\n";
        return 1;
    }

    if (!mut_opts.fn_filter.empty() &&
        !has_matching_function(loaded.verified->module(), mut_opts.fn_filter)) {
        std::cerr << "Error: Unknown function filter '" << mut_opts.fn_filter
                  << "' (no matching function id or name in module)\n";
        return 1;
    }

    mut_opts.smt_timeout_ms = verify_opts.smt_timeout_ms;
    mut_opts.strict_taint = verify_opts.strict_taint;
    mut_opts.strict_typestate = verify_opts.strict_typestate;
    mut_opts.strict_concurrency = verify_opts.strict_concurrency;
    const CapturedMutationAuditResult cap =
        audit_mutations_jit_capturing_stdout(*loaded.verified, mut_opts, codegen_opts);
    if (!cap.capture_ok) {
        std::cerr << "Error: Failed to capture JIT stdout during mutation audit: "
                  << cap.capture_error << "\n";
        return 1;
    }
    if (has_mutation_jit_infra_error(cap.report)) {
        std::cerr << "Error: JIT infrastructure error during mutation audit: "
                  << format_mutation_jit_infra_errors(cap.report) << "\n";
        return 1;
    }

    const OrderedJson out =
        mutation_report_to_json(cap.report, std::string_view(cap.captured_stdout));
    std::cout << out.dump(2) << "\n";
    return cap.report.ok ? 0 : 2;
}

// ============================================================================
// Subcommand 10: telos explain
// ============================================================================

int cmd_explain(int argc, char** argv) {
    std::string input;
    SealerConfig sealer_cfg;
    telos::ContractExplainOptions explain_opts;
    telos::CodegenOptions codegen_opts;
    telos::TelosVerifyOptions verify_opts;
    bool output_json = false;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "-h" || arg == "--help") {
            print_usage(std::cout);
            return 0;
        } else if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a file path\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--fn") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --fn requires a function name or id\n";
                return 1;
            }
            const std::string_view fn_val = argv[++i];
            if (fn_val.empty()) {
                std::cerr << "Error: --fn must not be empty\n";
                return 1;
            }
            explain_opts.fn_filter = std::string(fn_val);
        } else if (arg == "--include-private") {
            explain_opts.include_private = true;
        } else if (arg == "--with-mutations") {
            explain_opts.with_mutations = true;
        } else if (arg == "--max-examples") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --max-examples requires an integer in [0, "
                          << kMaxExplainExamplesUpperBound << "]\n";
                return 1;
            }
            if (!parse_bounded_size_t(argv[++i], 0, kMaxExplainExamplesUpperBound,
                                      explain_opts.max_valid_examples)) {
                std::cerr << "Error: invalid --max-examples value (expected integer in [0, "
                          << kMaxExplainExamplesUpperBound << "])\n";
                return 1;
            }
        } else if (arg == "--max-rejected") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --max-rejected requires an integer in [0, "
                          << kMaxExplainExamplesUpperBound << "]\n";
                return 1;
            }
            if (!parse_bounded_size_t(argv[++i], 0, kMaxExplainExamplesUpperBound,
                                      explain_opts.max_rejected_examples)) {
                std::cerr << "Error: invalid --max-rejected value (expected integer in [0, "
                          << kMaxExplainExamplesUpperBound << "])\n";
                return 1;
            }
        } else if (arg == "--max-mutants") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --max-mutants requires an integer in [1, "
                          << kMaxMutantsUpperBound << "]\n";
                return 1;
            }
            if (!parse_max_mutants_value(argv[++i], explain_opts.max_mutants_per_fn)) {
                std::cerr << "Error: invalid --max-mutants value (expected integer in [1, "
                          << kMaxMutantsUpperBound << "])\n";
                return 1;
            }
        } else if (arg == "--json") {
            output_json = true;
        } else if (arg == "--markdown") {
            output_json = false;
        } else if (parse_opt_level(arg, codegen_opts.opt_level, /*cli_flag=*/true)) {
            // parsed into codegen_opts.opt_level
        } else if (arg == "--cpu") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --cpu requires a CPU name\n";
                return 1;
            }
            const std::string_view cpu_val = argv[++i];
            if (!is_valid_cpu_name(cpu_val)) {
                std::cerr << "Error: invalid --cpu value '" << cpu_val << "'\n";
                return 1;
            }
            codegen_opts.cpu = std::string(cpu_val);
        } else if (arg == "--key-file") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-file requires a path\n";
                return 1;
            }
            sealer_cfg.key_file = argv[++i];
        } else if (arg == "--key-id") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --key-id requires a string\n";
                return 1;
            }
            sealer_cfg.key_id = argv[++i];
        } else if (arg == "--allow-unkeyed") {
            sealer_cfg.allow_unkeyed = true;
        } else if (arg == "--strict-overflow-all") {
            verify_opts.verify_all_functions_overflow = true;
        } else if (arg == "--no-strict-tautological-ensures") {
            verify_opts.strict_tautological_ensures = false;
        } else if (arg == "--no-strict-taint") {
            verify_opts.strict_taint = false;
        } else if (arg == "--no-strict-typestate") {
            verify_opts.strict_typestate = false;
        } else if (arg == "--no-strict-concurrency") {
            verify_opts.strict_concurrency = false;
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else if (arg == "--no-synth-invariants") {
            verify_opts.auto_synth_invariants = false;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'explain'\n";
            return 1;
        }
    }

    if (input.empty()) {
        std::cerr << "Error: 'telos explain' requires --input <file.telos|.json>\n";
        return 1;
    }

    const LoadedVerifiedModule loaded = load_and_verify_input(input, sealer_cfg, verify_opts);
    if (!loaded.ok) {
        if (loaded.exit_code == 2) {
            OrderedJson err_out = OrderedJson::object();
            err_out["ok"] = false;
            err_out["diagnostics"] = diagnostics_to_json(loaded.diagnostics);
            std::cerr << err_out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << loaded.error << "\n";
        return 1;
    }

    if (!explain_opts.fn_filter.empty() &&
        !has_matching_function(loaded.verified->module(), explain_opts.fn_filter)) {
        std::cerr << "Error: Unknown function filter '" << explain_opts.fn_filter
                  << "' (no matching function id or name in module)\n";
        return 1;
    }

    const CapturedContractExplainResult cap =
        explain_module_contracts_jit_capturing_stdout(*loaded.verified, explain_opts, codegen_opts);
    if (!cap.capture_ok) {
        std::cerr << "Error: Failed to capture JIT stdout during contract explanation: "
                  << cap.capture_error << "\n";
        return 1;
    }
    if (!cap.report.ok) {
        std::cerr << "Error: Contract explanation failed: " << cap.report.error << "\n";
        return 1;
    }

    if (output_json) {
        std::cout << telos::contract_explanation_to_json(cap.report).dump(2) << "\n";
    } else {
        const std::string md = telos::contract_explanation_to_markdown(cap.report);
        std::cout << md;
        if (!md.empty() && md.back() != '\n') {
            std::cout << "\n";
        }
    }
    return 0;
}

// ============================================================================
// Subcommand 11: telos synth-invariants
// ============================================================================

int cmd_synth_invariants(int argc, char** argv) {
    std::string input;
    bool write_back = false;
    bool output_json = true;
    size_t timeout_ms = 2000;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "-h" || arg == "--help") {
            print_usage(std::cout);
            return 0;
        } else if (arg == "--input" || arg == "-i") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --input requires a file path\n";
                return 1;
            }
            input = argv[++i];
        } else if (arg == "--write") {
            write_back = true;
        } else if (arg == "--timeout-ms") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --timeout-ms requires an integer in [0, "
                          << kMaxSynthTimeoutMs << "]\n";
                return 1;
            }
            if (!parse_bounded_size_t(argv[++i], 0, kMaxSynthTimeoutMs, timeout_ms)) {
                std::cerr << "Error: invalid --timeout-ms value (expected integer in [0, "
                          << kMaxSynthTimeoutMs << "])\n";
                return 1;
            }
        } else if (arg == "--json") {
            output_json = true;
        } else if (arg == "--strict-overflow-all") {
            verify_opts.verify_all_functions_overflow = true;
        } else if (arg == "--no-strict-tautological-ensures") {
            verify_opts.strict_tautological_ensures = false;
        } else if (arg == "--no-strict-taint") {
            verify_opts.strict_taint = false;
        } else if (arg == "--no-strict-typestate") {
            verify_opts.strict_typestate = false;
        } else if (arg == "--no-strict-concurrency") {
            verify_opts.strict_concurrency = false;
        } else if (arg == "--no-strict-dead-branches") {
            verify_opts.strict_dead_branches = false;
        } else if (arg == "--no-strict-dead-code") {
            verify_opts.strict_dead_code = false;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'synth-invariants'\n";
            return 1;
        }
    }
    (void)output_json;

    if (input.empty()) {
        std::cerr << "Error: 'telos synth-invariants' requires --input <file.telos|.json>\n";
        return 1;
    }
    if (write_back && input == "-") {
        std::cerr << "Error: '--write' cannot be used with stdin ('--input -')\n";
        return 1;
    }

    const ReadResult rr = read_file_bounded(input, telos::kMaxWireBytes, /*allow_stdin=*/!write_back);
    if (!rr.ok) {
        std::cerr << "Error: " << rr.error << "\n";
        return 1;
    }

    const std::string_view text(reinterpret_cast<const char*>(rr.bytes.data()), rr.bytes.size());
    const bool is_sexpr = has_extension_ci(input, ".telos") || has_extension_ci(input, ".sexpr") ||
                          (!has_extension_ci(input, ".json") && looks_like_sexpr_text(text));

    const auto dec = telos::decode_telos_auto(text);
    if (!dec.ok) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["written"] = false;
        out["loops_synthesized"] = 0;
        out["synthesized_invariants"] = OrderedJson::array();
        out["diagnostics"] = diagnostics_to_json(dec.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    verify_opts.auto_synth_invariants = true;
    verify_opts.synth_timeout_ms = static_cast<unsigned>(timeout_ms);

    const auto ver = telos::TelosVerifier::verify(dec.value, verify_opts);
    if (!ver.ok || !ver.verified.has_value()) {
        OrderedJson out = OrderedJson::object();
        out["ok"] = false;
        out["written"] = false;
        out["loops_synthesized"] = 0;
        out["synthesized_invariants"] = OrderedJson::array();
        out["diagnostics"] = diagnostics_to_json(ver.diagnostics);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    const auto& synth = ver.report.synthesized_invariants;
    bool written = false;

    if (!synth.empty() && write_back) {
        const telos::TelosModule rewritten =
            telos::InvariantSynthesizer::apply_synthesized_invariants(dec.value, synth);

        // Fail-closed re-verification gate WITHOUT runtime synthesis (zero disk mutations on failure!)
        telos::TelosVerifyOptions strict_no_synth = verify_opts;
        strict_no_synth.auto_synth_invariants = false;
        const auto recheck = telos::TelosVerifier::verify(rewritten, strict_no_synth);
        if (!recheck.ok || !recheck.verified.has_value()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["written"] = false;
            out["loops_synthesized"] = synth.size();
            out["synthesized_invariants"] = synthesized_invariants_to_json(synth);
            out["error"] =
                "Fail-closed re-verification without invariant synthesis failed; input file untouched";
            out["diagnostics"] = diagnostics_to_json(recheck.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }

        const std::string encoded =
            is_sexpr ? telos::encode_sexpr(rewritten) : telos::encode_json(rewritten);
        const auto wres = telos::write_file_atomic(std::filesystem::path(input), encoded);
        if (!wres.ok) {
            std::cerr << "Error: " << wres.error << "\n";
            return 1;
        }
        written = true;
    }

    OrderedJson out = OrderedJson::object();
    out["ok"] = true;
    out["written"] = written;
    out["loops_synthesized"] = synth.size();
    out["synthesized_invariants"] = synthesized_invariants_to_json(synth);
    out["diagnostics"] = OrderedJson::array();
    std::cout << out.dump(2) << "\n";
    return 0;
}

}  // namespace telos::cli
