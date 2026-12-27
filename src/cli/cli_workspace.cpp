#include "cli_commands.hpp"
#include "cli_common.hpp"

#include "telos/codec.hpp"
#include "telos/invariant_synth.hpp"
#include "telos/ir.hpp"
#include "telos/llvm_codegen.hpp"
#include "telos/refactor.hpp"
#include "telos/workspace.hpp"

#include <algorithm>
#include <charconv>
#include <filesystem>
#include <iostream>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace telos::cli {

namespace {

std::string opt_level_to_string(telos::OptLevel ol) {
    switch (ol) {
        case telos::OptLevel::O0: return "O0";
        case telos::OptLevel::O2: return "O2";
        case telos::OptLevel::O3: return "O3";
    }
    return "O2";
}

bool parse_size_t_arg(std::string_view sv, size_t& out) noexcept {
    if (sv.empty()) {
        return false;
    }
    size_t val = 0;
    const auto [ptr, ec] = std::from_chars(sv.data(), sv.data() + sv.size(), val);
    if (ec != std::errc{} || ptr != sv.data() + sv.size()) {
        return false;
    }
    out = val;
    return true;
}

bool try_parse_strictness_flag(std::string_view arg, telos::TelosVerifyOptions& opts) noexcept {
    if (arg == "--require-path-complete") {
        opts.require_path_complete_tests = true;
        return true;
    }
    if (arg == "--strict-overflow-all") {
        opts.verify_all_functions_overflow = true;
        return true;
    }
    if (arg == "--no-strict-tautological-ensures") {
        opts.strict_tautological_ensures = false;
        return true;
    }
    if (arg == "--no-strict-taint") {
        opts.strict_taint = false;
        return true;
    }
    if (arg == "--no-strict-typestate") {
        opts.strict_typestate = false;
        return true;
    }
    if (arg == "--no-strict-concurrency") {
        opts.strict_concurrency = false;
        return true;
    }
    if (arg == "--no-strict-dead-branches") {
        opts.strict_dead_branches = false;
        return true;
    }
    if (arg == "--no-strict-dead-code") {
        opts.strict_dead_code = false;
        return true;
    }
    if (arg == "--no-synth-invariants") {
        opts.auto_synth_invariants = false;
        return true;
    }
    return false;
}

CliFlagParseStatus try_parse_ws_verify_flag(int argc,
                                            char** argv,
                                            int& idx,
                                            telos::TelosVerifyOptions& opts,
                                            std::string& err_out) {
    if (try_parse_strictness_flag(argv[idx], opts)) {
        return CliFlagParseStatus::Matched;
    }
    return try_parse_graph_gate_cli_flag(argc, argv, idx, opts, err_out);
}

std::optional<std::filesystem::path> resolve_ws_root_for_cli(
    const std::optional<std::string>& dir_opt,
    std::string& err_out) {
    if (dir_opt.has_value() && dir_opt->empty()) {
        err_out = "--dir path must not be empty";
        return std::nullopt;
    }
    std::error_code ec;
    const std::filesystem::path start =
        dir_opt.has_value() ? std::filesystem::path(*dir_opt) : std::filesystem::current_path(ec);
    if (ec) {
        err_out = "Failed to get current directory: " + ec.message();
        return std::nullopt;
    }
    if (dir_opt.has_value()) {
        const std::filesystem::path manifest_path = start / telos::kWorkspaceManifestFilename;
        if (std::filesystem::is_regular_file(manifest_path, ec)) {
            return start;
        }
    }
    auto found = telos::find_workspace_root(start);
    if (!found.has_value()) {
        err_out = "Could not find '" + std::string(telos::kWorkspaceManifestFilename) +
                  "' starting from '" + start.string() + "'";
        return std::nullopt;
    }
    return found;
}

void print_ws_usage(std::ostream& os = std::cerr) {
    os << "Usage:\n"
       << "  telos ws init [--dir <path>] [--name <name>] [--format sexpr|json]\n"
       << "  telos ws sync [--dir <path>] [--rebuild]\n"
       << "  telos ws status [--dir <path>]\n"
       << "  telos ws verify [--dir <path>] [--json] [--require-path-complete] [--strict-overflow-all]\n"
       << "                  [--no-strict-tautological-ensures] [--no-strict-taint]\n"
       << "                  [--no-strict-typestate] [--no-strict-concurrency]\n"
       << "                  [--no-strict-dead-branches] [--no-strict-dead-code]\n"
       << "                  [--no-synth-invariants] [--no-constant-time]\n"
       << "                  [--no-mutual-recursion] [--no-lock-hazards]\n"
       << "                  [--strict-lock-blocking] [--strict-lock-alloc] [--strict-hot-loops]\n"
       << "                  [--max-stack-depth <N>] [--max-coupling <N>]\n"
       << "  telos ws build [--dir <path>] [-O0|-O2|-O3] [--cpu <name>] [--target <triple>]\n"
       << "                 [--emit-exe <path>] [--emit-lib <path.a>] [--emit-shared <path.so>] [--emit-header <path.h>]\n"
       << "                 [-l <lib>] [-L <dir>] [--pkg-config <pkg>] [--link-obj <path.o>]\n"
       << "                 [--lto|--no-lto] [--depfile <path.d>] [--entry-module <name>] [--entry-fn <name>]\n"
       << "                 [strictness flags]\n"
       << "  telos ws run [--dir <path>] [--module <name>] [--fn <name>] [-O0|-O2|-O3]\n"
       << "               [--cpu <name>] [strictness flags]\n"
       << "  telos ws test [--dir <path>] [--require-path-complete] [-O0|-O2|-O3] [--cpu <name>]\n"
       << "                [strictness flags]\n"
       << "  telos ws patch [--dir <path>] --patch <workspace_patch.json|-> [--dry-run] [--json]\n"
       << "                 [strictness flags]\n"
       << "  telos ws refactor [--dir <path>] <rename|move|extract|inline|dce|cluster>\n"
       << "                    [op flags] [--dry-run] [strictness flags]\n"
       << "  telos ws lock [--dir <path>] [--check]\n"
       << "  telos ws explain [--dir <path>] [--module <name>] [--fn <name_or_id>]\n"
       << "                   [--include-private] [--with-mutations] [--max-examples <0..64>]\n"
       << "                   [--max-rejected <0..64>] [--max-mutants <1..128>]\n"
       << "                   [--json | --markdown] [strictness flags]\n"
       << "  telos ws synth-invariants [--dir <path>] [--module <name>] [--write]\n"
       << "                            [--timeout-ms <N>] [--json] [strictness flags]\n";
}

bool has_depfile_forbidden_chars(std::string_view p) noexcept {
    for (const char c : p) {
        if (c == '\n' || c == '\r' || c == '\t' || c == '\0') {
            return true;
        }
    }
    return false;
}

std::string escape_depfile_path(std::string_view p) {
    std::string out;
    out.reserve(p.size() + 8);
    for (size_t i = 0; i < p.size(); ++i) {
        const char c = p[i];
        if (c == '\\') {
            size_t j = i;
            while (j < p.size() && p[j] == '\\') {
                ++j;
            }
            const size_t count = j - i;
            const bool needs_double =
                (j == p.size() || p[j] == ' ' || p[j] == '#' || p[j] == ':');
            out.append(needs_double ? count * 2 : count, '\\');
            i = j - 1;
        } else if (c == ' ' || c == '#' || c == ':') {
            out.push_back('\\');
            out.push_back(c);
        } else if (c == '$') {
            out.append("$$");
        } else {
            out.push_back(c);
        }
    }
    return out;
}

bool format_workspace_depfile(const telos::TelosWorkspace& ws,
                              const std::vector<std::string>& targets,
                              std::string& dep_out,
                              std::string& err_out) {
    if (targets.empty()) {
        err_out = "Cannot generate depfile without at least one emitted artifact";
        return false;
    }

    const auto prereq_paths = ws.depfile_prerequisites();
    std::vector<std::string> prereqs;
    prereqs.reserve(prereq_paths.size());
    for (const auto& p : prereq_paths) {
        prereqs.push_back(p.string());
    }

    dep_out.clear();
    for (size_t i = 0; i < targets.size(); ++i) {
        if (has_depfile_forbidden_chars(targets[i])) {
            err_out = "Depfile target path contains forbidden control characters";
            return false;
        }
        if (i > 0) {
            dep_out.push_back(' ');
        }
        dep_out += escape_depfile_path(targets[i]);
    }
    dep_out.push_back(':');
    for (const auto& pr : prereqs) {
        if (has_depfile_forbidden_chars(pr)) {
            err_out = "Depfile prerequisite path contains forbidden control characters";
            return false;
        }
        dep_out.push_back(' ');
        dep_out += escape_depfile_path(pr);
    }
    dep_out.push_back('\n');
    return true;
}

}  // namespace

// ============================================================================
// WorkspacePatch JSON Decoder (shared by CLI `telos ws patch` & MCP `telos_ws_patch`)
// ============================================================================

WorkspacePatchDecodeResult decode_workspace_patch_json(const Json& j) {
    WorkspacePatchDecodeResult res;
    if (!j.is_object()) {
        res.error = "WorkspacePatch must be a JSON object";
        return res;
    }

    for (auto it = j.begin(); it != j.end(); ++it) {
        const std::string& key = it.key();
        if (key != "module_patches" && key != "add_modules" && key != "remove_modules" &&
            key != "add_module_paths") {
            res.error = "Unknown WorkspacePatch field '" + key +
                        "' (expected module_patches, add_modules, remove_modules, add_module_paths)";
            return res;
        }
    }

    if (j.contains("module_patches")) {
        const Json& mp = j["module_patches"];
        if (!mp.is_object()) {
            res.error = "'module_patches' must be a JSON object mapping module_name -> TelosPatch";
            return res;
        }
        for (auto it = mp.begin(); it != mp.end(); ++it) {
            const std::string& mod_name = it.key();
            if (mod_name.empty()) {
                res.error = "'module_patches' contains an empty module name key";
                return res;
            }
            std::string patch_str;
            if (it.value().is_object()) {
                patch_str = it.value().dump();
            } else if (it.value().is_string()) {
                patch_str = it.value().get<std::string>();
            } else {
                res.error = "'module_patches." + mod_name + "' must be a JSON object or JSON string";
                return res;
            }
            auto dec = telos::decode_patch_json(patch_str);
            if (!dec.ok) {
                for (auto& d : dec.diagnostics) {
                    d.json_path = "$.module_patches." + mod_name + ":" + d.json_path;
                    res.diagnostics.push_back(std::move(d));
                }
                res.error = "Failed to decode TelosPatch for module '" + mod_name + "'";
                return res;
            }
            res.patch.module_patches.emplace(mod_name, std::move(dec.value));
        }
    }

    if (j.contains("add_modules")) {
        const Json& am = j["add_modules"];
        if (!am.is_array()) {
            res.error = "'add_modules' must be a JSON array of TelosModule objects or S-expr/JSON strings";
            return res;
        }
        for (size_t i = 0; i < am.size(); ++i) {
            std::string mod_text;
            if (am[i].is_string()) {
                mod_text = am[i].get<std::string>();
            } else if (am[i].is_object()) {
                mod_text = am[i].dump();
            } else {
                res.error = "'add_modules[" + std::to_string(i) +
                            "]' must be a TelosModule JSON object or S-expr/JSON string";
                return res;
            }
            auto dec = telos::decode_telos_auto(mod_text);
            if (!dec.ok) {
                for (auto& d : dec.diagnostics) {
                    d.json_path = "$.add_modules[" + std::to_string(i) + "]:" + d.json_path;
                    res.diagnostics.push_back(std::move(d));
                }
                res.error = "Failed to decode add_modules[" + std::to_string(i) + "]";
                return res;
            }
            res.patch.add_modules.push_back(std::move(dec.value));
        }
    }

    if (j.contains("remove_modules")) {
        const Json& rm = j["remove_modules"];
        if (!rm.is_array()) {
            res.error = "'remove_modules' must be a JSON array of module names";
            return res;
        }
        for (size_t i = 0; i < rm.size(); ++i) {
            if (!rm[i].is_string() || rm[i].get<std::string>().empty()) {
                res.error = "'remove_modules[" + std::to_string(i) +
                            "]' must be a non-empty string";
                return res;
            }
            res.patch.remove_modules.push_back(rm[i].get<std::string>());
        }
    }

    if (j.contains("add_module_paths")) {
        const Json& amp = j["add_module_paths"];
        if (!amp.is_object()) {
            res.error = "'add_module_paths' must be a JSON object mapping module_name -> relative path";
            return res;
        }
        for (auto it = amp.begin(); it != amp.end(); ++it) {
            if (it.key().empty() || !it.value().is_string() ||
                it.value().get<std::string>().empty()) {
                res.error = "'add_module_paths' entries must map non-empty module names to non-empty paths";
                return res;
            }
            res.patch.add_module_paths.emplace(it.key(), it.value().get<std::string>());
        }
    }

    res.ok = true;
    return res;
}

WorkspacePatchDecodeResult decode_workspace_patch_text(std::string_view text) {
    WorkspacePatchDecodeResult res;
    if (text.size() > telos::kMaxWireBytes) {
        res.error = "WorkspacePatch exceeds maximum limit (" +
                    std::to_string(telos::kMaxWireBytes) + " bytes)";
        return res;
    }
    if (!check_mcp_json_nesting(text, kMaxMcpJsonNestingDepth)) {
        res.error = "WorkspacePatch JSON nesting depth exceeds maximum limit";
        return res;
    }
    const Json parsed = Json::parse(text, nullptr, false);
    if (parsed.is_discarded()) {
        res.error = "Invalid JSON in WorkspacePatch";
        return res;
    }
    return decode_workspace_patch_json(parsed);
}

// ============================================================================
// Workspace JSON Serializers (Deterministic OrderedJson)
// ============================================================================

OrderedJson workspace_status_to_json(
    const telos::WorkspaceStatus& st,
    const std::vector<telos::StoredSymbolRecord>& symbols) {
    OrderedJson obj = OrderedJson::object();
    obj["ok"] = true;
    obj["root_dir"] = st.root_dir.string();
    obj["workspace_name"] = st.workspace_name;
    obj["default_format"] = st.default_format;
    obj["store_backend"] = st.store_backend;
    obj["epoch"] = st.epoch;
    obj["topological_order"] = st.topological_order;
    obj["dirty_modules"] = st.dirty_modules;

    OrderedJson src_hashes = OrderedJson::object();
    OrderedJson iface_hashes = OrderedJson::object();
    std::vector<std::string> mod_keys;
    mod_keys.reserve(st.module_source_hashes.size());
    for (const auto& [k, _] : st.module_source_hashes) {
        mod_keys.push_back(k);
    }
    std::sort(mod_keys.begin(), mod_keys.end());
    for (const auto& k : mod_keys) {
        src_hashes[k] = st.module_source_hashes.at(k);
        if (auto it = st.module_interface_hashes.find(k); it != st.module_interface_hashes.end()) {
            iface_hashes[k] = it->second;
        }
    }
    obj["module_source_hashes"] = std::move(src_hashes);
    obj["module_interface_hashes"] = std::move(iface_hashes);

    obj["proof_cache_entries"] = st.proof_cache_entries;
    obj["obj_cache_entries"] = st.obj_cache_entries;
    obj["symbol_count"] = st.symbol_count;
    obj["graph_nodes"] = st.graph_nodes;
    obj["graph_edges"] = st.graph_edges;

    OrderedJson sym_arr = OrderedJson::array();
    std::vector<telos::StoredSymbolRecord> sorted_syms = symbols;
    std::sort(sorted_syms.begin(), sorted_syms.end(),
              [](const auto& a, const auto& b) {
                  if (a.module_name != b.module_name) return a.module_name < b.module_name;
                  return a.symbol_id < b.symbol_id;
              });
    for (const auto& s : sorted_syms) {
        OrderedJson sj = OrderedJson::object();
        sj["module_name"] = s.module_name;
        sj["symbol_id"] = s.symbol_id;
        sj["kind"] = s.kind;
        sj["name"] = s.name;
        sj["visibility"] = std::string(telos::visibility_to_string(s.visibility));
        sj["node_id"] = s.node_id;
        sj["body_sha256"] = s.body_sha256;
        sym_arr.push_back(std::move(sj));
    }
    obj["symbols"] = std::move(sym_arr);
    return obj;
}

OrderedJson workspace_sync_result_to_json(const telos::WorkspaceSyncResult& sr) {
    OrderedJson obj = OrderedJson::object();
    obj["ok"] = sr.ok;
    obj["rebuilt_store"] = sr.rebuilt_store;
    obj["synced_modules"] = sr.synced_modules;
    obj["removed_modules"] = sr.removed_modules;
    obj["dirty_modules"] = sr.dirty_modules;
    obj["diagnostics"] = diagnostics_to_json(sr.diagnostics);
    return obj;
}

OrderedJson workspace_blast_radius_to_json(const telos::WorkspaceBlastRadius& br) {
    OrderedJson obj = OrderedJson::object();
    obj["added_modules"] = br.added_modules;
    obj["modified_modules"] = br.modified_modules;
    obj["removed_modules"] = br.removed_modules;
    obj["dirty_modules"] = br.dirty_modules;
    obj["affected_symbol_ids"] = br.affected_symbol_ids;
    obj["forward_slice_nodes"] = br.forward_slice_nodes;
    obj["backward_slice_nodes"] = br.backward_slice_nodes;
    return obj;
}

OrderedJson workspace_verify_outcome_to_json(const telos::WorkspaceVerifyOutcome& vo) {
    OrderedJson obj = OrderedJson::object();
    obj["ok"] = vo.ok;
    obj["ordered_module_names"] = vo.ordered_module_names;
    obj["dirty_modules"] = vo.dirty_modules;
    obj["proof_cache_hits"] = vo.proof_cache_hits;
    obj["proof_cache_misses"] = vo.proof_cache_misses;
    obj["report"] = report_to_json(vo.report);
    if (!vo.report.synthesized_invariants.empty()) {
        obj["synthesized_invariants"] =
            synthesized_invariants_to_json(vo.report.synthesized_invariants);
    }

    OrderedJson mod_reports = OrderedJson::object();
    std::vector<std::string> keys;
    keys.reserve(vo.module_reports.size());
    for (const auto& [k, _] : vo.module_reports) {
        keys.push_back(k);
    }
    std::sort(keys.begin(), keys.end());
    for (const auto& k : keys) {
        mod_reports[k] = report_to_json(vo.module_reports.at(k));
    }
    obj["module_reports"] = std::move(mod_reports);
    obj["diagnostics"] = diagnostics_to_json(vo.diagnostics);
    return obj;
}

OrderedJson workspace_patch_outcome_to_json(const telos::WorkspacePatchOutcome& po) {
    OrderedJson obj = OrderedJson::object();
    obj["ok"] = po.ok;
    obj["committed"] = po.committed;
    obj["dry_run"] = po.dry_run;
    obj["dirty_modules"] = po.blast_radius.dirty_modules;
    obj["proof_cache_hits"] = po.proof_cache_hits;
    obj["proof_cache_misses"] = po.proof_cache_misses;
    obj["blast_radius"] = workspace_blast_radius_to_json(po.blast_radius);
    if (po.report.has_value()) {
        obj["report"] = report_to_json(*po.report);
    } else if (po.verified.has_value()) {
        obj["report"] = report_to_json(po.verified->report());
    }
    obj["diagnostics"] = diagnostics_to_json(po.diagnostics);
    return obj;
}

OrderedJson workspace_refactor_outcome_to_json(const telos::WorkspaceRefactorOutcome& ro) {
    OrderedJson obj = OrderedJson::object();
    obj["ok"] = ro.ok;
    obj["committed"] = ro.committed;
    obj["dry_run"] = ro.dry_run;
    obj["summary"] = ro.summary;
    obj["blast_radius"] = workspace_blast_radius_to_json(ro.blast_radius);

    OrderedJson clusters = OrderedJson::array();
    for (const auto& c : ro.clusters) {
        OrderedJson cj = OrderedJson::object();
        cj["suggested_name"] = c.suggested_name;
        cj["member_globals_or_types"] = c.member_globals_or_types;
        cj["member_functions"] = c.member_functions;
        clusters.push_back(std::move(cj));
    }
    obj["clusters"] = std::move(clusters);
    obj["diagnostics"] = diagnostics_to_json(ro.diagnostics);
    return obj;
}

OrderedJson workspace_build_result_to_json(const WorkspaceBuildResult& br) {
    OrderedJson obj = OrderedJson::object();
    obj["ok"] = br.ok;
    obj["lto"] = br.lto;
    if (br.lto) {
        obj["lto_cache_hit"] = br.lto_cache_hit;
    }
    obj["compiled_modules"] = br.compiled_modules;
    obj["cached_modules"] = br.cached_modules;
    obj["compiled_module_names"] = br.compiled_module_names;
    obj["cached_module_names"] = br.cached_module_names;
    obj["object_paths"] = br.object_paths;
    if (!br.emitted_exe.empty()) {
        obj["emitted_exe"] = br.emitted_exe;
    }
    if (!br.emitted_lib.empty()) {
        obj["emitted_lib"] = br.emitted_lib;
    }
    if (!br.emitted_shared.empty()) {
        obj["emitted_shared"] = br.emitted_shared;
    }
    if (!br.emitted_header.empty()) {
        obj["emitted_header"] = br.emitted_header;
    }
    if (!br.emitted_depfile.empty()) {
        obj["emitted_depfile"] = br.emitted_depfile;
    }
    obj["proof_cache_hits"] = br.proof_cache_hits;
    obj["proof_cache_misses"] = br.proof_cache_misses;
    obj["report"] = report_to_json(br.report);
    if (br.test_result.has_value()) {
        obj["test_result"] = test_suite_result_to_json(*br.test_result);
        obj["stdout"] = br.captured_stdout;
    }
    if (!br.error.empty()) {
        obj["error"] = br.error;
    }
    obj["diagnostics"] = diagnostics_to_json(br.diagnostics);
    return obj;
}

OrderedJson workspace_lock_result_to_json(const telos::WorkspaceLockResult& lr, bool check_mode) {
    OrderedJson obj = OrderedJson::object();
    obj["ok"] = lr.ok;
    obj["check"] = check_mode;
    obj["up_to_date"] = lr.up_to_date;
    obj["written"] = lr.written;
    obj["lockfile"] = lr.lockfile_path.string();
    obj["schema_version"] = lr.lockfile.schema_version;
    obj["workspace_name"] = lr.lockfile.workspace_name;

    OrderedJson deps_j = OrderedJson::array();
    for (const auto& dep : lr.lockfile.dependencies) {
        OrderedJson dj = OrderedJson::object();
        dj["name"] = dep.name;
        dj["path"] = dep.path;
        dj["git"] = dep.git;
        dj["rev"] = dep.rev;
        dj["workspace_sha256"] = dep.workspace_sha256;
        dj["interface_sha256"] = dep.interface_sha256;

        OrderedJson mods_j = OrderedJson::array();
        for (const auto& mod : dep.modules) {
            OrderedJson mj = OrderedJson::object();
            mj["name"] = mod.name;
            mj["path"] = mod.path;
            mj["module_sha256"] = mod.module_sha256;
            mj["interface_sha256"] = mod.interface_sha256;
            mods_j.push_back(std::move(mj));
        }
        dj["modules"] = std::move(mods_j);
        deps_j.push_back(std::move(dj));
    }
    obj["dependencies"] = std::move(deps_j);
    obj["mismatches"] = lr.mismatches;
    if (!lr.error.empty()) {
        obj["error"] = lr.error;
    }
    obj["diagnostics"] = diagnostics_to_json(lr.diagnostics);
    return obj;
}

WorkspaceSynthInvariantsResult run_workspace_synth_invariants(
    telos::TelosWorkspace& ws,
    std::optional<std::string_view> module_filter,
    bool write_back,
    telos::TelosVerifyOptions verify_opts) {
    WorkspaceSynthInvariantsResult out;

    auto sync_res = ws.sync(/*force_rebuild=*/false);
    if (!sync_res.ok) {
        out.ok = false;
        out.exit_code = 2;
        out.diagnostics = std::move(sync_res.diagnostics);
        out.error = out.diagnostics.empty() ? "Failed syncing workspace"
                                            : out.diagnostics.front().message;
        return out;
    }

    std::unordered_map<std::string, const telos::TelosModule*> mods_by_name;
    for (const auto& m : ws.modules()) {
        mods_by_name.emplace(m.module_name, &m);
    }
    std::unordered_set<std::string> root_mod_names;
    for (const auto& entry : ws.manifest().modules) {
        root_mod_names.insert(entry.name);
    }

    if (module_filter.has_value()) {
        if (module_filter->empty()) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "'module' filter must not be empty";
            return out;
        }
        if (!mods_by_name.contains(std::string(*module_filter))) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Module '" + std::string(*module_filter) + "' not found in workspace";
            return out;
        }
        if (write_back && !root_mod_names.contains(std::string(*module_filter))) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Cannot write synthesized invariants to read-only dependency module '" +
                        std::string(*module_filter) + "'";
            return out;
        }
    }

    // Run whole-workspace verification with synthesis enabled and proof_cache = nullptr
    // so warm cached proofs never hide synthesized invariants needed for materialization.
    verify_opts.auto_synth_invariants = true;
    const auto vo =
        telos::TelosVerifier::verify_workspace(ws.modules(), verify_opts, /*proof_cache=*/nullptr);
    if (!vo.ok || !vo.verified.has_value()) {
        out.ok = false;
        out.exit_code = 2;
        out.diagnostics = vo.diagnostics;
        return out;
    }

    telos::WorkspacePatch ws_patch;
    std::vector<std::string> planned_modules_updated;
    for (const auto& mod_name : vo.ordered_module_names) {
        if (module_filter.has_value() && mod_name != *module_filter) {
            continue;
        }
        const auto mrep_it = vo.module_reports.find(mod_name);
        if (mrep_it == vo.module_reports.end() || mrep_it->second.synthesized_invariants.empty()) {
            continue;
        }
        const auto& mod_synth = mrep_it->second.synthesized_invariants;
        for (const auto& si : mod_synth) {
            telos::SynthesizedLoopInvariants qual = si;
            qual.function_id = mod_name + "::" + si.function_id;
            qual.loop_json_path = mod_name + ":" + si.loop_json_path;
            out.synthesized_invariants.push_back(std::move(qual));
        }

        if (write_back && root_mod_names.contains(mod_name)) {
            const auto mit = mods_by_name.find(mod_name);
            if (mit == mods_by_name.end()) {
                continue;
            }
            const telos::TelosModule& orig_mod = *mit->second;
            const telos::TelosModule rewritten =
                telos::InvariantSynthesizer::apply_synthesized_invariants(orig_mod, mod_synth);

            telos::TelosPatch mp;
            for (size_t fi = 0; fi < rewritten.functions.size() && fi < orig_mod.functions.size();
                 ++fi) {
                if (!(rewritten.functions[fi] == orig_mod.functions[fi])) {
                    mp.upsert_functions.push_back(rewritten.functions[fi]);
                }
            }
            if (!mp.upsert_functions.empty()) {
                ws_patch.module_patches.emplace(mod_name, std::move(mp));
                planned_modules_updated.push_back(mod_name);
            }
        }
    }

    if (write_back && !ws_patch.module_patches.empty()) {
        // Fail-closed transactional commit proving the materialized workspace verifies 100%
        // standalone WITHOUT runtime synthesis (auto_synth_invariants = false).
        telos::TelosVerifyOptions strict_no_synth = verify_opts;
        strict_no_synth.auto_synth_invariants = false;
        const auto po =
            ws.apply_and_verify_patch(ws_patch, strict_no_synth, /*dry_run=*/false);
        if (!po.ok || !po.committed) {
            out.ok = false;
            out.exit_code = 2;
            out.written = false;
            out.diagnostics = po.diagnostics;
            out.error =
                "Fail-closed workspace re-verification without invariant synthesis failed; "
                "rolled back with zero disk/store mutations";
            return out;
        }
        out.written = true;
        out.modules_updated = std::move(planned_modules_updated);
    }

    out.ok = true;
    out.exit_code = 0;
    return out;
}

OrderedJson workspace_synth_invariants_result_to_json(
    const WorkspaceSynthInvariantsResult& res) {
    OrderedJson obj = OrderedJson::object();
    obj["ok"] = res.ok;
    obj["written"] = res.written;
    obj["modules_updated"] = res.modules_updated;
    obj["loops_synthesized"] = res.synthesized_invariants.size();
    obj["synthesized_invariants"] = synthesized_invariants_to_json(res.synthesized_invariants);
    if (!res.error.empty()) {
        obj["error"] = res.error;
    }
    obj["diagnostics"] = diagnostics_to_json(res.diagnostics);
    return obj;
}

// ============================================================================
// Workspace Entry Module Resolver (shared by `telos ws run` & `telos_ws_run`)
// ============================================================================

WorkspaceEntryResolution resolve_workspace_entry_module(
    const telos::VerifiedWorkspace& ws,
    std::optional<std::string_view> explicit_module,
    std::string_view entry_fn) {
    WorkspaceEntryResolution res;
    if (entry_fn.empty()) {
        res.error = "Entry function name must not be empty";
        return res;
    }

    auto has_fn = [&](const telos::TelosModule& mod, bool require_export_c) -> bool {
        for (const auto& fn : mod.functions) {
            if (fn.name == entry_fn || fn.id == entry_fn) {
                if (!require_export_c || fn.export_c) {
                    return true;
                }
            }
        }
        return false;
    };

    if (explicit_module.has_value()) {
        if (explicit_module->empty()) {
            res.error = "Entry module name must not be empty";
            return res;
        }
        const telos::VerifiedTelosModule* vm = ws.find_module(*explicit_module);
        if (vm == nullptr) {
            res.error =
                "Entry module '" + std::string(*explicit_module) + "' not found in workspace";
            return res;
        }
        if (!has_fn(vm->module(), /*require_export_c=*/false)) {
            res.error = "Entry function '" + std::string(entry_fn) + "' not found in module '" +
                        std::string(*explicit_module) + "'";
            return res;
        }
        res.ok = true;
        res.entry_module = std::string(*explicit_module);
        return res;
    }

    std::vector<std::string> export_c_matches;
    std::vector<std::string> all_matches;
    for (const auto& vm : ws.ordered_modules()) {
        if (has_fn(vm.module(), /*require_export_c=*/true)) {
            export_c_matches.push_back(vm.module().module_name);
        }
        if (has_fn(vm.module(), /*require_export_c=*/false)) {
            all_matches.push_back(vm.module().module_name);
        }
    }

    auto join_names = [](const std::vector<std::string>& names) -> std::string {
        std::string s;
        for (size_t i = 0; i < names.size(); ++i) {
            if (i > 0) s += ", ";
            s += names[i];
        }
        return s;
    };

    if (export_c_matches.size() == 1) {
        res.ok = true;
        res.entry_module = export_c_matches.front();
        return res;
    }
    if (export_c_matches.size() > 1) {
        res.error = "Ambiguous entry function '" + std::string(entry_fn) +
                    "': multiple modules export it (" + join_names(export_c_matches) +
                    "); specify --module / entry_module";
        return res;
    }
    if (all_matches.size() == 1) {
        res.ok = true;
        res.entry_module = all_matches.front();
        return res;
    }
    if (all_matches.size() > 1) {
        res.error = "Ambiguous entry function '" + std::string(entry_fn) +
                    "': multiple modules define it (" + join_names(all_matches) +
                    "); specify --module / entry_module";
        return res;
    }
    res.error = "No module in workspace defines entry function '" + std::string(entry_fn) + "'";
    return res;
}

// ============================================================================
// Incremental Workspace Builder (bridging l3kvg .o cache <-> LLVM 18 backend)
// ============================================================================

WorkspaceBuildResult build_workspace_with_cache(telos::TelosWorkspace& ws,
                                                const WorkspaceBuildRequest& req) {
    WorkspaceBuildResult out;

    // Resolve opt_level & cpu from request or workspace manifest defaults
    telos::OptLevel eff_opt = telos::OptLevel::O2;
    if (req.opt_level.has_value()) {
        eff_opt = *req.opt_level;
    } else if (!ws.manifest().build.opt_level.empty()) {
        if (!parse_opt_level(ws.manifest().build.opt_level, eff_opt, /*cli_flag=*/false)) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Invalid opt_level in workspace manifest: '" +
                        ws.manifest().build.opt_level + "'";
            return out;
        }
    }
    const std::string eff_opt_str = opt_level_to_string(eff_opt);

    // Fail closed on empty artifact output paths
    if (req.emit_exe.has_value() && req.emit_exe->empty()) {
        out.ok = false;
        out.exit_code = 1;
        out.error = "'emit_exe' path must not be empty";
        return out;
    }
    if (req.emit_lib.has_value() && req.emit_lib->empty()) {
        out.ok = false;
        out.exit_code = 1;
        out.error = "'emit_lib' path must not be empty";
        return out;
    }
    if (req.emit_shared.has_value() && req.emit_shared->empty()) {
        out.ok = false;
        out.exit_code = 1;
        out.error = "'emit_shared' path must not be empty";
        return out;
    }
    if (req.emit_header.has_value() && req.emit_header->empty()) {
        out.ok = false;
        out.exit_code = 1;
        out.error = "'emit_header' path must not be empty";
        return out;
    }
    if (req.depfile.has_value()) {
        if (req.depfile->empty()) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "'depfile' path must not be empty";
            return out;
        }
        if (has_depfile_forbidden_chars(*req.depfile)) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "'depfile' path contains forbidden control characters";
            return out;
        }
        if (!req.emit_exe.has_value() && !req.emit_lib.has_value() &&
            !req.emit_shared.has_value() && !req.emit_header.has_value()) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "'depfile' requires at least one output artifact "
                        "(--emit-exe, --emit-lib, --emit-shared, or --emit-header)";
            return out;
        }
        // Validate all target & prerequisite paths for depfile forbidden characters up front
        // before compiling or emitting any partial artifacts.
        if ((req.emit_exe.has_value() && has_depfile_forbidden_chars(*req.emit_exe)) ||
            (req.emit_lib.has_value() && has_depfile_forbidden_chars(*req.emit_lib)) ||
            (req.emit_shared.has_value() && has_depfile_forbidden_chars(*req.emit_shared)) ||
            (req.emit_header.has_value() && has_depfile_forbidden_chars(*req.emit_header))) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Depfile target path contains forbidden control characters";
            return out;
        }
        for (const auto& p : ws.depfile_prerequisites()) {
            if (has_depfile_forbidden_chars(p.string())) {
                out.ok = false;
                out.exit_code = 1;
                out.error = "Depfile prerequisite path contains forbidden control characters";
                return out;
            }
        }
    }
    if (req.entry_module.has_value() && req.entry_module->empty()) {
        out.ok = false;
        out.exit_code = 1;
        out.error = "'entry_module' must not be empty";
        return out;
    }
    if (req.entry_fn.has_value() && req.entry_fn->empty()) {
        out.ok = false;
        out.exit_code = 1;
        out.error = "'entry_fn' must not be empty";
        return out;
    }
    if (req.emit_exe.has_value() && req.entry_fn.has_value() && *req.entry_fn != "main") {
        out.ok = false;
        out.exit_code = 1;
        out.error = "Native ELF executables require entry function 'main'; "
                    "use 'telos ws run --fn <name>' for custom entry functions";
        return out;
    }

    std::string eff_cpu = req.cpu;
    if (eff_cpu.empty() && !ws.manifest().build.cpu.empty()) {
        if (!is_valid_cpu_name(ws.manifest().build.cpu)) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Invalid cpu in workspace manifest: '" + ws.manifest().build.cpu + "'";
            return out;
        }
        eff_cpu = ws.manifest().build.cpu;
    }
    const std::string key_cpu = eff_cpu.empty() ? std::string("default") : eff_cpu;

    // Step 1: Verify whole workspace (reuses persistent Z3 proof cache!)
    auto vo = ws.verify(req.verify_opts);
    out.proof_cache_hits = vo.proof_cache_hits;
    out.proof_cache_misses = vo.proof_cache_misses;
    out.report = vo.report;
    if (!vo.ok || !vo.verified.has_value()) {
        out.ok = false;
        out.exit_code = 2;
        out.diagnostics = std::move(vo.diagnostics);
        return out;
    }

    const telos::VerifiedWorkspace& verified_ws = *vo.verified;
    if (req.entry_module.has_value() || req.entry_fn.has_value() || req.emit_exe.has_value()) {
        const std::optional<std::string_view> em =
            req.entry_module.has_value()
                ? std::optional<std::string_view>(*req.entry_module)
                : std::nullopt;
        const std::string_view efn =
            req.entry_fn.has_value() ? std::string_view(*req.entry_fn) : std::string_view("main");
        const WorkspaceEntryResolution er = resolve_workspace_entry_module(verified_ws, em, efn);
        if (!er.ok) {
            out.ok = false;
            out.exit_code = 1;
            out.error = er.error;
            return out;
        }
        if (req.emit_exe.has_value()) {
            const telos::VerifiedTelosModule* entry_vm = verified_ws.find_module(er.entry_module);
            bool has_export_c_entry = false;
            if (entry_vm != nullptr) {
                for (const auto& fn : entry_vm->module().functions) {
                    if ((fn.name == efn || fn.id == efn) && fn.export_c) {
                        has_export_c_entry = true;
                        break;
                    }
                }
            }
            if (!has_export_c_entry) {
                out.ok = false;
                out.exit_code = 1;
                out.error = "Native ELF executable entry function '" + std::string(efn) +
                            "' in module '" + er.entry_module +
                            "' must be marked (export_c true)";
                return out;
            }
        }
    }
    const auto hints = telos::TelosLlvmBackend::build_workspace_proof_hints(verified_ws);

    std::unordered_map<std::string, std::vector<std::string>> pure_term_by_mod;
    pure_term_by_mod.reserve(hints.size());
    for (const auto& [mname, mh] : hints) {
        std::vector<std::string> ids(mh.pure_terminating_fn_ids.begin(),
                                     mh.pure_terminating_fn_ids.end());
        std::sort(ids.begin(), ids.end());
        pure_term_by_mod.emplace(mname, std::move(ids));
    }

    telos::CodegenOptions cg_opts;
    cg_opts.opt_level = eff_opt;
    cg_opts.cpu = eff_cpu;
    cg_opts.target_triple = req.target_triple;

    const bool eff_lto = req.lto.has_value() ? *req.lto : ws.manifest().build.lto;
    out.lto = eff_lto;

    // Step 2: Emit either a single whole-workspace LTO .o (cross-module inlining!) or per-module .o files
    if (eff_lto && !verified_ws.ordered_modules().empty()) {
        std::unordered_map<std::string, std::vector<std::string>> overflow_by_mod;
        std::unordered_map<std::string, std::vector<std::string>> loops_by_mod;
        overflow_by_mod.reserve(verified_ws.ordered_modules().size());
        loops_by_mod.reserve(verified_ws.ordered_modules().size());
        for (const auto& vm : verified_ws.ordered_modules()) {
            const std::string& mname = vm.module().module_name;
            overflow_by_mod.emplace(mname, vm.report().overflow_proved_fn_ids);
            loops_by_mod.emplace(mname, vm.report().loops_proved_fn_ids);
        }

        const std::string lto_key = ws.compute_workspace_lto_cache_key(
            eff_opt_str, key_cpu, overflow_by_mod, loops_by_mod,
            req.target_triple, &pure_term_by_mod);
        if (lto_key.empty()) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Failed to compute workspace LTO object cache key";
            return out;
        }

        static const std::string kLtoCacheSlot = "__workspace_lto__";
        if (auto cached_path = ws.lookup_cached_obj(kLtoCacheSlot, lto_key);
            cached_path.has_value()) {
            out.lto_cache_hit = true;
            for (const auto& vm : verified_ws.ordered_modules()) {
                ++out.cached_modules;
                out.cached_module_names.push_back(vm.module().module_name);
            }
            out.object_paths.push_back(cached_path->string());
        } else {
            TempObjFileGuard tmp_obj;
            std::string tmp_err;
            if (!tmp_obj.create(tmp_err)) {
                out.ok = false;
                out.exit_code = 1;
                out.error = tmp_err;
                return out;
            }
            const auto cg =
                telos::TelosLlvmBackend::emit_workspace_lto_object(verified_ws, tmp_obj.path, cg_opts);
            if (!cg.ok) {
                out.ok = false;
                out.exit_code = 1;
                out.error = "Failed emitting whole-workspace LTO object: " + cg.error;
                return out;
            }
            const auto rec =
                ws.record_cached_obj(kLtoCacheSlot, lto_key, eff_opt_str, key_cpu, tmp_obj.path);
            if (!rec.ok) {
                out.ok = false;
                out.exit_code = 1;
                out.error = "Failed caching workspace LTO object: " + rec.error;
                return out;
            }
            auto final_path = ws.lookup_cached_obj(kLtoCacheSlot, lto_key);
            if (!final_path.has_value()) {
                out.ok = false;
                out.exit_code = 1;
                out.error = "Internal error: cached workspace LTO object missing after record";
                return out;
            }
            out.lto_cache_hit = false;
            for (const auto& vm : verified_ws.ordered_modules()) {
                ++out.compiled_modules;
                out.compiled_module_names.push_back(vm.module().module_name);
            }
            out.object_paths.push_back(final_path->string());
        }
    } else for (const auto& vm : verified_ws.ordered_modules()) {
        const std::string& mod_name = vm.module().module_name;
        const std::string cache_key = ws.compute_obj_cache_key(
            mod_name, eff_opt_str, key_cpu,
            vm.report().overflow_proved_fn_ids,
            vm.report().loops_proved_fn_ids,
            req.target_triple,
            &pure_term_by_mod);
        if (cache_key.empty()) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Failed to compute object cache key for module '" + mod_name + "'";
            return out;
        }

        if (auto cached_path = ws.lookup_cached_obj(mod_name, cache_key); cached_path.has_value()) {
            ++out.cached_modules;
            out.cached_module_names.push_back(mod_name);
            out.object_paths.push_back(cached_path->string());
            continue;
        }

        TempObjFileGuard tmp_obj;
        std::string tmp_err;
        if (!tmp_obj.create(tmp_err)) {
            out.ok = false;
            out.exit_code = 1;
            out.error = tmp_err;
            return out;
        }

        const auto imp_it = verified_ws.import_tables().find(mod_name);
        const telos::ImportedSymbolTable* imp_ptr =
            (imp_it == verified_ws.import_tables().end()) ? nullptr : &imp_it->second;

        const auto cg = telos::TelosLlvmBackend::emit_module_object(
            vm, imp_ptr, &hints, tmp_obj.path, cg_opts);
        if (!cg.ok) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Failed emitting object for module '" + mod_name + "': " + cg.error;
            return out;
        }

        const auto rec = ws.record_cached_obj(mod_name, cache_key, eff_opt_str, key_cpu, tmp_obj.path);
        if (!rec.ok) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Failed caching object for module '" + mod_name + "': " + rec.error;
            return out;
        }

        auto final_path = ws.lookup_cached_obj(mod_name, cache_key);
        if (!final_path.has_value()) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Internal error: cached object missing after record for module '" + mod_name + "'";
            return out;
        }
        ++out.compiled_modules;
        out.compiled_module_names.push_back(mod_name);
        out.object_paths.push_back(final_path->string());
    }

    // Merge manifest build link options + CLI link options
    telos::LinkOptions eff_link_opts;
    const auto& mb = ws.manifest().build;
    eff_link_opts.link_libs.insert(eff_link_opts.link_libs.end(), mb.link_libs.begin(), mb.link_libs.end());
    eff_link_opts.link_libs.insert(eff_link_opts.link_libs.end(), req.link_opts.link_libs.begin(), req.link_opts.link_libs.end());
    eff_link_opts.link_dirs.insert(eff_link_opts.link_dirs.end(), mb.link_dirs.begin(), mb.link_dirs.end());
    eff_link_opts.link_dirs.insert(eff_link_opts.link_dirs.end(), req.link_opts.link_dirs.begin(), req.link_opts.link_dirs.end());
    eff_link_opts.pkg_config.insert(eff_link_opts.pkg_config.end(), mb.pkg_config.begin(), mb.pkg_config.end());
    eff_link_opts.pkg_config.insert(eff_link_opts.pkg_config.end(), req.link_opts.pkg_config.begin(), req.link_opts.pkg_config.end());
    eff_link_opts.extra_objs.insert(eff_link_opts.extra_objs.end(), mb.extra_objs.begin(), mb.extra_objs.end());
    eff_link_opts.extra_objs.insert(eff_link_opts.extra_objs.end(), req.link_opts.extra_objs.begin(), req.link_opts.extra_objs.end());

    // Step 3: Emit requested artifacts (can combine --emit-exe, --emit-lib, --emit-shared, --emit-header!)
    if (req.emit_exe.has_value()) {
        if (out.object_paths.empty()) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Cannot link executable: workspace contains zero modules";
            return out;
        }
        const auto lr = telos::TelosLlvmBackend::link_objects_to_executable(
            out.object_paths, *req.emit_exe, eff_link_opts);
        if (!lr.ok) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Failed linking executable '" + *req.emit_exe + "': " + lr.error;
            return out;
        }
        out.emitted_exe = *req.emit_exe;
    }

    if (req.emit_lib.has_value()) {
        if (out.object_paths.empty()) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Cannot archive static library: workspace contains zero modules";
            return out;
        }
        const auto lr =
            telos::TelosLlvmBackend::link_objects_to_static_lib(out.object_paths, *req.emit_lib);
        if (!lr.ok) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Failed archiving static library '" + *req.emit_lib + "': " + lr.error;
            return out;
        }
        out.emitted_lib = *req.emit_lib;
    }

    if (req.emit_shared.has_value()) {
        if (out.object_paths.empty()) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Cannot link shared library: workspace contains zero modules";
            return out;
        }
        const auto lr = telos::TelosLlvmBackend::link_objects_to_shared_lib(
            out.object_paths, *req.emit_shared, eff_link_opts);
        if (!lr.ok) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Failed linking shared library '" + *req.emit_shared + "': " + lr.error;
            return out;
        }
        out.emitted_shared = *req.emit_shared;
    }

    if (req.emit_header.has_value()) {
        const std::string hdr = telos::TelosLlvmBackend::emit_workspace_c_header(verified_ws);
        const auto wres = telos::write_file_atomic(std::filesystem::path(*req.emit_header), hdr);
        if (!wres.ok) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Failed writing header '" + *req.emit_header + "': " + wres.error;
            return out;
        }
        out.emitted_header = *req.emit_header;
    }

    if (req.depfile.has_value()) {
        std::vector<std::string> dep_targets;
        if (!out.emitted_exe.empty()) {
            dep_targets.push_back(out.emitted_exe);
        }
        if (!out.emitted_lib.empty()) {
            dep_targets.push_back(out.emitted_lib);
        }
        if (!out.emitted_shared.empty()) {
            dep_targets.push_back(out.emitted_shared);
        }
        if (!out.emitted_header.empty()) {
            dep_targets.push_back(out.emitted_header);
        }
        std::string dep_content;
        std::string dep_err;
        if (!format_workspace_depfile(ws, dep_targets, dep_content, dep_err)) {
            out.ok = false;
            out.exit_code = 1;
            out.error = dep_err;
            return out;
        }
        const auto wres = telos::write_file_atomic(std::filesystem::path(*req.depfile), dep_content);
        if (!wres.ok) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Failed writing depfile '" + *req.depfile + "': " + wres.error;
            return out;
        }
        out.emitted_depfile = *req.depfile;
    }

    // Step 4: Optional multi-module ORC LLJIT test execution
    if (req.run_tests) {
        if (req.capture_test_stdout) {
            const CapturedTestSuiteResult cap =
                run_workspace_tests_jit_capturing_stdout(verified_ws, cg_opts);
            if (!cap.capture_ok) {
                out.ok = false;
                out.exit_code = 1;
                out.error = "Failed to capture JIT stdout: " + cap.capture_error;
                return out;
            }
            out.captured_stdout = cap.captured_stdout;
            out.test_result = cap.run;
        } else {
            out.test_result = telos::TelosLlvmBackend::run_workspace_tests_jit(verified_ws, cg_opts);
        }

        if (!out.test_result->error.empty()) {
            out.ok = false;
            out.exit_code = 1;
            out.error = "Workspace JIT test execution failed: " + out.test_result->error;
            return out;
        }

        const bool tests_ok =
            out.test_result->ok &&
            (!req.verify_opts.require_path_complete_tests ||
             (out.test_result->coverage.uncovered_paths.empty() &&
              !out.test_result->coverage.truncated));
        if (!tests_ok) {
            out.ok = false;
            out.exit_code = 2;
            return out;
        }
    }

    out.ok = true;
    out.exit_code = 0;
    return out;
}

// ============================================================================
// CLI Subcommand: `telos ws <action>`
// ============================================================================

namespace {

int ws_action_init(int argc, char** argv) {
    std::optional<std::string> dir_opt;
    std::optional<std::string> name_opt;
    std::string format = "sexpr";

    for (int i = 3; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--dir" || arg == "-d") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --dir requires a path\n";
                return 1;
            }
            dir_opt = argv[++i];
        } else if (arg == "--name" || arg == "-n") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --name requires a workspace name\n";
                return 1;
            }
            name_opt = argv[++i];
        } else if (arg == "--format" || arg == "-f") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --format requires 'sexpr' or 'json'\n";
                return 1;
            }
            format = argv[++i];
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'ws init'\n";
            return 1;
        }
    }

    if (format != "sexpr" && format != "json") {
        std::cerr << "Error: invalid --format '" << format << "' (expected 'sexpr' or 'json')\n";
        return 1;
    }

    if (dir_opt.has_value() && dir_opt->empty()) {
        std::cerr << "Error: --dir path must not be empty\n";
        return 1;
    }

    std::error_code ec;
    const std::filesystem::path target_dir =
        dir_opt.has_value() ? std::filesystem::path(*dir_opt) : std::filesystem::current_path(ec);
    if (ec) {
        std::cerr << "Error: failed to determine current directory: " << ec.message() << "\n";
        return 1;
    }

    std::string ws_name;
    if (name_opt.has_value()) {
        ws_name = *name_opt;
    } else {
        ws_name = target_dir.filename().string();
        if (ws_name.empty() || ws_name == "." || ws_name == "..") {
            ws_name = "telos_workspace";
        }
    }

    auto res = telos::TelosWorkspace::init(target_dir, ws_name, format);
    if (!res.ok || !res.workspace) {
        if (!res.diagnostics.empty()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["error"] = res.error;
            out["diagnostics"] = diagnostics_to_json(res.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << res.error << "\n";
        return 1;
    }

    OrderedJson out = workspace_status_to_json(res.workspace->status(), res.workspace->stored_symbols());
    std::cout << out.dump(2) << "\n";
    return 0;
}

int ws_action_sync(int argc, char** argv) {
    std::optional<std::string> dir_opt;
    bool rebuild = false;

    for (int i = 3; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--dir" || arg == "-d") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --dir requires a path\n";
                return 1;
            }
            dir_opt = argv[++i];
        } else if (arg == "--rebuild") {
            rebuild = true;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'ws sync'\n";
            return 1;
        }
    }

    std::string root_err;
    const auto root = resolve_ws_root_for_cli(dir_opt, root_err);
    if (!root.has_value()) {
        std::cerr << "Error: " << root_err << "\n";
        return 1;
    }

    auto open_res = telos::TelosWorkspace::open(*root);
    if (!open_res.ok || !open_res.workspace) {
        if (!open_res.diagnostics.empty()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["error"] = open_res.error;
            out["diagnostics"] = diagnostics_to_json(open_res.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << open_res.error << "\n";
        return 1;
    }

    telos::WorkspaceSyncResult sr =
        rebuild ? open_res.workspace->sync(/*force_rebuild=*/true) : std::move(open_res.sync_result);

    OrderedJson out = workspace_sync_result_to_json(sr);
    if (sr.ok) {
        out["status"] =
            workspace_status_to_json(open_res.workspace->status(), open_res.workspace->stored_symbols());
    }
    std::cout << out.dump(2) << "\n";
    return sr.ok ? 0 : 2;
}

int ws_action_status(int argc, char** argv) {
    std::optional<std::string> dir_opt;

    for (int i = 3; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--dir" || arg == "-d") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --dir requires a path\n";
                return 1;
            }
            dir_opt = argv[++i];
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'ws status'\n";
            return 1;
        }
    }

    std::string root_err;
    const auto root = resolve_ws_root_for_cli(dir_opt, root_err);
    if (!root.has_value()) {
        std::cerr << "Error: " << root_err << "\n";
        return 1;
    }

    auto open_res = telos::TelosWorkspace::open(*root);
    if (!open_res.ok || !open_res.workspace) {
        if (!open_res.diagnostics.empty()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["error"] = open_res.error;
            out["diagnostics"] = diagnostics_to_json(open_res.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << open_res.error << "\n";
        return 1;
    }

    OrderedJson out =
        workspace_status_to_json(open_res.workspace->status(), open_res.workspace->stored_symbols());
    std::cout << out.dump(2) << "\n";
    return 0;
}

int ws_action_verify(int argc, char** argv) {
    std::optional<std::string> dir_opt;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 3; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--dir" || arg == "-d") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --dir requires a path\n";
                return 1;
            }
            dir_opt = argv[++i];
        } else if (arg == "--json") {
            // `telos ws verify` emits JSON by default; accept explicit --json flag.
        } else {
            std::string flag_err;
            const CliFlagParseStatus status =
                try_parse_ws_verify_flag(argc, argv, i, verify_opts, flag_err);
            if (status == CliFlagParseStatus::Matched) {
                continue;
            }
            if (status == CliFlagParseStatus::Error) {
                std::cerr << "Error: " << flag_err << "\n";
                return 1;
            }
            std::cerr << "Error: unknown argument '" << arg << "' for 'ws verify'\n";
            return 1;
        }
    }

    std::string root_err;
    const auto root = resolve_ws_root_for_cli(dir_opt, root_err);
    if (!root.has_value()) {
        std::cerr << "Error: " << root_err << "\n";
        return 1;
    }

    auto open_res = telos::TelosWorkspace::open(*root);
    if (!open_res.ok || !open_res.workspace) {
        if (!open_res.diagnostics.empty()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["error"] = open_res.error;
            out["diagnostics"] = diagnostics_to_json(open_res.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << open_res.error << "\n";
        return 1;
    }

    const auto vo = open_res.workspace->verify(verify_opts);
    OrderedJson out = workspace_verify_outcome_to_json(vo);
    std::cout << out.dump(2) << "\n";
    return vo.ok ? 0 : 2;
}

int ws_action_build(int argc, char** argv) {
    std::optional<std::string> dir_opt;
    WorkspaceBuildRequest req;

    for (int i = 3; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--dir" || arg == "-d") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --dir requires a path\n";
                return 1;
            }
            dir_opt = argv[++i];
        } else if (telos::OptLevel ol; parse_opt_level(arg, ol, /*cli_flag=*/true)) {
            req.opt_level = ol;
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
            req.cpu = std::string(cpu_val);
        } else if (arg == "--lto") {
            req.lto = true;
        } else if (arg == "--no-lto") {
            req.lto = false;
        } else if (arg == "--target") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --target requires a target triple\n";
                return 1;
            }
            req.target_triple = argv[++i];
        } else if (arg == "--emit-exe" || arg == "--out" || arg == "-o") {
            if (i + 1 >= argc) {
                std::cerr << "Error: " << arg << " requires an output path\n";
                return 1;
            }
            const std::string_view p = argv[++i];
            if (p.empty()) {
                std::cerr << "Error: " << arg << " path must not be empty\n";
                return 1;
            }
            req.emit_exe = std::string(p);
        } else if (arg == "--emit-lib") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --emit-lib requires an output path (.a)\n";
                return 1;
            }
            const std::string_view p = argv[++i];
            if (p.empty()) {
                std::cerr << "Error: --emit-lib path must not be empty\n";
                return 1;
            }
            req.emit_lib = std::string(p);
        } else if (arg == "--emit-shared") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --emit-shared requires an output path (.so)\n";
                return 1;
            }
            const std::string_view p = argv[++i];
            if (p.empty()) {
                std::cerr << "Error: --emit-shared path must not be empty\n";
                return 1;
            }
            req.emit_shared = std::string(p);
        } else if (arg == "-l" || arg == "--link-lib") {
            if (i + 1 >= argc) { std::cerr << "Error: " << arg << " requires a library name\n"; return 1; }
            req.link_opts.link_libs.push_back(argv[++i]);
        } else if (arg.size() > 2 && arg.rfind("-l", 0) == 0) {
            req.link_opts.link_libs.push_back(std::string(arg.substr(2)));
        } else if (arg == "-L" || arg == "--link-dir") {
            if (i + 1 >= argc) { std::cerr << "Error: " << arg << " requires a directory path\n"; return 1; }
            req.link_opts.link_dirs.push_back(argv[++i]);
        } else if (arg.size() > 2 && arg.rfind("-L", 0) == 0) {
            req.link_opts.link_dirs.push_back(std::string(arg.substr(2)));
        } else if (arg == "--pkg-config") {
            if (i + 1 >= argc) { std::cerr << "Error: --pkg-config requires a package name\n"; return 1; }
            req.link_opts.pkg_config.push_back(argv[++i]);
        } else if (arg == "--link-obj") {
            if (i + 1 >= argc) { std::cerr << "Error: --link-obj requires a file path\n"; return 1; }
            req.link_opts.extra_objs.push_back(argv[++i]);
        } else if (arg == "--emit-header" || arg == "--header") {
            if (i + 1 >= argc) {
                std::cerr << "Error: " << arg << " requires an output path (.h)\n";
                return 1;
            }
            const std::string_view p = argv[++i];
            if (p.empty()) {
                std::cerr << "Error: " << arg << " path must not be empty\n";
                return 1;
            }
            req.emit_header = std::string(p);
        } else if (arg == "--depfile") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --depfile requires an output path (.d)\n";
                return 1;
            }
            const std::string_view p = argv[++i];
            if (p.empty()) {
                std::cerr << "Error: --depfile path must not be empty\n";
                return 1;
            }
            req.depfile = std::string(p);
        } else if (arg == "--entry-module") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --entry-module requires a module name\n";
                return 1;
            }
            const std::string_view m = argv[++i];
            if (m.empty()) {
                std::cerr << "Error: --entry-module must not be empty\n";
                return 1;
            }
            req.entry_module = std::string(m);
        } else if (arg == "--entry-fn") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --entry-fn requires a function name\n";
                return 1;
            }
            const std::string_view f = argv[++i];
            if (f.empty()) {
                std::cerr << "Error: --entry-fn must not be empty\n";
                return 1;
            }
            req.entry_fn = std::string(f);
        } else if (try_parse_strictness_flag(arg, req.verify_opts)) {
            // parsed
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'ws build'\n";
            return 1;
        }
    }

    std::string root_err;
    const auto root = resolve_ws_root_for_cli(dir_opt, root_err);
    if (!root.has_value()) {
        std::cerr << "Error: " << root_err << "\n";
        return 1;
    }

    auto open_res = telos::TelosWorkspace::open(*root);
    if (!open_res.ok || !open_res.workspace) {
        if (!open_res.diagnostics.empty()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["error"] = open_res.error;
            out["diagnostics"] = diagnostics_to_json(open_res.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << open_res.error << "\n";
        return 1;
    }

    const WorkspaceBuildResult bres = build_workspace_with_cache(*open_res.workspace, req);
    if (!bres.ok && bres.exit_code == 1) {
        std::cerr << "Error: " << bres.error << "\n";
        return 1;
    }
    OrderedJson out = workspace_build_result_to_json(bres);
    std::cout << out.dump(2) << "\n";
    return bres.exit_code;
}

int ws_action_run(int argc, char** argv) {
    std::optional<std::string> dir_opt;
    std::optional<std::string> module_opt;
    std::string entry_fn = "main";
    telos::TelosVerifyOptions verify_opts;
    telos::CodegenOptions cg_opts;
    bool explicit_opt = false;

    for (int i = 3; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--dir" || arg == "-d") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --dir requires a path\n";
                return 1;
            }
            dir_opt = argv[++i];
        } else if (arg == "--module" || arg == "-m") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --module requires a module name\n";
                return 1;
            }
            const std::string_view m = argv[++i];
            if (m.empty()) {
                std::cerr << "Error: --module must not be empty\n";
                return 1;
            }
            module_opt = std::string(m);
        } else if (arg == "--fn") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --fn requires a function name\n";
                return 1;
            }
            const std::string_view f = argv[++i];
            if (f.empty()) {
                std::cerr << "Error: --fn must not be empty\n";
                return 1;
            }
            entry_fn = std::string(f);
        } else if (parse_opt_level(arg, cg_opts.opt_level, /*cli_flag=*/true)) {
            explicit_opt = true;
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
            cg_opts.cpu = std::string(cpu_val);
        } else if (arg == "-l" || arg == "--link-lib") {
            if (i + 1 >= argc) { std::cerr << "Error: " << arg << " requires a library name\n"; return 1; }
            cg_opts.jit_link_opts.link_libs.push_back(argv[++i]);
        } else if (arg.size() > 2 && arg.rfind("-l", 0) == 0) {
            cg_opts.jit_link_opts.link_libs.push_back(std::string(arg.substr(2)));
        } else if (arg == "-L" || arg == "--link-dir") {
            if (i + 1 >= argc) { std::cerr << "Error: " << arg << " requires a directory path\n"; return 1; }
            cg_opts.jit_link_opts.link_dirs.push_back(argv[++i]);
        } else if (arg.size() > 2 && arg.rfind("-L", 0) == 0) {
            cg_opts.jit_link_opts.link_dirs.push_back(std::string(arg.substr(2)));
        } else if (arg == "--pkg-config") {
            if (i + 1 >= argc) { std::cerr << "Error: --pkg-config requires a package name\n"; return 1; }
            cg_opts.jit_link_opts.pkg_config.push_back(argv[++i]);
        } else if (arg == "--link-obj") {
            if (i + 1 >= argc) { std::cerr << "Error: --link-obj requires a file path\n"; return 1; }
            cg_opts.jit_link_opts.extra_objs.push_back(argv[++i]);
        } else if (try_parse_strictness_flag(arg, verify_opts)) {
            // parsed
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'ws run'\n";
            return 1;
        }
    }

    std::string root_err;
    const auto root = resolve_ws_root_for_cli(dir_opt, root_err);
    if (!root.has_value()) {
        std::cerr << "Error: " << root_err << "\n";
        return 1;
    }

    auto open_res = telos::TelosWorkspace::open(*root);
    if (!open_res.ok || !open_res.workspace) {
        if (!open_res.diagnostics.empty()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["error"] = open_res.error;
            out["diagnostics"] = diagnostics_to_json(open_res.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << open_res.error << "\n";
        return 1;
    }

    if (!explicit_opt && !open_res.workspace->manifest().build.opt_level.empty()) {
        if (!parse_opt_level(open_res.workspace->manifest().build.opt_level,
                             cg_opts.opt_level, /*cli_flag=*/false)) {
            std::cerr << "Error: Invalid manifest build.opt_level: '"
                      << open_res.workspace->manifest().build.opt_level << "'\n";
            return 1;
        }
    }
    if (cg_opts.cpu.empty() && !open_res.workspace->manifest().build.cpu.empty()) {
        if (!is_valid_cpu_name(open_res.workspace->manifest().build.cpu)) {
            std::cerr << "Error: Invalid manifest build.cpu: '"
                      << open_res.workspace->manifest().build.cpu << "'\n";
            return 1;
        }
        cg_opts.cpu = open_res.workspace->manifest().build.cpu;
    }
    {
        const auto& mb = open_res.workspace->manifest().build;
        cg_opts.jit_link_opts.link_libs.insert(
            cg_opts.jit_link_opts.link_libs.begin(), mb.link_libs.begin(), mb.link_libs.end());
        cg_opts.jit_link_opts.link_dirs.insert(
            cg_opts.jit_link_opts.link_dirs.begin(), mb.link_dirs.begin(), mb.link_dirs.end());
        cg_opts.jit_link_opts.pkg_config.insert(
            cg_opts.jit_link_opts.pkg_config.begin(), mb.pkg_config.begin(), mb.pkg_config.end());
        cg_opts.jit_link_opts.extra_objs.insert(
            cg_opts.jit_link_opts.extra_objs.begin(), mb.extra_objs.begin(), mb.extra_objs.end());
    }

    const auto vo = open_res.workspace->verify(verify_opts);
    if (!vo.ok || !vo.verified.has_value()) {
        OrderedJson out = workspace_verify_outcome_to_json(vo);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    const std::optional<std::string_view> em =
        module_opt.has_value() ? std::optional<std::string_view>(*module_opt) : std::nullopt;
    const WorkspaceEntryResolution resolved =
        resolve_workspace_entry_module(*vo.verified, em, entry_fn);
    if (!resolved.ok) {
        std::cerr << "Error: " << resolved.error << "\n";
        return 1;
    }

    const CapturedJitResult cap =
        run_workspace_jit_capturing_stdout(*vo.verified, resolved.entry_module, entry_fn, cg_opts);
    if (!cap.capture_ok) {
        std::cerr << "Error: Failed to capture JIT stdout: " << cap.capture_error << "\n";
        return 1;
    }
    if (!cap.jit.ok) {
        std::cerr << "Error: Workspace JIT execution failed: " << cap.jit.error << "\n";
        return 1;
    }

    OrderedJson out = OrderedJson::object();
    out["ok"] = true;
    out["entry_module"] = resolved.entry_module;
    out["entry_fn"] = entry_fn;
    out["exit_value"] = cap.jit.exit_value;
    out["stdout"] = cap.captured_stdout;
    out["proof_cache_hits"] = vo.proof_cache_hits;
    out["proof_cache_misses"] = vo.proof_cache_misses;
    out["report"] = report_to_json(vo.report);
    out["diagnostics"] = OrderedJson::array();
    std::cout << out.dump(2) << "\n";
    return 0;
}

int ws_action_test(int argc, char** argv) {
    std::optional<std::string> dir_opt;
    telos::TelosVerifyOptions verify_opts;
    telos::CodegenOptions cg_opts;
    bool explicit_opt = false;

    for (int i = 3; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--dir" || arg == "-d") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --dir requires a path\n";
                return 1;
            }
            dir_opt = argv[++i];
        } else if (parse_opt_level(arg, cg_opts.opt_level, /*cli_flag=*/true)) {
            explicit_opt = true;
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
            cg_opts.cpu = std::string(cpu_val);
        } else if (try_parse_strictness_flag(arg, verify_opts)) {
            // parsed
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'ws test'\n";
            return 1;
        }
    }

    std::string root_err;
    const auto root = resolve_ws_root_for_cli(dir_opt, root_err);
    if (!root.has_value()) {
        std::cerr << "Error: " << root_err << "\n";
        return 1;
    }

    auto open_res = telos::TelosWorkspace::open(*root);
    if (!open_res.ok || !open_res.workspace) {
        if (!open_res.diagnostics.empty()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["error"] = open_res.error;
            out["diagnostics"] = diagnostics_to_json(open_res.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << open_res.error << "\n";
        return 1;
    }

    if (!explicit_opt && !open_res.workspace->manifest().build.opt_level.empty()) {
        if (!parse_opt_level(open_res.workspace->manifest().build.opt_level,
                             cg_opts.opt_level, /*cli_flag=*/false)) {
            std::cerr << "Error: Invalid manifest build.opt_level: '"
                      << open_res.workspace->manifest().build.opt_level << "'\n";
            return 1;
        }
    }
    if (cg_opts.cpu.empty() && !open_res.workspace->manifest().build.cpu.empty()) {
        if (!is_valid_cpu_name(open_res.workspace->manifest().build.cpu)) {
            std::cerr << "Error: Invalid manifest build.cpu: '"
                      << open_res.workspace->manifest().build.cpu << "'\n";
            return 1;
        }
        cg_opts.cpu = open_res.workspace->manifest().build.cpu;
    }
    {
        const auto& mb = open_res.workspace->manifest().build;
        cg_opts.jit_link_opts.link_libs.insert(
            cg_opts.jit_link_opts.link_libs.begin(), mb.link_libs.begin(), mb.link_libs.end());
        cg_opts.jit_link_opts.link_dirs.insert(
            cg_opts.jit_link_opts.link_dirs.begin(), mb.link_dirs.begin(), mb.link_dirs.end());
        cg_opts.jit_link_opts.pkg_config.insert(
            cg_opts.jit_link_opts.pkg_config.begin(), mb.pkg_config.begin(), mb.pkg_config.end());
        cg_opts.jit_link_opts.extra_objs.insert(
            cg_opts.jit_link_opts.extra_objs.begin(), mb.extra_objs.begin(), mb.extra_objs.end());
    }

    const auto vo = open_res.workspace->verify(verify_opts);
    if (!vo.ok || !vo.verified.has_value()) {
        OrderedJson out = workspace_verify_outcome_to_json(vo);
        std::cout << out.dump(2) << "\n";
        return 2;
    }

    const CapturedTestSuiteResult cap =
        run_workspace_tests_jit_capturing_stdout(*vo.verified, cg_opts);
    if (!cap.capture_ok) {
        std::cerr << "Error: Failed to capture JIT stdout: " << cap.capture_error << "\n";
        return 1;
    }
    if (!cap.run.error.empty()) {
        std::cerr << "Error: Workspace JIT test execution failed: " << cap.run.error << "\n";
        return 1;
    }

    const bool overall_ok =
        cap.run.ok &&
        (!verify_opts.require_path_complete_tests ||
         (cap.run.coverage.uncovered_paths.empty() && !cap.run.coverage.truncated));

    OrderedJson out = test_suite_result_to_json(cap.run);
    out["ok"] = overall_ok;
    out["stdout"] = cap.captured_stdout;
    out["proof_cache_hits"] = vo.proof_cache_hits;
    out["proof_cache_misses"] = vo.proof_cache_misses;
    out["report"] = report_to_json(vo.report);
    out["diagnostics"] = OrderedJson::array();
    std::cout << out.dump(2) << "\n";
    return overall_ok ? 0 : 2;
}

int ws_action_patch(int argc, char** argv) {
    std::optional<std::string> dir_opt;
    std::string patch_path;
    bool dry_run = false;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 3; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--dir" || arg == "-d") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --dir requires a path\n";
                return 1;
            }
            dir_opt = argv[++i];
        } else if (arg == "--patch" || arg == "-p") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --patch requires a file path or '-'\n";
                return 1;
            }
            patch_path = argv[++i];
        } else if (arg == "--dry-run") {
            dry_run = true;
        } else if (arg == "--json") {
            // `telos ws patch` emits JSON by default; accept explicit --json flag.
        } else {
            std::string flag_err;
            const CliFlagParseStatus status =
                try_parse_ws_verify_flag(argc, argv, i, verify_opts, flag_err);
            if (status == CliFlagParseStatus::Matched) {
                continue;
            }
            if (status == CliFlagParseStatus::Error) {
                std::cerr << "Error: " << flag_err << "\n";
                return 1;
            }
            std::cerr << "Error: unknown argument '" << arg << "' for 'ws patch'\n";
            return 1;
        }
    }

    if (patch_path.empty()) {
        std::cerr << "Error: 'telos ws patch' requires --patch <workspace_patch.json|->\n";
        return 1;
    }

    const ReadResult rr = read_file_bounded(patch_path, telos::kMaxWireBytes, /*allow_stdin=*/true);
    if (!rr.ok) {
        std::cerr << "Error: " << rr.error << "\n";
        return 1;
    }
    const std::string_view patch_sv(
        reinterpret_cast<const char*>(rr.bytes.data()), rr.bytes.size());
    const WorkspacePatchDecodeResult dec = decode_workspace_patch_text(patch_sv);
    if (!dec.ok) {
        if (!dec.diagnostics.empty()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["committed"] = false;
            out["dry_run"] = dry_run;
            out["error"] = dec.error;
            out["diagnostics"] = diagnostics_to_json(dec.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << dec.error << "\n";
        return 1;
    }

    std::string root_err;
    const auto root = resolve_ws_root_for_cli(dir_opt, root_err);
    if (!root.has_value()) {
        std::cerr << "Error: " << root_err << "\n";
        return 1;
    }

    auto open_res = telos::TelosWorkspace::open(*root);
    if (!open_res.ok || !open_res.workspace) {
        if (!open_res.diagnostics.empty()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["error"] = open_res.error;
            out["diagnostics"] = diagnostics_to_json(open_res.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << open_res.error << "\n";
        return 1;
    }

    const auto po = open_res.workspace->apply_and_verify_patch(dec.patch, verify_opts, dry_run);
    OrderedJson out = workspace_patch_outcome_to_json(po);
    std::cout << out.dump(2) << "\n";
    return po.ok ? 0 : 2;
}

int ws_action_refactor(int argc, char** argv) {
    std::optional<std::string> dir_opt;
    std::string op_name;
    bool dry_run = false;
    telos::TelosVerifyOptions verify_opts;

    // Op-specific parameters
    std::string module_name;
    std::string symbol_name;
    std::string new_id;
    std::string new_name;
    bool allow_export_c_rename = false;

    std::string from_module;
    std::string to_module;

    std::string fn_id;
    std::optional<size_t> stmt_start;
    std::optional<size_t> stmt_end;

    std::string target_fn_id;
    std::string caller_fn_id;
    std::optional<size_t> call_site_index;
    bool remove_if_unused = true;

    size_t min_cluster_size = 2;

    for (int i = 3; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--dir" || arg == "-d") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --dir requires a path\n";
                return 1;
            }
            dir_opt = argv[++i];
        } else if (arg == "--dry-run") {
            dry_run = true;
        } else if (try_parse_strictness_flag(arg, verify_opts)) {
            // parsed
        } else if (arg == "--module") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --module requires a module name\n";
                return 1;
            }
            module_name = argv[++i];
        } else if (arg == "--symbol") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --symbol requires a symbol id or name\n";
                return 1;
            }
            symbol_name = argv[++i];
        } else if (arg == "--new-id") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --new-id requires an identifier\n";
                return 1;
            }
            new_id = argv[++i];
        } else if (arg == "--new-name") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --new-name requires a name\n";
                return 1;
            }
            new_name = argv[++i];
        } else if (arg == "--allow-export-c-rename") {
            allow_export_c_rename = true;
        } else if (arg == "--from") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --from requires a module name\n";
                return 1;
            }
            from_module = argv[++i];
        } else if (arg == "--to") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --to requires a module name\n";
                return 1;
            }
            to_module = argv[++i];
        } else if (arg == "--fn") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --fn requires a function id\n";
                return 1;
            }
            fn_id = argv[++i];
        } else if (arg == "--start") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --start requires a non-negative integer\n";
                return 1;
            }
            size_t v = 0;
            if (!parse_size_t_arg(argv[++i], v)) {
                std::cerr << "Error: invalid --start integer\n";
                return 1;
            }
            stmt_start = v;
        } else if (arg == "--end") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --end requires a non-negative integer\n";
                return 1;
            }
            size_t v = 0;
            if (!parse_size_t_arg(argv[++i], v)) {
                std::cerr << "Error: invalid --end integer\n";
                return 1;
            }
            stmt_end = v;
        } else if (arg == "--target") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --target requires a function id\n";
                return 1;
            }
            target_fn_id = argv[++i];
        } else if (arg == "--caller") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --caller requires a function id\n";
                return 1;
            }
            caller_fn_id = argv[++i];
        } else if (arg == "--call-site") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --call-site requires a non-negative integer\n";
                return 1;
            }
            size_t v = 0;
            if (!parse_size_t_arg(argv[++i], v)) {
                std::cerr << "Error: invalid --call-site integer\n";
                return 1;
            }
            call_site_index = v;
        } else if (arg == "--keep-unused") {
            remove_if_unused = false;
        } else if (arg == "--min-size") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --min-size requires a positive integer\n";
                return 1;
            }
            size_t v = 0;
            if (!parse_size_t_arg(argv[++i], v) || v == 0) {
                std::cerr << "Error: invalid --min-size integer (must be >= 1)\n";
                return 1;
            }
            min_cluster_size = v;
        } else if (op_name.empty() && !arg.empty() && arg[0] != '-') {
            op_name = std::string(arg);
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'ws refactor'\n";
            return 1;
        }
    }

    if (op_name.empty()) {
        std::cerr << "Error: 'telos ws refactor' requires an operation "
                     "(rename|move|extract|inline|dce|cluster)\n";
        return 1;
    }

    telos::RefactorRequest req;
    if (op_name == "rename" || op_name == "rename_symbol") {
        if (module_name.empty() || symbol_name.empty() || (new_id.empty() && new_name.empty())) {
            std::cerr << "Error: 'ws refactor rename' requires --module, --symbol, and "
                         "--new-id and/or --new-name\n";
            return 1;
        }
        telos::RenameSymbolRequest r;
        r.module_name = module_name;
        r.symbol_id_or_name = symbol_name;
        r.new_id = new_id;
        r.new_name = new_name;
        r.allow_export_c_rename = allow_export_c_rename;
        req = telos::RefactorRequest::make_rename(std::move(r));
    } else if (op_name == "move" || op_name == "move_symbol") {
        if (from_module.empty() || to_module.empty() || symbol_name.empty()) {
            std::cerr << "Error: 'ws refactor move' requires --from, --to, and --symbol\n";
            return 1;
        }
        telos::MoveSymbolRequest r;
        r.from_module = from_module;
        r.to_module = to_module;
        r.symbol_id_or_name = symbol_name;
        req = telos::RefactorRequest::make_move(std::move(r));
    } else if (op_name == "extract" || op_name == "extract_function") {
        if (module_name.empty() || fn_id.empty() || !stmt_start.has_value() ||
            !stmt_end.has_value() || new_id.empty() || new_name.empty()) {
            std::cerr << "Error: 'ws refactor extract' requires --module, --fn, --start, --end, "
                         "--new-id, and --new-name\n";
            return 1;
        }
        telos::ExtractFunctionRequest r;
        r.module_name = module_name;
        r.fn_id = fn_id;
        r.stmt_start = *stmt_start;
        r.stmt_end = *stmt_end;
        r.new_fn_id = new_id;
        r.new_fn_name = new_name;
        req = telos::RefactorRequest::make_extract(std::move(r));
    } else if (op_name == "inline" || op_name == "inline_function") {
        if (module_name.empty() || target_fn_id.empty()) {
            std::cerr << "Error: 'ws refactor inline' requires --module and --target\n";
            return 1;
        }
        telos::InlineFunctionRequest r;
        r.module_name = module_name;
        r.target_fn_id = target_fn_id;
        r.caller_fn_id = caller_fn_id;
        r.call_site_index = call_site_index;
        r.remove_if_unused = remove_if_unused;
        req = telos::RefactorRequest::make_inline(std::move(r));
    } else if (op_name == "dce" || op_name == "dead_code_elimination") {
        telos::DeadCodeElimRequest r;
        r.module_name = module_name;
        req = telos::RefactorRequest::make_dce(std::move(r));
    } else if (op_name == "cluster" || op_name == "modref_cluster") {
        req = telos::RefactorRequest::make_modref_cluster(min_cluster_size);
    } else {
        std::cerr << "Error: unknown refactor operation '" << op_name
                  << "' (expected rename|move|extract|inline|dce|cluster)\n";
        return 1;
    }

    std::string root_err;
    const auto root = resolve_ws_root_for_cli(dir_opt, root_err);
    if (!root.has_value()) {
        std::cerr << "Error: " << root_err << "\n";
        return 1;
    }

    auto open_res = telos::TelosWorkspace::open(*root);
    if (!open_res.ok || !open_res.workspace) {
        if (!open_res.diagnostics.empty()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["error"] = open_res.error;
            out["diagnostics"] = diagnostics_to_json(open_res.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << open_res.error << "\n";
        return 1;
    }

    const auto ro = open_res.workspace->run_refactor(req, verify_opts, dry_run);
    OrderedJson out = workspace_refactor_outcome_to_json(ro);
    std::cout << out.dump(2) << "\n";
    return ro.ok ? 0 : 2;
}

int ws_action_lock(int argc, char** argv) {
    std::optional<std::string> dir_opt;
    bool check_only = false;

    for (int i = 3; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--dir" || arg == "-d") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --dir requires a path\n";
                return 1;
            }
            dir_opt = argv[++i];
        } else if (arg == "--check") {
            check_only = true;
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'ws lock'\n";
            return 1;
        }
    }

    std::string root_err;
    const auto root = resolve_ws_root_for_cli(dir_opt, root_err);
    if (!root.has_value()) {
        std::cerr << "Error: " << root_err << "\n";
        return 1;
    }

    auto open_res = telos::TelosWorkspace::open(*root);
    if (!open_res.ok || !open_res.workspace) {
        if (!open_res.diagnostics.empty()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["error"] = open_res.error;
            out["diagnostics"] = diagnostics_to_json(open_res.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << open_res.error << "\n";
        return 1;
    }

    const telos::WorkspaceLockResult lres = check_only
                                                ? open_res.workspace->check_lockfile()
                                                : open_res.workspace->generate_lockfile(true);
    OrderedJson out = workspace_lock_result_to_json(lres, check_only);
    std::cout << out.dump(2) << "\n";
    return lres.ok ? 0 : 1;
}

int ws_action_explain(int argc, char** argv) {
    std::optional<std::string> dir_opt;
    std::string module_filter;
    telos::ContractExplainOptions explain_opts;
    telos::TelosVerifyOptions verify_opts;
    telos::CodegenOptions cg_opts;
    bool explicit_opt = false;
    bool output_json = false;

    for (int i = 3; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "-h" || arg == "--help") {
            print_ws_usage(std::cout);
            return 0;
        } else if (arg == "--dir" || arg == "-d") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --dir requires a path\n";
                return 1;
            }
            dir_opt = argv[++i];
        } else if (arg == "--module" || arg == "-m") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --module requires a module name\n";
                return 1;
            }
            const std::string_view m = argv[++i];
            if (m.empty()) {
                std::cerr << "Error: --module must not be empty\n";
                return 1;
            }
            module_filter = std::string(m);
        } else if (arg == "--fn") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --fn requires a function name or id\n";
                return 1;
            }
            const std::string_view f = argv[++i];
            if (f.empty()) {
                std::cerr << "Error: --fn must not be empty\n";
                return 1;
            }
            explain_opts.fn_filter = std::string(f);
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
        } else if (parse_opt_level(arg, cg_opts.opt_level, /*cli_flag=*/true)) {
            explicit_opt = true;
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
            cg_opts.cpu = std::string(cpu_val);
        } else if (arg == "-l" || arg == "--link-lib") {
            if (i + 1 >= argc) {
                std::cerr << "Error: " << arg << " requires a library name\n";
                return 1;
            }
            cg_opts.jit_link_opts.link_libs.push_back(argv[++i]);
        } else if (arg.size() > 2 && arg.rfind("-l", 0) == 0) {
            cg_opts.jit_link_opts.link_libs.push_back(std::string(arg.substr(2)));
        } else if (arg == "-L" || arg == "--link-dir") {
            if (i + 1 >= argc) {
                std::cerr << "Error: " << arg << " requires a directory path\n";
                return 1;
            }
            cg_opts.jit_link_opts.link_dirs.push_back(argv[++i]);
        } else if (arg.size() > 2 && arg.rfind("-L", 0) == 0) {
            cg_opts.jit_link_opts.link_dirs.push_back(std::string(arg.substr(2)));
        } else if (arg == "--pkg-config") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --pkg-config requires a package name\n";
                return 1;
            }
            cg_opts.jit_link_opts.pkg_config.push_back(argv[++i]);
        } else if (arg == "--link-obj") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --link-obj requires a file path\n";
                return 1;
            }
            cg_opts.jit_link_opts.extra_objs.push_back(argv[++i]);
        } else if (try_parse_strictness_flag(arg, verify_opts)) {
            // parsed
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'ws explain'\n";
            return 1;
        }
    }

    std::string root_err;
    const auto root = resolve_ws_root_for_cli(dir_opt, root_err);
    if (!root.has_value()) {
        std::cerr << "Error: " << root_err << "\n";
        return 1;
    }

    auto open_res = telos::TelosWorkspace::open(*root);
    if (!open_res.ok || !open_res.workspace) {
        if (!open_res.diagnostics.empty()) {
            OrderedJson err_out = OrderedJson::object();
            err_out["ok"] = false;
            err_out["error"] = open_res.error;
            err_out["diagnostics"] = diagnostics_to_json(open_res.diagnostics);
            std::cerr << err_out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << open_res.error << "\n";
        return 1;
    }

    if (!explicit_opt && !open_res.workspace->manifest().build.opt_level.empty()) {
        if (!parse_opt_level(open_res.workspace->manifest().build.opt_level,
                             cg_opts.opt_level, /*cli_flag=*/false)) {
            std::cerr << "Error: Invalid manifest build.opt_level: '"
                      << open_res.workspace->manifest().build.opt_level << "'\n";
            return 1;
        }
    }
    if (cg_opts.cpu.empty() && !open_res.workspace->manifest().build.cpu.empty()) {
        if (!is_valid_cpu_name(open_res.workspace->manifest().build.cpu)) {
            std::cerr << "Error: Invalid manifest build.cpu: '"
                      << open_res.workspace->manifest().build.cpu << "'\n";
            return 1;
        }
        cg_opts.cpu = open_res.workspace->manifest().build.cpu;
    }
    {
        const auto& mb = open_res.workspace->manifest().build;
        cg_opts.jit_link_opts.link_libs.insert(
            cg_opts.jit_link_opts.link_libs.begin(), mb.link_libs.begin(), mb.link_libs.end());
        cg_opts.jit_link_opts.link_dirs.insert(
            cg_opts.jit_link_opts.link_dirs.begin(), mb.link_dirs.begin(), mb.link_dirs.end());
        cg_opts.jit_link_opts.pkg_config.insert(
            cg_opts.jit_link_opts.pkg_config.begin(), mb.pkg_config.begin(), mb.pkg_config.end());
        cg_opts.jit_link_opts.extra_objs.insert(
            cg_opts.jit_link_opts.extra_objs.begin(), mb.extra_objs.begin(), mb.extra_objs.end());
    }

    const auto vo = open_res.workspace->verify(verify_opts);
    if (!vo.ok || !vo.verified.has_value()) {
        OrderedJson err_out = workspace_verify_outcome_to_json(vo);
        std::cerr << err_out.dump(2) << "\n";
        return 2;
    }

    const CapturedContractExplainResult cap = explain_workspace_contracts_jit_capturing_stdout(
        *vo.verified, module_filter, explain_opts, cg_opts);
    if (!cap.capture_ok) {
        std::cerr << "Error: Failed to capture JIT stdout during contract explanation: "
                  << cap.capture_error << "\n";
        return 1;
    }
    if (!cap.report.ok) {
        std::cerr << "Error: " << cap.report.error << "\n";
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

int ws_action_synth_invariants(int argc, char** argv) {
    std::optional<std::string> dir_opt;
    std::optional<std::string> module_opt;
    bool write_back = false;
    bool output_json = true;
    size_t timeout_ms = 2000;
    telos::TelosVerifyOptions verify_opts;

    for (int i = 3; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "-h" || arg == "--help") {
            print_ws_usage(std::cout);
            return 0;
        } else if (arg == "--dir" || arg == "-d") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --dir requires a path\n";
                return 1;
            }
            dir_opt = argv[++i];
        } else if (arg == "--module" || arg == "-m") {
            if (i + 1 >= argc) {
                std::cerr << "Error: --module requires a module name\n";
                return 1;
            }
            const std::string_view m = argv[++i];
            if (m.empty()) {
                std::cerr << "Error: --module must not be empty\n";
                return 1;
            }
            module_opt = std::string(m);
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
        } else if (arg != "--no-synth-invariants" && try_parse_strictness_flag(arg, verify_opts)) {
            // parsed
        } else {
            std::cerr << "Error: unknown argument '" << arg << "' for 'ws synth-invariants'\n";
            return 1;
        }
    }
    (void)output_json;

    std::string root_err;
    const auto root = resolve_ws_root_for_cli(dir_opt, root_err);
    if (!root.has_value()) {
        std::cerr << "Error: " << root_err << "\n";
        return 1;
    }

    auto open_res = telos::TelosWorkspace::open(*root);
    if (!open_res.ok || !open_res.workspace) {
        if (!open_res.diagnostics.empty()) {
            OrderedJson out = OrderedJson::object();
            out["ok"] = false;
            out["written"] = false;
            out["modules_updated"] = OrderedJson::array();
            out["loops_synthesized"] = 0;
            out["synthesized_invariants"] = OrderedJson::array();
            out["error"] = open_res.error;
            out["diagnostics"] = diagnostics_to_json(open_res.diagnostics);
            std::cout << out.dump(2) << "\n";
            return 2;
        }
        std::cerr << "Error: " << open_res.error << "\n";
        return 1;
    }

    verify_opts.auto_synth_invariants = true;
    verify_opts.synth_timeout_ms = static_cast<unsigned>(timeout_ms);

    const std::optional<std::string_view> mod_sv =
        module_opt.has_value() ? std::optional<std::string_view>(*module_opt) : std::nullopt;
    const WorkspaceSynthInvariantsResult res =
        run_workspace_synth_invariants(*open_res.workspace, mod_sv, write_back, verify_opts);
    if (!res.ok && res.exit_code == 1) {
        std::cerr << "Error: " << res.error << "\n";
        return 1;
    }

    std::cout << workspace_synth_invariants_result_to_json(res).dump(2) << "\n";
    return res.exit_code;
}

}  // namespace

int cmd_workspace(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "Error: 'telos ws' requires an action "
                     "(init|sync|status|verify|build|run|test|patch|refactor|lock|explain|synth-invariants)\n";
        print_ws_usage(std::cerr);
        return 1;
    }

    const std::string_view action = argv[2];
    if (action == "-h" || action == "--help") {
        print_ws_usage(std::cout);
        return 0;
    }
    if (action == "init") {
        return ws_action_init(argc, argv);
    }
    if (action == "sync") {
        return ws_action_sync(argc, argv);
    }
    if (action == "status") {
        return ws_action_status(argc, argv);
    }
    if (action == "verify") {
        return ws_action_verify(argc, argv);
    }
    if (action == "build") {
        return ws_action_build(argc, argv);
    }
    if (action == "run") {
        return ws_action_run(argc, argv);
    }
    if (action == "test") {
        return ws_action_test(argc, argv);
    }
    if (action == "patch") {
        return ws_action_patch(argc, argv);
    }
    if (action == "refactor") {
        return ws_action_refactor(argc, argv);
    }
    if (action == "lock") {
        return ws_action_lock(argc, argv);
    }
    if (action == "explain") {
        return ws_action_explain(argc, argv);
    }
    if (action == "synth-invariants") {
        return ws_action_synth_invariants(argc, argv);
    }

    std::cerr << "Error: unknown workspace action '" << action
              << "' (expected init|sync|status|verify|build|run|test|patch|refactor|lock|explain|synth-invariants)\n";
    print_ws_usage(std::cerr);
    return 1;
}

}  // namespace telos::cli
