#include "telos/workspace.hpp"

#include "telos/codec.hpp"
#include "telos/graph_gates.hpp"
#include "telos/monomorphize.hpp"

#include "insight/analysis/sdg_slicer.hpp"
#include "insight/graph/edge.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <queue>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace telos {

namespace {

using dendron::ErrorCode;
using dendron::synth::RepairDiagnostic;
using dendron::synth::SynthStage;

RepairDiagnostic make_ws_diag(ErrorCode err_code,
                              std::string code,
                              std::string json_path,
                              std::string message,
                              std::string expected = {},
                              std::string actual = {}) {
    RepairDiagnostic d;
    d.stage = SynthStage::Validate;
    d.error_code = err_code;
    d.code = std::move(code);
    d.json_path = std::move(json_path);
    d.message = std::move(message);
    d.expected = std::move(expected);
    d.actual = std::move(actual);
    return d;
}

// Read-through staging cache: prevents speculative / failed / dry-run verification
// from mutating the persistent l3kvg store.
class StagingProofCache final : public IVcProofCache {
public:
    explicit StagingProofCache(const IWorkspaceStore& backing) : backing_(backing) {}

    std::optional<FnProofCacheEntry> lookup(std::string_view key) const override {
        if (auto it = staged_.find(std::string(key)); it != staged_.end()) {
            return it->second;
        }
        return backing_.lookup(key);
    }

    void store(std::string_view key, const FnProofCacheEntry& entry) override {
        staged_[std::string(key)] = entry;
    }

    void flush_to(IWorkspaceStore& target) const {
        for (const auto& [k, v] : staged_) {
            target.store(k, v);
        }
    }

private:
    const IWorkspaceStore& backing_;
    std::unordered_map<std::string, FnProofCacheEntry> staged_;
};

std::optional<std::string> read_file_bytes(const std::filesystem::path& path) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) {
        return std::nullopt;
    }
    std::ostringstream oss;
    oss << ifs.rdbuf();
    if (ifs.bad()) {
        return std::nullopt;
    }
    return oss.str();
}

void append_lp(std::string& out, std::string_view sv) {
    out.append(std::to_string(sv.size()));
    out.push_back(':');
    out.append(sv);
    out.push_back(';');
}

uint64_t cdc_fnv1a64(std::string_view sv) noexcept {
    uint64_t h = 14695981039346656037ULL;
    for (unsigned char c : sv) {
        h ^= static_cast<uint64_t>(c);
        h *= 1099511628211ULL;
    }
    return h;
}

std::string json_escape_str(std::string_view sv) {
    std::string out;
    out.reserve(sv.size() + 8);
    for (unsigned char c : sv) {
        switch (c) {
            case '"': out += "\\\""; break;
            case '\\': out += "\\\\"; break;
            case '\n': out += "\\n"; break;
            case '\r': out += "\\r"; break;
            case '\t': out += "\\t"; break;
            default:
                if (c < 0x20u) {
                    out += ' ';
                } else {
                    out.push_back(static_cast<char>(c));
                }
                break;
        }
    }
    return out;
}

std::string format_effects_summary(uint32_t effects) {
    if (effects == EffectBits::Pure) return "pure";
    std::string out;
    auto add = [&](const char* name) {
        if (!out.empty()) out += ", ";
        out += name;
    };
    if (effects & EffectBits::ReadMem) add("read_mem");
    if (effects & EffectBits::WriteMem) add("write_mem");
    if (effects & EffectBits::Alloc) add("alloc");
    if (effects & EffectBits::Lock) add("lock");
    if (effects & EffectBits::Io) add("io");
    if (effects & EffectBits::Ffi) add("ffi");
    if (effects & EffectBits::Thread) add("thread");
    return out.empty() ? "pure" : out;
}

bool is_valid_hex_key(std::string_view key) noexcept {
    if (key.empty() || key.size() > 128) {
        return false;
    }
    for (unsigned char c : key) {
        if (!std::isxdigit(c)) {
            return false;
        }
    }
    return true;
}

std::string default_module_rel_path(std::string_view mod_name, std::string_view default_format) {
    std::string rel = "modules/";
    rel.append(mod_name);
    if (default_format == "json") {
        rel.append(".telos.json");
    } else {
        rel.append(".telos");
    }
    return rel;
}

std::string serialize_module_for_path(const TelosModule& mod,
                                      std::string_view rel_path,
                                      std::string_view default_format) {
    const bool use_json =
        rel_path.ends_with(".json") || (!rel_path.ends_with(".telos") && default_format == "json");
    if (use_json) {
        std::string out = encode_json(mod);
        if (out.empty() || out.back() != '\n') {
            out.push_back('\n');
        }
        return out;
    }
    std::string out = encode_sexpr(mod);
    if (out.empty() || out.back() != '\n') {
        out.push_back('\n');
    }
    return out;
}

std::string compute_manifest_file_sha256(const std::filesystem::path& root_dir) {
    const auto text = read_file_bytes(root_dir / kWorkspaceManifestFilename);
    if (!text.has_value()) {
        return {};
    }
    return dendron::synth::sha256_hex(std::string_view(*text));
}

std::string compute_effective_manifest_sha256(
    const std::filesystem::path& root_dir,
    const std::vector<ResolvedDependencyWorkspace>& resolved_deps) {
    const std::string root_sha = compute_manifest_file_sha256(root_dir);
    if (resolved_deps.empty()) {
        return root_sha;
    }
    std::string payload;
    payload.reserve(256 + resolved_deps.size() * 128);
    append_lp(payload, "telos.ws.manifest.v1");
    append_lp(payload, root_sha);
    append_lp(payload, std::to_string(resolved_deps.size()));
    for (const auto& dep : resolved_deps) {
        append_lp(payload, dep.name);
        append_lp(payload, dep.declared_path);
        append_lp(payload, dep.workspace_sha256);
    }
    return dendron::synth::sha256_hex(std::string_view(payload));
}

std::string compute_dep_workspace_sha256(
    const std::string& workspace_name,
    std::string_view manifest_bytes,
    const std::vector<ResolvedDependencyModule>& sorted_mods) {
    std::string payload;
    payload.reserve(256 + manifest_bytes.size() + sorted_mods.size() * 256);
    append_lp(payload, "telos.ws.lock.v1");
    append_lp(payload, workspace_name);
    append_lp(payload, manifest_bytes);
    append_lp(payload, std::to_string(sorted_mods.size()));
    for (const auto& mod : sorted_mods) {
        append_lp(payload, mod.name);
        append_lp(payload, mod.rel_path);
        append_lp(payload, mod.source_sha256);
        append_lp(payload, mod.module_sha256);
        append_lp(payload, mod.interface_sha256);
    }
    return dendron::synth::sha256_hex(std::string_view(payload));
}

std::string compute_dep_interface_sha256(const std::vector<ResolvedDependencyModule>& sorted_mods) {
    std::string payload;
    payload.reserve(64 + sorted_mods.size() * 96);
    append_lp(payload, "telos.ws.iface.v1");
    append_lp(payload, std::to_string(sorted_mods.size()));
    for (const auto& mod : sorted_mods) {
        append_lp(payload, mod.name);
        append_lp(payload, mod.interface_sha256);
    }
    return dendron::synth::sha256_hex(std::string_view(payload));
}

std::vector<std::string> compute_dirty_cone(
    const std::vector<TelosModule>& mods,
    const std::unordered_set<std::string>& direct_dirty,
    const std::unordered_set<std::string>& iface_changed) {
    // Build reverse import graph: dep_mod -> importing modules
    std::unordered_map<std::string, std::vector<std::string>> importers;
    std::unordered_set<std::string> known_mods;
    for (const auto& m : mods) {
        known_mods.insert(m.module_name);
        for (const auto& imp : m.imports) {
            importers[imp.module_name].push_back(m.module_name);
        }
    }

    std::unordered_set<std::string> dirty;
    for (const auto& name : direct_dirty) {
        if (known_mods.contains(name)) {
            dirty.insert(name);
        }
    }

    std::queue<std::string> q;
    std::unordered_set<std::string> visited_iface;
    for (const auto& name : iface_changed) {
        if (visited_iface.insert(name).second) {
            q.push(name);
        }
    }

    while (!q.empty()) {
        const std::string cur = std::move(q.front());
        q.pop();
        if (auto it = importers.find(cur); it != importers.end()) {
            for (const auto& downstream : it->second) {
                dirty.insert(downstream);
                if (visited_iface.insert(downstream).second) {
                    q.push(downstream);
                }
            }
        }
    }

    std::vector<std::string> out(dirty.begin(), dirty.end());
    std::sort(out.begin(), out.end());
    return out;
}

void collect_module_symbol_diffs(const TelosModule& before,
                                 const TelosModule& after,
                                 std::vector<std::string>& removed_qual_syms,
                                 std::vector<std::string>& changed_qual_syms) {
    const std::string prefix = after.module_name + "::";

    // Functions
    std::unordered_map<std::string, const FuncDecl*> before_fns;
    for (const auto& f : before.functions) before_fns.emplace(f.id, &f);
    std::unordered_map<std::string, const FuncDecl*> after_fns;
    for (const auto& f : after.functions) after_fns.emplace(f.id, &f);
    for (const auto& [id, bf] : before_fns) {
        if (!after_fns.contains(id)) {
            removed_qual_syms.push_back(before.module_name + "::" + id);
        }
    }
    for (const auto& [id, af] : after_fns) {
        auto bit = before_fns.find(id);
        if (bit == before_fns.end() || !(*bit->second == *af)) {
            changed_qual_syms.push_back(prefix + id);
        }
    }

    // Globals
    std::unordered_map<std::string, const GlobalDecl*> before_globs;
    for (const auto& g : before.globals) before_globs.emplace(g.id, &g);
    std::unordered_map<std::string, const GlobalDecl*> after_globs;
    for (const auto& g : after.globals) after_globs.emplace(g.id, &g);
    for (const auto& [id, bg] : before_globs) {
        if (!after_globs.contains(id)) {
            removed_qual_syms.push_back(before.module_name + "::" + id);
        }
    }
    for (const auto& [id, ag] : after_globs) {
        auto bit = before_globs.find(id);
        if (bit == before_globs.end() || !(*bit->second == *ag)) {
            changed_qual_syms.push_back(prefix + id);
        }
    }

    // Externs
    std::unordered_map<std::string, const ExternFuncDecl*> before_exts;
    for (const auto& e : before.externs) before_exts.emplace(e.id, &e);
    std::unordered_map<std::string, const ExternFuncDecl*> after_exts;
    for (const auto& e : after.externs) after_exts.emplace(e.id, &e);
    for (const auto& [id, be] : before_exts) {
        if (!after_exts.contains(id)) {
            removed_qual_syms.push_back(before.module_name + "::" + id);
        }
    }
    for (const auto& [id, ae] : after_exts) {
        auto bit = before_exts.find(id);
        if (bit == before_exts.end() || !(*bit->second == *ae)) {
            changed_qual_syms.push_back(prefix + id);
        }
    }
}

void accumulate_workspace_slice(
    const insight::InsightGraph& graph,
    const std::unordered_map<std::string, insight::NodeId>& sym_to_node,
    const std::unordered_map<insight::NodeId, WorkspaceSymbolInfo>& node_to_sym,
    const std::vector<std::string>& seed_qual_syms,
    size_t& forward_nodes_accum,
    size_t& backward_nodes_accum,
    std::unordered_set<std::string>& affected_syms) {
    if (seed_qual_syms.empty()) {
        return;
    }

    insight::SDGSlicer slicer(graph);
    std::unordered_set<insight::NodeId> fwd_union;
    std::unordered_set<insight::NodeId> bwd_union;

    for (const auto& qsym : seed_qual_syms) {
        auto it = sym_to_node.find(qsym);
        if (it == sym_to_node.end()) {
            continue;
        }
        const auto fwd = slicer.forward_slice(it->second, /*interprocedural=*/true);
        const auto bwd = slicer.backward_slice(it->second, /*interprocedural=*/true);
        fwd_union.insert(fwd.slice_nodes.begin(), fwd.slice_nodes.end());
        bwd_union.insert(bwd.slice_nodes.begin(), bwd.slice_nodes.end());
    }

    forward_nodes_accum += fwd_union.size();
    backward_nodes_accum += bwd_union.size();

    auto record_node = [&](insight::NodeId nid) {
        if (auto sit = node_to_sym.find(nid); sit != node_to_sym.end()) {
            affected_syms.insert(sit->second.module_name + "::" + sit->second.symbol_id);
            return;
        }
        const insight::Node* n = graph.get_node(nid);
        if (n == nullptr) return;
        const std::string mod = n->get_attribute("telos.module_name");
        std::string sid = n->get_attribute("telos.symbol_id");
        if (sid.empty()) {
            sid = n->get_attribute("telos.origin_symbol_id");
        }
        if (!mod.empty() && !sid.empty()) {
            affected_syms.insert(mod + "::" + sid);
        } else if (!sid.empty()) {
            affected_syms.insert(sid);
        }
    };

    auto collect = [&](const std::unordered_set<insight::NodeId>& nodes) {
        for (insight::NodeId nid : nodes) {
            record_node(nid);
            for (const auto& edge : graph.get_incoming_edges(nid)) {
                if (edge.kind == insight::EdgeKind::CONTAINS) {
                    record_node(edge.source);
                }
            }
        }
    };

    collect(fwd_union);
    collect(bwd_union);
}

struct OrderedLoweredWorkspace {
    std::vector<TelosModule> ordered_mods;
    LoweredWorkspaceGraph lowered;
};

std::optional<OrderedLoweredWorkspace> try_lower_workspace_for_slicing(
    const std::vector<TelosModule>& mods) {
    if (mods.empty()) {
        return std::nullopt;
    }
    const TopoSortResult topo = resolve_topological_order(mods);
    if (!topo.ok) {
        return std::nullopt;
    }
    std::vector<TelosModule> orig_ordered;
    orig_ordered.reserve(topo.ordered_indices.size());
    std::unordered_map<std::string, const TelosModule*> orig_ptrs;
    for (size_t idx : topo.ordered_indices) {
        orig_ordered.push_back(mods[idx]);
    }
    for (const auto& m : orig_ordered) {
        orig_ptrs.emplace(m.module_name, &m);
    }

    std::vector<TelosModule> ordered(orig_ordered.size());
    std::unordered_map<std::string, const TelosModule*> concrete_ptrs;
    std::unordered_map<std::string, ImportedSymbolTable> import_tables;
    for (size_t i = 0; i < orig_ordered.size(); ++i) {
        const auto& m = orig_ordered[i];
        auto imp = build_imported_symbol_table(m, concrete_ptrs, &orig_ptrs);
        auto [it, _] = import_tables.emplace(m.module_name, std::move(imp.table));
        auto mono = TelosMonomorphizer::monomorphize(m, &it->second);
        if (!mono.ok) {
            // Fail closed: never feed raw (unmonomorphized) generic modules into graph lowering.
            return std::nullopt;
        }
        ordered[i] = std::move(mono.module);
        concrete_ptrs.emplace(m.module_name, &ordered[i]);
    }
    LoweredWorkspaceGraph lowered = lower_workspace_to_insight_graph(ordered, import_tables);
    materialize_insight_graph_edges(lowered.graph);
    return OrderedLoweredWorkspace{std::move(ordered), std::move(lowered)};
}

uint32_t min_ir_version_for_hash(const TelosModule& m) noexcept {
    if (uses_v9_features(m)) return 9U;
    if (uses_v8_features(m)) return 8U;
    if (uses_v7_features(m)) return 7U;
    if (uses_v6_features(m)) return 6U;
    return 5U;
}

std::string hash_fn_body(const FuncDecl& fn) {
    TelosModule single;
    single.module_name = "_sym_hash";
    single.functions.push_back(fn);
    single.ir_version = min_ir_version_for_hash(single);
    return compute_module_sha256(single);
}

std::string hash_global_decl(const GlobalDecl& g) {
    TelosModule single;
    single.module_name = "_sym_hash";
    single.globals.push_back(g);
    single.ir_version = min_ir_version_for_hash(single);
    return compute_module_sha256(single);
}

std::string hash_struct_decl(const StructDecl& s) {
    TelosModule single;
    single.module_name = "_sym_hash";
    single.structs.push_back(s);
    single.ir_version = min_ir_version_for_hash(single);
    return compute_module_sha256(single);
}

std::string hash_enum_decl(const EnumDecl& e) {
    TelosModule single;
    single.module_name = "_sym_hash";
    single.enums.push_back(e);
    single.ir_version = min_ir_version_for_hash(single);
    return compute_module_sha256(single);
}

std::string hash_extern_decl(const ExternFuncDecl& ext) {
    TelosModule single;
    single.module_name = "_sym_hash";
    single.externs.push_back(ext);
    single.ir_version = min_ir_version_for_hash(single);
    return compute_module_sha256(single);
}

void collect_cdc_callees_expr(const Expr& expr, std::vector<std::string>& out, uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Call> || std::is_same_v<T, Expr::Spawn>) {
                out.push_back(node.callee_id);
                for (const auto& a : node.args) collect_cdc_callees_expr(a, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                out.push_back(node.callee_id);
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                if (node.callee) collect_cdc_callees_expr(*node.callee, out, depth + 1);
                for (const auto& a : node.args) collect_cdc_callees_expr(a, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Unary> || std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast> || std::is_same_v<T, Expr::BitCast> ||
                                 std::is_same_v<T, Expr::FnPtrIsNull>) {
                if (node.operand) collect_cdc_callees_expr(*node.operand, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) collect_cdc_callees_expr(*node.lhs, out, depth + 1);
                if (node.rhs) collect_cdc_callees_expr(*node.rhs, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) collect_cdc_callees_expr(fv, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) collect_cdc_callees_expr(*node.base, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.payload) collect_cdc_callees_expr(*node.payload, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> || std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew> || std::is_same_v<T, Expr::ArcNew>) {
                if (node.value) collect_cdc_callees_expr(*node.value, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) collect_cdc_callees_expr(*node.slice, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) collect_cdc_callees_expr(*node.buf, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) collect_cdc_callees_expr(*node.slice, out, depth + 1);
                if (node.index) collect_cdc_callees_expr(*node.index, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                if (node.slice) collect_cdc_callees_expr(*node.slice, out, depth + 1);
                if (node.offset) collect_cdc_callees_expr(*node.offset, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice) collect_cdc_callees_expr(*node.slice, out, depth + 1);
                if (node.start) collect_cdc_callees_expr(*node.start, out, depth + 1);
                if (node.len) collect_cdc_callees_expr(*node.len, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc> || std::is_same_v<T, Expr::ArenaAlloc>) {
                if (node.len) collect_cdc_callees_expr(*node.len, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                if (node.cap) collect_cdc_callees_expr(*node.cap, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> || std::is_same_v<T, Expr::ArenaCap>) {
                if (node.arena) collect_cdc_callees_expr(*node.arena, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> || std::is_same_v<T, Expr::RwLockNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                if (node.init) collect_cdc_callees_expr(*node.init, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                if (node.target) collect_cdc_callees_expr(*node.target, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                if (node.target) collect_cdc_callees_expr(*node.target, out, depth + 1);
                if (node.delta) collect_cdc_callees_expr(*node.delta, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                if (node.target) collect_cdc_callees_expr(*node.target, out, depth + 1);
                if (node.expected) collect_cdc_callees_expr(*node.expected, out, depth + 1);
                if (node.desired) collect_cdc_callees_expr(*node.desired, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                if (node.condvar) collect_cdc_callees_expr(*node.condvar, out, depth + 1);
                if (node.mutex) collect_cdc_callees_expr(*node.mutex, out, depth + 1);
                if (node.timeout_ns) collect_cdc_callees_expr(*node.timeout_ns, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcClone> || std::is_same_v<T, Expr::ArcDeref> ||
                                 std::is_same_v<T, Expr::ArcStrongCount>) {
                if (node.arc) collect_cdc_callees_expr(*node.arc, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecLen> || std::is_same_v<T, Expr::VecCap> ||
                                 std::is_same_v<T, Expr::VecPop> || std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice>) {
                if (node.vec) collect_cdc_callees_expr(*node.vec, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                if (node.vec) collect_cdc_callees_expr(*node.vec, out, depth + 1);
                if (node.value) collect_cdc_callees_expr(*node.value, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecGet> || std::is_same_v<T, Expr::VecBorrow> ||
                                 std::is_same_v<T, Expr::VecBorrowMut> || std::is_same_v<T, Expr::VecRemove>) {
                if (node.vec) collect_cdc_callees_expr(*node.vec, out, depth + 1);
                if (node.index) collect_cdc_callees_expr(*node.index, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                if (node.value) collect_cdc_callees_expr(*node.value, out, depth + 1);
                if (node.drop_fn) collect_cdc_callees_expr(*node.drop_fn, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                if (node.arc) collect_cdc_callees_expr(*node.arc, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> || std::is_same_v<T, Expr::ArcBorrowRaw> ||
                                 std::is_same_v<T, Expr::ArcCloneRaw>) {
                if (node.raw) collect_cdc_callees_expr(*node.raw, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                if (node.target) collect_cdc_callees_expr(*node.target, out, depth + 1);
                if (node.delta) collect_cdc_callees_expr(*node.delta, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                if (node.target) collect_cdc_callees_expr(*node.target, out, depth + 1);
                if (node.value) collect_cdc_callees_expr(*node.value, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                if (node.operand) collect_cdc_callees_expr(*node.operand, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> || std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                if (node.ptr) collect_cdc_callees_expr(*node.ptr, out, depth + 1);
                if (node.len) collect_cdc_callees_expr(*node.len, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                if (node.slice) collect_cdc_callees_expr(*node.slice, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                if (node.align) collect_cdc_callees_expr(*node.align, out, depth + 1);
                if (node.size) collect_cdc_callees_expr(*node.size, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                if (node.operand) collect_cdc_callees_expr(*node.operand, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp> || std::is_same_v<T, Expr::SliceEq>) {
                if (node.a) collect_cdc_callees_expr(*node.a, out, depth + 1);
                if (node.b) collect_cdc_callees_expr(*node.b, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                if (node.slice) collect_cdc_callees_expr(*node.slice, out, depth + 1);
                if (node.needle) collect_cdc_callees_expr(*node.needle, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                if (node.vec) collect_cdc_callees_expr(*node.vec, out, depth + 1);
                if (node.additional) collect_cdc_callees_expr(*node.additional, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                if (node.vec) collect_cdc_callees_expr(*node.vec, out, depth + 1);
                if (node.src) collect_cdc_callees_expr(*node.src, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe> || std::is_same_v<T, Expr::SliceLoadU16>) {
                if (node.slice) collect_cdc_callees_expr(*node.slice, out, depth + 1);
                if (node.offset) collect_cdc_callees_expr(*node.offset, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                if (node.ptr) collect_cdc_callees_expr(*node.ptr, out, depth + 1);
                if (node.byte_offset) collect_cdc_callees_expr(*node.byte_offset, out, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr> || std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                if (node.ptr) collect_cdc_callees_expr(*node.ptr, out, depth + 1);
            }
        },
        expr.node);
}

void collect_cdc_callees_stmts(const std::vector<Stmt>& stmts, std::vector<std::string>& out, uint32_t depth = 0) {
    if (depth > kMaxIrDepth) return;
    for (const auto& s : stmts) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (node.init.has_value()) collect_cdc_callees_expr(*node.init, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                     std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    collect_cdc_callees_expr(node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    collect_cdc_callees_expr(node.index, out, depth + 1);
                    collect_cdc_callees_expr(node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    collect_cdc_callees_expr(node.offset, out, depth + 1);
                    collect_cdc_callees_expr(node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    collect_cdc_callees_expr(node.dst, out, depth + 1);
                    collect_cdc_callees_expr(node.dst_ofs, out, depth + 1);
                    collect_cdc_callees_expr(node.src, out, depth + 1);
                    collect_cdc_callees_expr(node.src_ofs, out, depth + 1);
                    collect_cdc_callees_expr(node.len, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    collect_cdc_callees_expr(node.target, out, depth + 1);
                    collect_cdc_callees_expr(node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    collect_cdc_callees_expr(node.cond, out, depth + 1);
                    collect_cdc_callees_stmts(node.then_body, out, depth + 1);
                    collect_cdc_callees_stmts(node.else_body, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    collect_cdc_callees_expr(node.cond, out, depth + 1);
                    collect_cdc_callees_stmts(node.body, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    collect_cdc_callees_expr(node.scrutinee, out, depth + 1);
                    for (const auto& arm : node.arms) {
                        collect_cdc_callees_stmts(arm.body, out, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    collect_cdc_callees_expr(node.mutex_expr, out, depth + 1);
                    collect_cdc_callees_stmts(node.body, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    collect_cdc_callees_expr(node.rwlock_expr, out, depth + 1);
                    collect_cdc_callees_stmts(node.body, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    collect_cdc_callees_expr(node.condvar, out, depth + 1);
                    collect_cdc_callees_expr(node.mutex, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                    collect_cdc_callees_expr(node.condvar, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value.has_value()) collect_cdc_callees_expr(*node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    collect_cdc_callees_expr(node.expr, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    collect_cdc_callees_expr(node.vec, out, depth + 1);
                    collect_cdc_callees_expr(node.index, out, depth + 1);
                    collect_cdc_callees_expr(node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    collect_cdc_callees_expr(node.vec, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                    collect_cdc_callees_expr(node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    collect_cdc_callees_expr(node.ptr, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    collect_cdc_callees_expr(node.dst, out, depth + 1);
                    collect_cdc_callees_expr(node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    collect_cdc_callees_expr(node.vec, out, depth + 1);
                    collect_cdc_callees_expr(node.new_len, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe> || std::is_same_v<T, Stmt::SliceStoreU16>) {
                    collect_cdc_callees_expr(node.offset, out, depth + 1);
                    collect_cdc_callees_expr(node.value, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    collect_cdc_callees_expr(node.ns, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                     std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    collect_cdc_callees_expr(node.ptr, out, depth + 1);
                    collect_cdc_callees_expr(node.value, out, depth + 1);
                }
            },
            s.node);
    }
}

std::string format_cdc_binop(BinaryOp op) {
    switch (op) {
        case BinaryOp::Add: return "+";
        case BinaryOp::Sub: return "-";
        case BinaryOp::Mul: return "*";
        case BinaryOp::Div: return "/";
        case BinaryOp::Rem: return "%";
        case BinaryOp::BitAnd: return "&";
        case BinaryOp::BitOr: return "|";
        case BinaryOp::BitXor: return "^";
        case BinaryOp::Shl: return "<<";
        case BinaryOp::Shr: return ">>";
        case BinaryOp::Eq: return "==";
        case BinaryOp::Neq: return "!=";
        case BinaryOp::Lt: return "<";
        case BinaryOp::Lte: return "<=";
        case BinaryOp::Gt: return ">";
        case BinaryOp::Gte: return ">=";
        case BinaryOp::And: return "&&";
        case BinaryOp::Or: return "||";
    }
    return std::string(binary_op_to_string(op));
}

std::string strip_fn_prefix(std::string_view raw) {
    if (const auto q = split_qualified_name(raw); q.has_value()) {
        std::string_view loc = q->local;
        if (loc.starts_with("fn:")) loc.remove_prefix(3);
        return std::string(q->alias) + "::" + std::string(loc);
    }
    if (raw.starts_with("fn:")) raw.remove_prefix(3);
    return std::string(raw);
}

std::string format_cdc_expr(const Expr& expr, uint32_t depth = 0) {
    if (depth > 14) return "...";
    auto join_args = [&](const std::vector<Expr>& args) {
        std::string out;
        for (size_t i = 0; i < args.size(); ++i) {
            if (i > 0) out += ", ";
            out += format_cdc_expr(args[i], depth + 1);
        }
        return out;
    };
    return std::visit(
        [&](const auto& node) -> std::string {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool>) {
                return node.value ? "true" : "false";
            } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                return "\"" + node.value + "\"";
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                return node.name;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                const std::string inner = node.operand ? format_cdc_expr(*node.operand, depth + 1) : "?";
                switch (node.op) {
                    case UnaryOp::Neg:       return "-" + inner;
                    case UnaryOp::Not:       return "!" + inner;
                    case UnaryOp::BitNot:    return "~" + inner;
                    case UnaryOp::BitCtz:    return "bit_ctz(" + inner + ")";
                    case UnaryOp::BitClz:    return "bit_clz(" + inner + ")";
                    case UnaryOp::BitPopcnt: return "bit_popcnt(" + inner + ")";
                    case UnaryOp::BitBswap:  return "bit_bswap(" + inner + ")";
                }
                return "~" + inner;
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                const std::string l = node.lhs ? format_cdc_expr(*node.lhs, depth + 1) : "?";
                const std::string r = node.rhs ? format_cdc_expr(*node.rhs, depth + 1) : "?";
                std::string s = l + " " + format_cdc_binop(node.op) + " " + r;
                return depth > 0 ? ("(" + s + ")") : s;
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                return strip_fn_prefix(node.callee_id) + "(" + join_args(node.args) + ")";
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                const std::string c = node.callee ? format_cdc_expr(*node.callee, depth + 1) : "?";
                return "(*" + c + ")(" + join_args(node.args) + ")";
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                return node.type_name + "{" + join_args(node.field_values) + "}";
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                const std::string b = node.base ? format_cdc_expr(*node.base, depth + 1) : "?";
                return b + "." + node.field_name;
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                std::string s = node.enum_name + "::" + node.variant_name;
                if (node.payload) s += "(" + format_cdc_expr(*node.payload, depth + 1) + ")";
                return s;
            } else if constexpr (std::is_same_v<T, Expr::OkExpr>) {
                return "Ok(" + (node.value ? format_cdc_expr(*node.value, depth + 1) : "") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ErrExpr>) {
                return "Err(" + (node.value ? format_cdc_expr(*node.value, depth + 1) : "") + ")";
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return "len(" + (node.slice ? format_cdc_expr(*node.slice, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                return (node.slice ? format_cdc_expr(*node.slice, depth + 1) : "?") + "[" +
                       (node.index ? format_cdc_expr(*node.index, depth + 1) : "?") + "]";
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                return (node.slice ? format_cdc_expr(*node.slice, depth + 1) : "?") + "[" +
                       (node.start ? format_cdc_expr(*node.start, depth + 1) : "0") + ".." +
                       (node.len ? format_cdc_expr(*node.len, depth + 1) : "?") + "]";
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                return "load_le<" + type_to_string(node.target_type) + ">(" +
                       (node.slice ? format_cdc_expr(*node.slice, depth + 1) : "?") + ", " +
                       (node.offset ? format_cdc_expr(*node.offset, depth + 1) : "0") + ")";
            } else if constexpr (std::is_same_v<T, Expr::Borrow>) {
                return "&" + node.var_name;
            } else if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                return "&mut " + node.var_name;
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                return "*" + (node.operand ? format_cdc_expr(*node.operand, depth + 1) : "?");
            } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                return "(" + type_to_string(node.target_type) + ")(" +
                       (node.operand ? format_cdc_expr(*node.operand, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                return "bitcast<" + type_to_string(node.target_type) + ">(" +
                       (node.operand ? format_cdc_expr(*node.operand, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                return "box_new<" + type_to_string(node.elem_type) + ">(" +
                       (node.value ? format_cdc_expr(*node.value, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                return "buf_alloc<" + type_to_string(node.elem_type) + ">(" +
                       (node.len ? format_cdc_expr(*node.len, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                return "stack_buf_zero<" + type_to_string(node.elem_type) + ", " +
                       std::to_string(node.len) + ">()";
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                return "arena_create(" + (node.cap ? format_cdc_expr(*node.cap, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                std::string s = "arena_alloc(" + node.var_name + ", " +
                                type_to_string(node.elem_type) + ", " +
                                (node.len ? format_cdc_expr(*node.len, depth + 1) : "?");
                if (node.align_bytes > 0) s += ", align=" + std::to_string(node.align_bytes);
                return s + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed>) {
                return "arena_used(" + (node.arena ? format_cdc_expr(*node.arena, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArenaCap>) {
                return "arena_cap(" + (node.arena ? format_cdc_expr(*node.arena, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return "buf_len(" + (node.buf ? format_cdc_expr(*node.buf, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::BufAsSlice>) {
                return "as_slice(" + node.var_name + ")";
            } else if constexpr (std::is_same_v<T, Expr::BufAsMutSlice>) {
                return "as_mut_slice(" + node.var_name + ")";
            } else if constexpr (std::is_same_v<T, Expr::MutexNew>) {
                return "mutex_new(" + (node.init ? format_cdc_expr(*node.init, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                return "rwlock_new(" + (node.init ? format_cdc_expr(*node.init, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::AtomicNew>) {
                return "atomic_new(" + (node.init ? format_cdc_expr(*node.init, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                return "atomic_load(" + (node.target ? format_cdc_expr(*node.target, depth + 1) : "?") +
                       ", " + std::string(memory_order_to_string(node.order)) + ")";
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                return "atomic_fetch_add(" +
                       (node.target ? format_cdc_expr(*node.target, depth + 1) : "?") + ", " +
                       (node.delta ? format_cdc_expr(*node.delta, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                return "atomic_cas(" +
                       (node.target ? format_cdc_expr(*node.target, depth + 1) : "?") + ", " +
                       (node.expected ? format_cdc_expr(*node.expected, depth + 1) : "?") + " -> " +
                       (node.desired ? format_cdc_expr(*node.desired, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                return "spawn(" + strip_fn_prefix(node.callee_id) + ", " + join_args(node.args) + ")";
            } else if constexpr (std::is_same_v<T, Expr::Join>) {
                return "join(" + node.handle_var + ")";
            } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                return "&" + strip_fn_prefix(node.callee_id);
            } else if constexpr (std::is_same_v<T, Expr::FnPtrNull>) {
                return "null<" + type_to_string(node.fn_ptr_type) + ">";
            } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                return "is_null(" + (node.operand ? format_cdc_expr(*node.operand, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::CondVarNew>) {
                return "condvar_new()";
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                return "condvar_wait_timeout(" +
                       (node.condvar ? format_cdc_expr(*node.condvar, depth + 1) : "?") + ", " +
                       (node.mutex ? format_cdc_expr(*node.mutex, depth + 1) : "?") + ", " +
                       (node.timeout_ns ? format_cdc_expr(*node.timeout_ns, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                return "arc_new(" + (node.value ? format_cdc_expr(*node.value, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArcClone>) {
                return "arc_clone(" + (node.arc ? format_cdc_expr(*node.arc, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                return "arc_deref(" + (node.arc ? format_cdc_expr(*node.arc, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArcStrongCount>) {
                return "arc_strong_count(" + (node.arc ? format_cdc_expr(*node.arc, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ClockMonotonicNs>) {
                return "clock_monotonic_ns()";
            } else if constexpr (std::is_same_v<T, Expr::ClockRealtimeNs>) {
                return "clock_realtime_ns()";
            } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                return "vec_new<" + type_to_string(node.elem_type) + ">()";
            } else if constexpr (std::is_same_v<T, Expr::VecLen>) {
                return "vec_len(" + (node.vec ? format_cdc_expr(*node.vec, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::VecCap>) {
                return "vec_cap(" + (node.vec ? format_cdc_expr(*node.vec, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                return "vec_push(" + (node.vec ? format_cdc_expr(*node.vec, depth + 1) : "?") + ", " +
                       (node.value ? format_cdc_expr(*node.value, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::VecPop>) {
                return "vec_pop(" + (node.vec ? format_cdc_expr(*node.vec, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::VecGet>) {
                return (node.vec ? format_cdc_expr(*node.vec, depth + 1) : "?") + "[" +
                       (node.index ? format_cdc_expr(*node.index, depth + 1) : "?") + "]";
            } else if constexpr (std::is_same_v<T, Expr::VecBorrow>) {
                return "&" + (node.vec ? format_cdc_expr(*node.vec, depth + 1) : "?") + "[" +
                       (node.index ? format_cdc_expr(*node.index, depth + 1) : "?") + "]";
            } else if constexpr (std::is_same_v<T, Expr::VecBorrowMut>) {
                return "&mut " + (node.vec ? format_cdc_expr(*node.vec, depth + 1) : "?") + "[" +
                       (node.index ? format_cdc_expr(*node.index, depth + 1) : "?") + "]";
            } else if constexpr (std::is_same_v<T, Expr::VecRemove>) {
                return "vec_remove(" + (node.vec ? format_cdc_expr(*node.vec, depth + 1) : "?") + ", " +
                       (node.index ? format_cdc_expr(*node.index, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::VecAsSlice>) {
                return "vec_as_slice(" + (node.vec ? format_cdc_expr(*node.vec, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::VecAsMutSlice>) {
                return "vec_as_mut_slice(" + (node.vec ? format_cdc_expr(*node.vec, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                return "arc_new_with_drop(" + (node.value ? format_cdc_expr(*node.value, depth + 1) : "?") +
                       ", " + (node.drop_fn ? format_cdc_expr(*node.drop_fn, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                return "arc_into_raw(" + (node.arc ? format_cdc_expr(*node.arc, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw>) {
                return "arc_from_raw<" + type_to_string(node.elem_type) + ">(" +
                       (node.raw ? format_cdc_expr(*node.raw, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArcBorrowRaw>) {
                return "arc_borrow_raw<" + type_to_string(node.elem_type) + ">(" +
                       (node.raw ? format_cdc_expr(*node.raw, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArcCloneRaw>) {
                return "arc_clone_raw<" + type_to_string(node.elem_type) + ">(" +
                       (node.raw ? format_cdc_expr(*node.raw, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                return "atomic_fetch_sub(" +
                       (node.target ? format_cdc_expr(*node.target, depth + 1) : "?") + ", " +
                       (node.delta ? format_cdc_expr(*node.delta, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                return "atomic_swap(" +
                       (node.target ? format_cdc_expr(*node.target, depth + 1) : "?") + ", " +
                       (node.value ? format_cdc_expr(*node.value, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::HandleNull>) {
                return "null<" + node.tag + ">";
            } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                return "is_null(" + (node.operand ? format_cdc_expr(*node.operand, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice>) {
                return "raw_ptr_as_slice(" + (node.ptr ? format_cdc_expr(*node.ptr, depth + 1) : "?") +
                       ", " + (node.len ? format_cdc_expr(*node.len, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                return "raw_ptr_as_mut_slice(" + (node.ptr ? format_cdc_expr(*node.ptr, depth + 1) : "?") +
                       ", " + (node.len ? format_cdc_expr(*node.len, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                return "slice_as_raw_ptr(" + (node.slice ? format_cdc_expr(*node.slice, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::OsErrnoGet>) {
                return "os_errno_get()";
            } else if constexpr (std::is_same_v<T, Expr::CpuCount>) {
                return "cpu_count()";
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                return "aligned_alloc_bytes(" + (node.align ? format_cdc_expr(*node.align, depth + 1) : "?") +
                       ", " + (node.size ? format_cdc_expr(*node.size, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                return "strz_as_slice(" + (node.operand ? format_cdc_expr(*node.operand, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp>) {
                return "slice_cmp(" + (node.a ? format_cdc_expr(*node.a, depth + 1) : "?") + ", " +
                       (node.b ? format_cdc_expr(*node.b, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::SliceEq>) {
                return "slice_eq(" + (node.a ? format_cdc_expr(*node.a, depth + 1) : "?") + ", " +
                       (node.b ? format_cdc_expr(*node.b, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                return "slice_find_byte(" + (node.slice ? format_cdc_expr(*node.slice, depth + 1) : "?") + ", " +
                       (node.needle ? format_cdc_expr(*node.needle, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                return "vec_reserve(" + (node.vec ? format_cdc_expr(*node.vec, depth + 1) : "?") + ", " +
                       (node.additional ? format_cdc_expr(*node.additional, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                return "vec_extend_slice(" + (node.vec ? format_cdc_expr(*node.vec, depth + 1) : "?") + ", " +
                       (node.src ? format_cdc_expr(*node.src, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe>) {
                return "load_be<" + type_to_string(node.target_type) + ">(" +
                       (node.slice ? format_cdc_expr(*node.slice, depth + 1) : "?") + ", " +
                       (node.offset ? format_cdc_expr(*node.offset, depth + 1) : "0") + ")";
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadU16>) {
                return std::string(node.big_endian ? "load_u16_be(" : "load_u16_le(") +
                       (node.slice ? format_cdc_expr(*node.slice, depth + 1) : "?") + ", " +
                       (node.offset ? format_cdc_expr(*node.offset, depth + 1) : "0") + ")";
            } else if constexpr (std::is_same_v<T, Expr::VarAddrMut>) {
                return "&mut_raw(" + node.var_name + ")";
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                return "raw_ptr_offset(" + (node.ptr ? format_cdc_expr(*node.ptr, depth + 1) : "?") + ", " +
                       (node.byte_offset ? format_cdc_expr(*node.byte_offset, depth + 1) : "0") + ")";
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                return "raw_ptr_load_ptr(" + (node.ptr ? format_cdc_expr(*node.ptr, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                return "raw_ptr_load_" + type_to_string(node.value_type) + "(" +
                       (node.ptr ? format_cdc_expr(*node.ptr, depth + 1) : "?") + ")";
            } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                return "sizeof<" + type_to_string(node.target_type) + ">()";
            }
        },
        expr.node);
}

constexpr size_t kMaxCdcAstBlocks = 64;

void emit_cdc_stmt_blocks(const std::vector<Stmt>& stmts,
                          std::vector<WorkspaceCdcBlock>& out,
                          int indent = 0) {
    for (const auto& s : stmts) {
        if (out.size() >= kMaxCdcAstBlocks) {
            if (out.back().op != "TRUNCATED") {
                out.push_back(WorkspaceCdcBlock{"TRUNCATED", "#64748b", {"additional statements omitted"}, indent});
            }
            return;
        }
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    std::vector<std::string> args = {node.name + ": " + type_to_string(node.type)};
                    if (node.init.has_value()) {
                        args.push_back("= " + format_cdc_expr(*node.init));
                    }
                    out.push_back(WorkspaceCdcBlock{"LET", "#38bdf8", std::move(args), indent});
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    out.push_back(WorkspaceCdcBlock{
                        "SET", "#38bdf8", {node.name, "= " + format_cdc_expr(node.value)}, indent});
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                    out.push_back(WorkspaceCdcBlock{
                        "FIELD_SET",
                        "#38bdf8",
                        {node.var_name + "." + node.field_name, "= " + format_cdc_expr(node.value)},
                        indent});
                } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                    out.push_back(WorkspaceCdcBlock{
                        "DEREF_SET",
                        "#38bdf8",
                        {"*" + node.var_name, "= " + format_cdc_expr(node.value)},
                        indent});
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    out.push_back(WorkspaceCdcBlock{
                        "IF", "#8b5cf6", {format_cdc_expr(node.cond)}, indent});
                    emit_cdc_stmt_blocks(node.then_body, out, indent + 1);
                    if (!node.else_body.empty() && out.size() < kMaxCdcAstBlocks) {
                        out.push_back(WorkspaceCdcBlock{"ELSE", "#8b5cf6", {}, indent});
                        emit_cdc_stmt_blocks(node.else_body, out, indent + 1);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    out.push_back(WorkspaceCdcBlock{
                        "WHILE", "#8b5cf6", {format_cdc_expr(node.cond)}, indent});
                    for (const auto& inv : node.invariants) {
                        if (out.size() < kMaxCdcAstBlocks) {
                            out.push_back(WorkspaceCdcBlock{
                                "INVARIANT", "#f59e0b", {format_cdc_expr(inv)}, indent + 1});
                        }
                    }
                    if (node.decreases.has_value() && out.size() < kMaxCdcAstBlocks) {
                        out.push_back(WorkspaceCdcBlock{
                            "DECREASES", "#f59e0b", {format_cdc_expr(*node.decreases)}, indent + 1});
                    }
                    emit_cdc_stmt_blocks(node.body, out, indent + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    out.push_back(WorkspaceCdcBlock{
                        "MATCH", "#8b5cf6", {format_cdc_expr(node.scrutinee)}, indent});
                    for (const auto& arm : node.arms) {
                        if (out.size() >= kMaxCdcAstBlocks) break;
                        std::string pat = arm.variant_name;
                        if (arm.bind_name.has_value()) pat += "(" + *arm.bind_name + ")";
                        out.push_back(WorkspaceCdcBlock{"ARM", "#a855f7", {pat}, indent + 1});
                        emit_cdc_stmt_blocks(arm.body, out, indent + 2);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    out.push_back(WorkspaceCdcBlock{
                        "SLICE_SET",
                        "#06b6d4",
                        {node.var_name + "[" + format_cdc_expr(node.index) + "]",
                         "= " + format_cdc_expr(node.value)},
                        indent});
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    out.push_back(WorkspaceCdcBlock{
                        "SLICE_COPY",
                        "#06b6d4",
                        {format_cdc_expr(node.dst) + "@" + format_cdc_expr(node.dst_ofs),
                         "<- " + format_cdc_expr(node.src) + "@" + format_cdc_expr(node.src_ofs),
                         "len=" + format_cdc_expr(node.len)},
                        indent});
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    out.push_back(WorkspaceCdcBlock{
                        "SLICE_STORE_" + type_to_string(node.value_type),
                        "#06b6d4",
                        {node.var_name + "@" + format_cdc_expr(node.offset),
                         format_cdc_expr(node.value)},
                        indent});
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    out.push_back(WorkspaceCdcBlock{
                        "ATOMIC_STORE",
                        "#ec4899",
                        {format_cdc_expr(node.target), format_cdc_expr(node.value),
                         std::string(memory_order_to_string(node.order))},
                        indent});
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    out.push_back(WorkspaceCdcBlock{
                        "WITH_LOCK",
                        "#ec4899",
                        {format_cdc_expr(node.mutex_expr), "as " + node.guard_name},
                        indent});
                    emit_cdc_stmt_blocks(node.body, out, indent + 1);
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock>) {
                    out.push_back(WorkspaceCdcBlock{
                        "WITH_RLOCK",
                        "#ec4899",
                        {format_cdc_expr(node.rwlock_expr), "as " + node.guard_name},
                        indent});
                    emit_cdc_stmt_blocks(node.body, out, indent + 1);
                } else if constexpr (std::is_same_v<T, Stmt::WithWriteLock>) {
                    out.push_back(WorkspaceCdcBlock{
                        "WITH_WLOCK",
                        "#ec4899",
                        {format_cdc_expr(node.rwlock_expr), "as " + node.guard_name},
                        indent});
                    emit_cdc_stmt_blocks(node.body, out, indent + 1);
                } else if constexpr (std::is_same_v<T, Stmt::ArenaReset>) {
                    out.push_back(WorkspaceCdcBlock{
                        "ARENA_RESET", "#06b6d4", {node.var_name}, indent});
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    out.push_back(WorkspaceCdcBlock{
                        "CONDVAR_WAIT",
                        "#ec4899",
                        {format_cdc_expr(node.condvar), format_cdc_expr(node.mutex)},
                        indent});
                } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                    out.push_back(WorkspaceCdcBlock{
                        node.all ? "CONDVAR_NOTIFY_ALL" : "CONDVAR_NOTIFY_ONE",
                        "#ec4899",
                        {format_cdc_expr(node.condvar)},
                        indent});
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    std::vector<std::string> args;
                    if (node.value.has_value()) {
                        args.push_back(format_cdc_expr(*node.value));
                    }
                    out.push_back(WorkspaceCdcBlock{"RET", "#10b981", std::move(args), indent});
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    const bool is_call = std::holds_alternative<Expr::Call>(node.expr.node) ||
                                         std::holds_alternative<Expr::CallIndirect>(node.expr.node);
                    out.push_back(WorkspaceCdcBlock{
                        is_call ? "CALL" : "EXPR",
                        is_call ? "#6366f1" : "#64748b",
                        {format_cdc_expr(node.expr)},
                        indent});
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    out.push_back(WorkspaceCdcBlock{
                        "VEC_SET",
                        "#06b6d4",
                        {format_cdc_expr(node.vec) + "[" + format_cdc_expr(node.index) + "]",
                         "= " + format_cdc_expr(node.value)},
                        indent});
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    out.push_back(WorkspaceCdcBlock{"VEC_CLEAR", "#06b6d4", {format_cdc_expr(node.vec)}, indent});
                } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                    out.push_back(WorkspaceCdcBlock{"OS_ERRNO_SET", "#f59e0b", {format_cdc_expr(node.value)}, indent});
                } else if constexpr (std::is_same_v<T, Stmt::ThreadYield>) {
                    out.push_back(WorkspaceCdcBlock{"THREAD_YIELD", "#ec4899", {}, indent});
                } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    out.push_back(WorkspaceCdcBlock{"ALIGNED_FREE", "#06b6d4", {format_cdc_expr(node.ptr)}, indent});
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    out.push_back(WorkspaceCdcBlock{"SLICE_FILL", "#06b6d4",
                        {format_cdc_expr(node.dst), format_cdc_expr(node.value)}, indent});
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    out.push_back(WorkspaceCdcBlock{"VEC_TRUNCATE", "#06b6d4",
                        {format_cdc_expr(node.vec), format_cdc_expr(node.new_len)}, indent});
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe>) {
                    out.push_back(WorkspaceCdcBlock{"SLICE_STORE_BE_" + type_to_string(node.value_type), "#06b6d4",
                        {node.var_name + "@" + format_cdc_expr(node.offset), format_cdc_expr(node.value)}, indent});
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreU16>) {
                    out.push_back(WorkspaceCdcBlock{node.big_endian ? "SLICE_STORE_U16_BE" : "SLICE_STORE_U16_LE", "#06b6d4",
                        {node.var_name + "@" + format_cdc_expr(node.offset), format_cdc_expr(node.value)}, indent});
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    out.push_back(WorkspaceCdcBlock{"THREAD_SLEEP_NS", "#ec4899", {format_cdc_expr(node.ns)}, indent});
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr>) {
                    out.push_back(WorkspaceCdcBlock{"RAW_PTR_STORE_PTR", "#f59e0b",
                        {format_cdc_expr(node.ptr), format_cdc_expr(node.value)}, indent});
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    out.push_back(WorkspaceCdcBlock{"RAW_PTR_STORE_" + type_to_string(node.value_type), "#f59e0b",
                        {format_cdc_expr(node.ptr), format_cdc_expr(node.value)}, indent});
                }
            },
            s.node);
    }
}

void collect_cdc_type_refs(const TelosType& t,
                           bool is_mut,
                           std::vector<std::pair<std::string, bool>>& out,
                           uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) return;
    if (t.kind == TypeKind::Struct || t.kind == TypeKind::Enum || t.kind == TypeKind::TypeApp) {
        if (!t.name.empty()) {
            out.emplace_back(t.name, is_mut);
        }
    }
    const bool child_mut = is_mut || (t.kind == TypeKind::MutRef);
    if (t.elem) collect_cdc_type_refs(*t.elem, child_mut, out, depth + 1);
    if (t.err_type) collect_cdc_type_refs(*t.err_type, false, out, depth + 1);
    for (const auto& a : t.type_args) collect_cdc_type_refs(a, false, out, depth + 1);
    for (const auto& p : t.fn_params) collect_cdc_type_refs(p, false, out, depth + 1);
}

std::string format_fn_signature(const FuncDecl& fn) {
    std::string sig = "(";
    for (size_t i = 0; i < fn.params.size(); ++i) {
        if (i > 0) sig += ", ";
        sig += fn.params[i].name + ": " + type_to_string(fn.params[i].type);
    }
    sig += ") -> " + type_to_string(fn.ret_type);
    return sig;
}

}  // namespace

TelosWorkspace::TelosWorkspace(std::filesystem::path root_dir,
                               WorkspaceManifest manifest,
                               std::unique_ptr<IWorkspaceStore> store)
    : root_dir_(std::move(root_dir)),
      manifest_(std::move(manifest)),
      store_(std::move(store)) {}

TelosWorkspace::~TelosWorkspace() {
    if (store_) {
        try {
            store_->flush();
        } catch (...) {
        }
    }
}

WorkspaceOpenResult TelosWorkspace::init(const std::filesystem::path& dir,
                                         std::string workspace_name,
                                         std::string default_format) {
    WorkspaceOpenResult res;
    if (workspace_name.empty()) {
        res.error = "workspace_name must not be empty";
        res.diagnostics.push_back(make_ws_diag(
            ErrorCode::MissingRequiredAttr, "EmptyWorkspaceName", "$.workspace_name", res.error));
        return res;
    }
    if (default_format != "sexpr" && default_format != "json") {
        res.error = "default_format must be 'sexpr' or 'json'";
        res.diagnostics.push_back(make_ws_diag(
            ErrorCode::DomainValidationFailed, "InvalidWorkspaceFormat", "$.default_format",
            res.error, "sexpr | json", default_format));
        return res;
    }

    std::error_code ec;
    std::filesystem::create_directories(dir, ec);
    if (ec) {
        res.error = "Failed to create workspace directory '" + dir.string() + "': " + ec.message();
        return res;
    }

    const std::filesystem::path root = std::filesystem::weakly_canonical(dir, ec);
    if (ec) {
        res.error = "Failed to canonicalize workspace directory: " + ec.message();
        return res;
    }

    if (std::filesystem::exists(root / kWorkspaceManifestFilename, ec)) {
        res.error = "Workspace already initialized at '" +
                    (root / kWorkspaceManifestFilename).string() + "'";
        res.diagnostics.push_back(make_ws_diag(
            ErrorCode::DuplicateDefinition, "WorkspaceAlreadyInitialized", "$", res.error));
        return res;
    }

    WorkspaceManifest manifest;
    manifest.schema_version = 1;
    manifest.workspace_name = std::move(workspace_name);
    manifest.default_format = std::move(default_format);
    manifest.build = WorkspaceBuildConfig{};

    if (auto save_res = save_workspace_manifest_atomic(root, manifest); !save_res.ok) {
        res.error = save_res.error;
        return res;
    }
    if (auto gi_res = ensure_gitignore_entry(root, ".telos_ws/"); !gi_res.ok) {
        res.error = gi_res.error;
        return res;
    }

    const std::filesystem::path ws_state_dir = root / kWorkspaceStateDirName;
    std::filesystem::create_directories(ws_state_dir / "obj", ec);

    auto store_res = make_l3kvg_workspace_store(ws_state_dir / "l3kvg");
    if (!store_res.ok || !store_res.store) {
        res.error = store_res.error;
        return res;
    }

    StoredWorkspaceMeta meta;
    meta.schema_version = manifest.schema_version;
    meta.telos_version = std::string(kTelosVersion);
    meta.manifest_sha256 = compute_manifest_file_sha256(root);
    meta.epoch = 0;
    meta.topological_order = {};
    store_res.store->save_meta(meta);
    store_res.store->flush();

    res.workspace = std::unique_ptr<TelosWorkspace>(
        new TelosWorkspace(root, std::move(manifest), std::move(store_res.store)));
    res.ok = true;
    return res;
}

WorkspaceOpenResult TelosWorkspace::open(const std::filesystem::path& dir) {
    WorkspaceOpenResult res;
    auto man_res = load_workspace_manifest(dir);
    if (!man_res.ok) {
        res.error = man_res.error;
        res.diagnostics = std::move(man_res.diagnostics);
        return res;
    }

    std::error_code ec;
    std::filesystem::path root = dir;
    if (std::filesystem::is_regular_file(dir, ec) &&
        dir.filename() == kWorkspaceManifestFilename) {
        root = dir.parent_path();
        if (root.empty()) {
            root = std::filesystem::current_path(ec);
        }
    }
    root = std::filesystem::weakly_canonical(root, ec);
    if (ec) {
        res.error = "Failed to canonicalize workspace directory: " + ec.message();
        return res;
    }

    const std::filesystem::path ws_state_dir = root / kWorkspaceStateDirName;
    std::filesystem::create_directories(ws_state_dir / "obj", ec);

    auto store_res = make_l3kvg_workspace_store(ws_state_dir / "l3kvg");
    if (!store_res.ok || !store_res.store) {
        res.error = store_res.error;
        return res;
    }

    return open_with_store(dir, std::move(store_res.store));
}

WorkspaceOpenResult TelosWorkspace::open_with_store(const std::filesystem::path& dir,
                                                    std::unique_ptr<IWorkspaceStore> store) {
    WorkspaceOpenResult res;
    if (!store) {
        res.error = "Null workspace store passed to open_with_store";
        return res;
    }
    auto man_res = load_workspace_manifest(dir);
    if (!man_res.ok) {
        res.error = man_res.error;
        res.diagnostics = std::move(man_res.diagnostics);
        return res;
    }

    std::error_code ec;
    std::filesystem::path root = dir;
    if (std::filesystem::is_regular_file(dir, ec) &&
        dir.filename() == kWorkspaceManifestFilename) {
        root = dir.parent_path();
        if (root.empty()) {
            root = std::filesystem::current_path(ec);
        }
    }
    root = std::filesystem::weakly_canonical(root, ec);
    if (ec) {
        res.error = "Failed to canonicalize workspace directory: " + ec.message();
        return res;
    }

    const std::filesystem::path ws_state_dir = root / kWorkspaceStateDirName;
    std::filesystem::create_directories(ws_state_dir / "obj", ec);

    auto ws = std::unique_ptr<TelosWorkspace>(
        new TelosWorkspace(root, std::move(man_res.manifest), std::move(store)));

    auto sync_res = ws->sync(/*force_rebuild=*/false);
    if (!sync_res.ok) {
        res.error = sync_res.diagnostics.empty() ? "Failed to sync workspace"
                                                 : sync_res.diagnostics.front().message;
        res.diagnostics = std::move(sync_res.diagnostics);
        return res;
    }

    res.workspace = std::move(ws);
    res.sync_result = std::move(sync_res);
    res.ok = true;
    return res;
}

WorkspaceSyncResult TelosWorkspace::sync(bool force_rebuild) {
    WorkspaceSyncResult res;

    auto man_res = load_workspace_manifest(root_dir_);
    if (!man_res.ok) {
        res.diagnostics = std::move(man_res.diagnostics);
        return res;
    }
    const WorkspaceManifest next_manifest = std::move(man_res.manifest);

    const auto existing_meta = store_->load_meta();
    const bool cold_or_rebuild =
        force_rebuild || !existing_meta.has_value() || existing_meta->telos_version != kTelosVersion;
    res.rebuilt_store = cold_or_rebuild;

    std::vector<TelosModule> loaded_mods;
    loaded_mods.reserve(next_manifest.modules.size());
    std::vector<StoredModuleRecord> staged_module_records;
    staged_module_records.reserve(next_manifest.modules.size());

    std::unordered_map<std::string, std::string> next_src_hashes;
    std::unordered_map<std::string, std::string> next_iface_hashes;
    std::unordered_set<std::string> manifest_mod_names;
    std::unordered_set<std::string> next_root_mod_names;
    std::unordered_set<std::string> next_dep_mod_names;
    std::unordered_map<std::string, std::string> seen_module_owner;
    std::unordered_set<std::string> direct_dirty;
    std::unordered_set<std::string> iface_changed;

    for (size_t i = 0; i < next_manifest.modules.size(); ++i) {
        const auto& entry = next_manifest.modules[i];
        manifest_mod_names.insert(entry.name);
        next_root_mod_names.insert(entry.name);
        seen_module_owner.emplace(entry.name, next_manifest.workspace_name + " (root)");

        std::filesystem::path resolved_path;
        if (!is_safe_workspace_relative_path(root_dir_, entry.path, &resolved_path)) {
            res.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed,
                "UnsafeModulePath",
                "$.modules[" + std::to_string(i) + "].path",
                "Module path '" + entry.path + "' escapes workspace root"));
            continue;
        }

        const auto file_text = read_file_bytes(resolved_path);
        if (!file_text.has_value()) {
            res.diagnostics.push_back(make_ws_diag(
                ErrorCode::MissingRequiredAttr,
                "ModuleFileNotFound",
                "$.modules[" + std::to_string(i) + "].path",
                "Could not read module file '" + resolved_path.string() + "'"));
            continue;
        }

        const std::string src_sha = dendron::synth::sha256_hex(std::string_view(*file_text));
        const auto stored = store_->load_module(entry.name);

        bool loaded_from_store = false;
        if (!cold_or_rebuild && stored.has_value() && stored->source_sha256 == src_sha &&
            stored->rel_path == entry.path && !stored->lite3_blob.empty()) {
            auto decoded = decode_lite3(std::span<const uint8_t>(
                stored->lite3_blob.data(), stored->lite3_blob.size()));
            if (decoded.ok && decoded.value.module_name == entry.name) {
                next_src_hashes.emplace(entry.name, src_sha);
                next_iface_hashes.emplace(entry.name, stored->interface_sha256);
                loaded_mods.push_back(std::move(decoded.value));
                loaded_from_store = true;
            }
        }

        if (!loaded_from_store) {
            auto parsed = decode_telos_auto(*file_text);
            if (!parsed.ok) {
                for (auto& d : parsed.diagnostics) {
                    d.json_path = entry.name + ":" + d.json_path;
                    res.diagnostics.push_back(std::move(d));
                }
                continue;
            }
            if (parsed.value.module_name != entry.name) {
                res.diagnostics.push_back(make_ws_diag(
                    ErrorCode::DomainValidationFailed,
                    "ModuleNameMismatch",
                    "$.modules[" + std::to_string(i) + "].name",
                    "Manifest module name '" + entry.name + "' does not match file module_name '" +
                        parsed.value.module_name + "'",
                    entry.name,
                    parsed.value.module_name));
                continue;
            }

            const std::string iface_sha = compute_interface_sha256(parsed.value);
            auto enc = encode_lite3(parsed.value);
            if (!enc.ok) {
                for (auto& d : enc.diagnostics) {
                    res.diagnostics.push_back(std::move(d));
                }
                continue;
            }

            StoredModuleRecord rec;
            rec.module_name = entry.name;
            rec.rel_path = entry.path;
            rec.source_sha256 = src_sha;
            rec.interface_sha256 = iface_sha;
            rec.lite3_blob.assign(enc.value.data(), enc.value.data() + enc.value.size());
            staged_module_records.push_back(std::move(rec));

            res.synced_modules.push_back(entry.name);
            direct_dirty.insert(entry.name);
            if (!stored.has_value() || stored->interface_sha256 != iface_sha) {
                iface_changed.insert(entry.name);
            }

            next_src_hashes.emplace(entry.name, src_sha);
            next_iface_hashes.emplace(entry.name, iface_sha);
            loaded_mods.push_back(std::move(parsed.value));
        }
    }

    // Recursively discover and load cross-workspace dependencies (DFS with cycle detection)
    std::vector<ResolvedDependencyWorkspace> next_resolved_deps;
    std::unordered_map<std::string, size_t> visited_dep_by_canon;
    std::vector<std::pair<std::filesystem::path, std::string>> visiting_stack;
    std::filesystem::path root_canon;
    {
        std::error_code ec;
        root_canon = std::filesystem::weakly_canonical(root_dir_, ec);
        if (ec) {
            root_canon = root_dir_;
        }
        visiting_stack.emplace_back(root_canon, next_manifest.workspace_name);
    }

    auto normalize_dep_path_for_lock = [&](const std::filesystem::path& dep_canon) -> std::string {
        std::filesystem::path rel = dep_canon.lexically_relative(root_canon);
        std::string posix = rel.generic_string();
        if (posix.empty()) {
            posix = dep_canon.generic_string();
        }
        return posix;
    };

    auto discover_deps = [&](auto&& self,
                             const std::filesystem::path& cur_root,
                             const WorkspaceManifest& cur_manifest,
                             bool is_root,
                             const std::string& parent_prefix) -> void {
        struct IndexedDep {
            size_t orig_idx;
            WorkspaceDependency dep;
        };
        std::vector<IndexedDep> sorted_deps;
        sorted_deps.reserve(cur_manifest.dependencies.size());
        for (size_t idx = 0; idx < cur_manifest.dependencies.size(); ++idx) {
            sorted_deps.push_back(IndexedDep{idx, cur_manifest.dependencies[idx]});
        }
        std::sort(sorted_deps.begin(), sorted_deps.end(),
                  [](const IndexedDep& a, const IndexedDep& b) {
                      if (a.dep.name != b.dep.name) return a.dep.name < b.dep.name;
                      if (a.dep.path != b.dep.path) return a.dep.path < b.dep.path;
                      return a.orig_idx < b.orig_idx;
                  });

        std::unordered_set<std::string> seen_local_dep_canons;

        for (const auto& item : sorted_deps) {
            const auto& dep = item.dep;
            const std::string dep_jp =
                parent_prefix + "$.dependencies[" + std::to_string(item.orig_idx) + "]";

            if (!is_valid_workspace_dependency_path(dep.path)) {
                res.diagnostics.push_back(make_ws_diag(
                    ErrorCode::DomainValidationFailed,
                    "InvalidDependencyPath",
                    dep_jp + ".path",
                    "Dependency '" + dep.name + "' has invalid path '" + dep.path + "'"));
                continue;
            }

            std::error_code ec;
            std::filesystem::path raw_p(dep.path);
            std::filesystem::path joined = raw_p.is_absolute() ? raw_p : (cur_root / raw_p);
            std::filesystem::path dep_canon = std::filesystem::weakly_canonical(joined, ec);
            if (ec || !std::filesystem::is_directory(dep_canon, ec) ||
                !std::filesystem::is_regular_file(dep_canon / kWorkspaceManifestFilename, ec)) {
                res.diagnostics.push_back(make_ws_diag(
                    ErrorCode::MissingRequiredAttr,
                    "DependencyNotFound",
                    dep_jp + ".path",
                    "Dependency '" + dep.name + "' at '" + dep.path +
                        "' does not point to a directory containing " +
                        std::string(kWorkspaceManifestFilename),
                    "existing directory with telos.workspace.json",
                    dep.path));
                continue;
            }

            // Cycle detection against active DFS stack
            auto cyc_it = std::find_if(
                visiting_stack.begin(), visiting_stack.end(),
                [&](const auto& st_item) { return st_item.first == dep_canon; });
            if (cyc_it != visiting_stack.end()) {
                std::string chain;
                for (auto it = cyc_it; it != visiting_stack.end(); ++it) {
                    if (!chain.empty()) chain += " -> ";
                    chain += it->second;
                }
                chain += " -> " + cyc_it->second;
                res.diagnostics.push_back(make_ws_diag(
                    ErrorCode::DomainValidationFailed,
                    "DependencyCycle",
                    dep_jp,
                    "Circular workspace dependency detected: " + chain,
                    "acyclic dependency graph",
                    chain));
                continue;
            }

            const std::string canon_key = dep_canon.string();
            if (!seen_local_dep_canons.insert(canon_key).second) {
                res.diagnostics.push_back(make_ws_diag(
                    ErrorCode::DuplicateDefinition,
                    "DuplicateDependencyPath",
                    dep_jp + ".path",
                    "Duplicate dependency path '" + dep.path + "' resolving to '" +
                        normalize_dep_path_for_lock(dep_canon) + "' in manifest",
                    "unique dependency workspace directory",
                    dep.path));
                continue;
            }

            const std::string norm_lock_path = normalize_dep_path_for_lock(dep_canon);

            if (auto vit = visited_dep_by_canon.find(canon_key);
                vit != visited_dep_by_canon.end()) {
                // Diamond dependency: already loaded transitively. If declared directly by root,
                // prefer root's direct name/git/rev metadata while preserving canonical root-relative path.
                if (is_root) {
                    auto& existing = next_resolved_deps[vit->second];
                    existing.name = dep.name;
                    existing.declared_path = norm_lock_path;
                    existing.git = dep.git;
                    existing.rev = dep.rev;
                }
                continue;
            }

            auto dep_man_res = load_workspace_manifest(dep_canon);
            if (!dep_man_res.ok) {
                for (auto& d : dep_man_res.diagnostics) {
                    d.json_path = parent_prefix + "dep:" + dep.name + ":" + d.json_path;
                    res.diagnostics.push_back(std::move(d));
                }
                continue;
            }

            const auto dep_manifest_bytes =
                read_file_bytes(dep_canon / kWorkspaceManifestFilename);
            if (!dep_manifest_bytes.has_value()) {
                res.diagnostics.push_back(make_ws_diag(
                    ErrorCode::DomainValidationFailed,
                    "DependencyManifestReadError",
                    dep_jp + ".path",
                    "Failed to read manifest for dependency '" + dep.name + "'"));
                continue;
            }

            visiting_stack.emplace_back(dep_canon, dep.name);

            ResolvedDependencyWorkspace rdw;
            rdw.name = dep.name;
            rdw.declared_path = norm_lock_path;
            rdw.git = dep.git;
            rdw.rev = dep.rev;
            rdw.root_dir = dep_canon;
            rdw.workspace_name = dep_man_res.manifest.workspace_name;

            const std::string next_prefix = parent_prefix + "dep:" + dep.name + ":";
            const std::string owner_label =
                dep.name + " (" + dep_man_res.manifest.workspace_name + ")";

            for (size_t mi = 0; mi < dep_man_res.manifest.modules.size(); ++mi) {
                const auto& mentry = dep_man_res.manifest.modules[mi];
                const std::string mod_jp =
                    next_prefix + "$.modules[" + std::to_string(mi) + "]";

                if (auto own_it = seen_module_owner.find(mentry.name);
                    own_it != seen_module_owner.end()) {
                    res.diagnostics.push_back(make_ws_diag(
                        ErrorCode::DuplicateDefinition,
                        "ModuleNameCollision",
                        mod_jp + ".name",
                        "Module '" + mentry.name + "' in dependency '" + owner_label +
                            "' collides with module already defined in '" + own_it->second + "'",
                        "unique module name across workspace and dependencies",
                        mentry.name));
                    continue;
                }
                seen_module_owner.emplace(mentry.name, owner_label);

                std::filesystem::path mod_abs;
                if (!is_safe_workspace_relative_path(dep_canon, mentry.path, &mod_abs)) {
                    res.diagnostics.push_back(make_ws_diag(
                        ErrorCode::DomainValidationFailed,
                        "UnsafeModulePath",
                        mod_jp + ".path",
                        "Dependency module path '" + mentry.path +
                            "' escapes dependency workspace root"));
                    continue;
                }

                const auto file_text = read_file_bytes(mod_abs);
                if (!file_text.has_value()) {
                    res.diagnostics.push_back(make_ws_diag(
                        ErrorCode::MissingRequiredAttr,
                        "ModuleFileNotFound",
                        mod_jp + ".path",
                        "Could not read dependency module file '" + mod_abs.string() + "'"));
                    continue;
                }

                const std::string src_sha = dendron::synth::sha256_hex(std::string_view(*file_text));
                const std::string dep_cache_tag = "@dep:" + canon_key + ":" + mentry.path;
                const auto stored = store_->load_module(mentry.name);

                TelosModule dep_mod;
                std::string iface_sha;
                bool loaded_from_store = false;
                if (!cold_or_rebuild && stored.has_value() && stored->source_sha256 == src_sha &&
                    stored->rel_path == dep_cache_tag && !stored->lite3_blob.empty()) {
                    auto decoded = decode_lite3(std::span<const uint8_t>(
                        stored->lite3_blob.data(), stored->lite3_blob.size()));
                    if (decoded.ok && decoded.value.module_name == mentry.name) {
                        dep_mod = std::move(decoded.value);
                        iface_sha = stored->interface_sha256;
                        loaded_from_store = true;
                    }
                }

                if (!loaded_from_store) {
                    auto parsed = decode_telos_auto(*file_text);
                    if (!parsed.ok) {
                        for (auto& d : parsed.diagnostics) {
                            d.json_path = next_prefix + mentry.name + ":" + d.json_path;
                            res.diagnostics.push_back(std::move(d));
                        }
                        continue;
                    }
                    if (parsed.value.module_name != mentry.name) {
                        res.diagnostics.push_back(make_ws_diag(
                            ErrorCode::DomainValidationFailed,
                            "ModuleNameMismatch",
                            mod_jp + ".name",
                            "Dependency manifest module name '" + mentry.name +
                                "' does not match file module_name '" + parsed.value.module_name + "'",
                            mentry.name,
                            parsed.value.module_name));
                        continue;
                    }

                    iface_sha = compute_interface_sha256(parsed.value);
                    auto enc = encode_lite3(parsed.value);
                    if (!enc.ok) {
                        for (auto& d : enc.diagnostics) {
                            res.diagnostics.push_back(std::move(d));
                        }
                        continue;
                    }

                    StoredModuleRecord rec;
                    rec.module_name = mentry.name;
                    rec.rel_path = dep_cache_tag;
                    rec.source_sha256 = src_sha;
                    rec.interface_sha256 = iface_sha;
                    rec.lite3_blob.assign(enc.value.data(), enc.value.data() + enc.value.size());
                    staged_module_records.push_back(std::move(rec));

                    res.synced_modules.push_back(mentry.name);
                    direct_dirty.insert(mentry.name);
                    if (!stored.has_value() || stored->interface_sha256 != iface_sha) {
                        iface_changed.insert(mentry.name);
                    }
                    dep_mod = std::move(parsed.value);
                }

                const std::string mod_sha = compute_module_sha256(dep_mod);
                rdw.modules.push_back(ResolvedDependencyModule{
                    mentry.name,
                    mentry.path,
                    mod_abs.lexically_normal(),
                    src_sha,
                    mod_sha,
                    iface_sha,
                });

                manifest_mod_names.insert(mentry.name);
                next_dep_mod_names.insert(mentry.name);
                next_src_hashes.emplace(mentry.name, src_sha);
                next_iface_hashes.emplace(mentry.name, iface_sha);
                loaded_mods.push_back(std::move(dep_mod));
            }

            std::sort(rdw.modules.begin(), rdw.modules.end(),
                      [](const ResolvedDependencyModule& a, const ResolvedDependencyModule& b) {
                          if (a.name != b.name) return a.name < b.name;
                          return a.rel_path < b.rel_path;
                      });
            rdw.workspace_sha256 = compute_dep_workspace_sha256(
                rdw.workspace_name, std::string_view(*dep_manifest_bytes), rdw.modules);
            rdw.interface_sha256 = compute_dep_interface_sha256(rdw.modules);

            const size_t dep_idx = next_resolved_deps.size();
            next_resolved_deps.push_back(std::move(rdw));
            visited_dep_by_canon.emplace(canon_key, dep_idx);

            // Recurse into transitive dependencies
            self(self, dep_canon, dep_man_res.manifest, /*is_root=*/false, next_prefix);

            visiting_stack.pop_back();
        }
    };

    auto resolve_bundled_stdlib_dir = [&]() -> std::optional<std::filesystem::path> {
        auto check_dir = [](const std::filesystem::path& p) -> std::optional<std::filesystem::path> {
            std::error_code ec;
            if (!p.empty() && std::filesystem::is_regular_file(p / kWorkspaceManifestFilename, ec)) {
                auto canon = std::filesystem::weakly_canonical(p, ec);
                return ec ? p : canon;
            }
            return std::nullopt;
        };
        if (const char* env_dir = std::getenv("TELOS_STDLIB_DIR"); env_dir != nullptr && *env_dir != '\0') {
            if (auto found = check_dir(std::filesystem::path(env_dir))) return found;
        }
        {
            std::error_code ec;
            const auto exe_path = std::filesystem::read_symlink("/proc/self/exe", ec);
            if (!ec && !exe_path.empty()) {
                const auto exe_dir = exe_path.parent_path();
                if (auto found = check_dir(exe_dir / ".." / "share" / "telos" / "stdlib")) return found;
                if (auto found = check_dir(exe_dir / ".." / "stdlib")) return found;
            }
        }
#ifdef TELOS_BUNDLED_STDLIB_DIR
        if (auto found = check_dir(std::filesystem::path(TELOS_BUNDLED_STDLIB_DIR))) return found;
#endif
        return std::nullopt;
    };

    WorkspaceManifest effective_root_manifest = next_manifest;
    if (const auto stdlib_dir = resolve_bundled_stdlib_dir();
        stdlib_dir.has_value() && *stdlib_dir != root_canon) {
        bool already_has_stdlib = false;
        for (const auto& dep : effective_root_manifest.dependencies) {
            if (dep.name == "std" || dep.name == "telos_stdlib") {
                already_has_stdlib = true;
                break;
            }
            std::error_code ec;
            std::filesystem::path rp(dep.path);
            std::filesystem::path joined = rp.is_absolute() ? rp : (root_canon / rp);
            if (std::filesystem::weakly_canonical(joined, ec) == *stdlib_dir) {
                already_has_stdlib = true;
                break;
            }
        }
        if (!already_has_stdlib) {
            auto std_man_res = load_workspace_manifest(*stdlib_dir);
            if (std_man_res.ok) {
                std::unordered_set<std::string> std_mod_names;
                for (const auto& m : std_man_res.manifest.modules) {
                    std_mod_names.insert(m.name);
                }
                bool needs_stdlib = false;
                for (const auto& mod : loaded_mods) {
                    for (const auto& imp : mod.imports) {
                        if (!manifest_mod_names.contains(imp.module_name) &&
                            std_mod_names.contains(imp.module_name)) {
                            needs_stdlib = true;
                            break;
                        }
                    }
                    if (needs_stdlib) break;
                }
                if (needs_stdlib) {
                    WorkspaceDependency std_dep;
                    std_dep.name = "std";
                    std_dep.path = stdlib_dir->string();
                    effective_root_manifest.dependencies.push_back(std::move(std_dep));
                }
            }
        }
    }

    discover_deps(discover_deps, root_canon, effective_root_manifest, /*is_root=*/true, "");

    std::sort(next_resolved_deps.begin(), next_resolved_deps.end(),
              [](const ResolvedDependencyWorkspace& a, const ResolvedDependencyWorkspace& b) {
                  if (a.name != b.name) return a.name < b.name;
                  if (a.declared_path != b.declared_path) return a.declared_path < b.declared_path;
                  if (a.workspace_sha256 != b.workspace_sha256) {
                      return a.workspace_sha256 < b.workspace_sha256;
                  }
                  return a.root_dir < b.root_dir;
              });

    // Fail-closed: NEVER mutate l3kvg if any module or dependency failed validation/parsing!
    if (!res.diagnostics.empty()) {
        res.ok = false;
        return res;
    }

    for (const auto& rec : staged_module_records) {
        store_->save_module(rec);
    }

    // Prune modules removed from manifest out of l3kvg store
    for (const auto& existing_mod : store_->list_modules()) {
        if (!manifest_mod_names.contains(existing_mod.module_name)) {
            store_->remove_module(existing_mod.module_name);
            store_->remove_module_symbols(existing_mod.module_name);
            store_->remove_obj_cache(existing_mod.module_name);
            res.removed_modules.push_back(existing_mod.module_name);
            iface_changed.insert(existing_mod.module_name);
        }
    }
    std::sort(res.removed_modules.begin(), res.removed_modules.end());
    std::sort(res.synced_modules.begin(), res.synced_modules.end());

    // Compute dirty cone & invalidate stale .o cache metadata for dirty modules
    res.dirty_modules = compute_dirty_cone(loaded_mods, direct_dirty, iface_changed);
    for (const auto& dm : res.dirty_modules) {
        store_->remove_obj_cache(dm);
    }

    // Recompute topological order (keep empty on cycle; verify() reports CircularModuleImport)
    std::vector<std::string> topo_order;
    if (!loaded_mods.empty()) {
        const TopoSortResult topo = resolve_topological_order(loaded_mods);
        if (topo.ok) {
            topo_order = topo.ordered_module_names;
        }
    }

    const std::string cur_manifest_sha =
        compute_effective_manifest_sha256(root_dir_, next_resolved_deps);
    bool store_mutated =
        cold_or_rebuild || !res.synced_modules.empty() || !res.removed_modules.empty() ||
        !existing_meta.has_value() || existing_meta->manifest_sha256 != cur_manifest_sha ||
        existing_meta->topological_order != topo_order;

    const bool needs_graph_hydration =
        store_mutated ||
        (!loaded_mods.empty() &&
         (store_->graph_node_count() == 0 || store_->list_symbols().empty()));

    if (needs_graph_hydration) {
        if (loaded_mods.empty()) {
            store_->replace_graph({}, {});
            store_mutated = true;
        } else if (auto lw = try_lower_workspace_for_slicing(loaded_mods); lw.has_value()) {
            persist_graph_and_symbols(
                lw->ordered_mods,
                lw->lowered.graph,
                lw->lowered.symbol_id_to_node_id,
                lw->lowered.node_id_to_symbol_info,
                lw->lowered.node_id_to_json_path);
            store_mutated = true;
        }
    }

    if (store_mutated) {
        StoredWorkspaceMeta next_meta;
        next_meta.schema_version = next_manifest.schema_version;
        next_meta.telos_version = std::string(kTelosVersion);
        next_meta.manifest_sha256 = cur_manifest_sha;
        next_meta.epoch = existing_meta.has_value() ? existing_meta->epoch : 0;
        next_meta.topological_order = topo_order;
        store_->save_meta(next_meta);
        store_->flush();
    }

    manifest_ = next_manifest;
    modules_ = std::move(loaded_mods);
    root_module_names_ = std::move(next_root_mod_names);
    dep_module_names_ = std::move(next_dep_mod_names);
    resolved_dependencies_ = std::move(next_resolved_deps);
    topological_order_ = std::move(topo_order);
    module_source_hashes_ = std::move(next_src_hashes);
    module_interface_hashes_ = std::move(next_iface_hashes);

    // Merge dirty modules with any already-dirty modules not yet verified
    std::unordered_set<std::string> merged_dirty(dirty_modules_.begin(), dirty_modules_.end());
    for (const auto& dm : res.dirty_modules) {
        merged_dirty.insert(dm);
    }
    // Remove modules no longer in workspace
    for (auto it = merged_dirty.begin(); it != merged_dirty.end();) {
        if (!manifest_mod_names.contains(*it)) {
            it = merged_dirty.erase(it);
        } else {
            ++it;
        }
    }
    dirty_modules_.assign(merged_dirty.begin(), merged_dirty.end());
    std::sort(dirty_modules_.begin(), dirty_modules_.end());

    res.ok = true;
    return res;
}

WorkspaceStatus TelosWorkspace::status() const {
    WorkspaceStatus st;
    st.root_dir = root_dir_;
    st.workspace_name = manifest_.workspace_name;
    st.default_format = manifest_.default_format;
    if (const auto meta = store_->load_meta(); meta.has_value()) {
        st.epoch = meta->epoch;
    }
    st.topological_order = topological_order_;
    st.module_source_hashes = module_source_hashes_;
    st.module_interface_hashes = module_interface_hashes_;
    st.dirty_modules = dirty_modules_;
    st.proof_cache_entries = store_->count_proof_entries();
    st.obj_cache_entries = store_->count_obj_entries();
    st.symbol_count = store_->list_symbols().size();
    st.graph_nodes = store_->graph_node_count();
    st.graph_edges = store_->graph_edge_count();
    st.store_backend = store_->backend_name();
    return st;
}

std::vector<StoredSymbolRecord> TelosWorkspace::stored_symbols() const {
    auto syms = store_->list_symbols();
    std::sort(syms.begin(), syms.end(), [](const StoredSymbolRecord& a, const StoredSymbolRecord& b) {
        if (a.module_name != b.module_name) return a.module_name < b.module_name;
        return a.symbol_id < b.symbol_id;
    });
    return syms;
}

void TelosWorkspace::persist_graph_and_symbols(
    const std::vector<TelosModule>& ordered_mods,
    const insight::InsightGraph& graph,
    const std::unordered_map<std::string, insight::NodeId>& ws_sym_to_node,
    const std::unordered_map<insight::NodeId, WorkspaceSymbolInfo>& nid_to_sym,
    const std::unordered_map<insight::NodeId, std::string>& nid_to_jp) {
    for (const auto& mod : ordered_mods) {
        std::vector<StoredSymbolRecord> syms;
        syms.reserve(mod.functions.size() + mod.structs.size() + mod.enums.size() +
                     mod.globals.size() + mod.externs.size());

        auto lookup_nid = [&](std::string_view sym_id) -> uint64_t {
            const auto it = ws_sym_to_node.find(mod.module_name + "::" + std::string(sym_id));
            return (it != ws_sym_to_node.end()) ? it->second : 0;
        };

        for (const auto& fn : mod.functions) {
            syms.push_back(StoredSymbolRecord{
                mod.module_name,
                fn.id,
                "fn",
                fn.name,
                fn.visibility,
                lookup_nid(fn.id),
                hash_fn_body(fn),
            });
        }
        for (const auto& s : mod.structs) {
            syms.push_back(StoredSymbolRecord{
                mod.module_name,
                "struct:" + s.name,
                "struct",
                s.name,
                s.visibility,
                0,
                hash_struct_decl(s),
            });
        }
        for (const auto& e : mod.enums) {
            syms.push_back(StoredSymbolRecord{
                mod.module_name,
                "enum:" + e.name,
                "enum",
                e.name,
                e.visibility,
                0,
                hash_enum_decl(e),
            });
        }
        for (const auto& g : mod.globals) {
            syms.push_back(StoredSymbolRecord{
                mod.module_name,
                g.id,
                "global",
                g.name,
                g.visibility,
                lookup_nid(g.id),
                hash_global_decl(g),
            });
        }
        for (const auto& ext : mod.externs) {
            syms.push_back(StoredSymbolRecord{
                mod.module_name,
                ext.id,
                "extern",
                ext.c_name,
                Visibility::Private,
                lookup_nid(ext.id),
                hash_extern_decl(ext),
            });
        }

        store_->replace_module_symbols(mod.module_name, syms);
    }

    // Persist whole-workspace InsightGraph nodes & edges
    std::vector<StoredGraphNode> g_nodes;
    g_nodes.reserve(graph.node_count());
    for (const auto& [nid, node] : graph.nodes()) {
        StoredGraphNode sn;
        sn.node_id = nid;
        if (auto sit = nid_to_sym.find(nid); sit != nid_to_sym.end()) {
            sn.module_name = sit->second.module_name;
            sn.kind = sit->second.kind;
            sn.symbol_id = sit->second.symbol_id;
            sn.json_path = sit->second.json_path;
        } else {
            sn.module_name = node.get_attribute("telos.module_name");
            sn.kind = std::to_string(static_cast<uint32_t>(node.category));
            sn.symbol_id = node.get_attribute("telos.symbol_id");
            if (auto jit = nid_to_jp.find(nid); jit != nid_to_jp.end()) {
                sn.json_path = jit->second;
            }
        }
        g_nodes.push_back(std::move(sn));
    }

    std::vector<StoredGraphEdge> g_edges;
    g_edges.reserve(graph.edge_count());
    for (const auto& edge : graph.edges()) {
        g_edges.push_back(StoredGraphEdge{
            edge.source,
            edge.target,
            std::string(insight::edge_kind_to_string(edge.kind)),
            edge.weight,
        });
    }

    store_->replace_graph(g_nodes, g_edges);
}

void TelosWorkspace::persist_verified_graph_and_symbols(const VerifiedWorkspace& verified) {
    std::vector<TelosModule> ordered_mods;
    ordered_mods.reserve(verified.ordered_modules().size());
    for (const auto& vm : verified.ordered_modules()) {
        ordered_mods.push_back(vm.module());
    }
    persist_graph_and_symbols(
        ordered_mods,
        verified.graph(),
        verified.symbol_id_to_node_id(),
        verified.node_id_to_symbol_info(),
        verified.node_id_to_json_path());
}

void TelosWorkspace::publish_workspace_cdc_topology(const std::vector<TelosModule>& mods,
                                                    std::string_view status,
                                                    std::string_view agent) const {
    if (!store_ || !store_->is_cdc_enabled()) {
        return;
    }

    // 1. Emit session boundary KV so Prisma Live Studio resets any prior/sample graph.
    {
        std::string sess = "{";
        sess += "\"workspace\":\"" + json_escape_str(manifest_.workspace_name) + "\",";
        sess += "\"status\":\"" + json_escape_str(status) + "\",";
        sess += "\"agent\":\"" + json_escape_str(agent) + "\",";
        sess += "\"reset\":true,";
        sess += "\"modules\":[";
        for (size_t i = 0; i < mods.size(); ++i) {
            if (i > 0) sess += ",";
            sess += "\"" + json_escape_str(mods[i].module_name) + "\"";
        }
        sess += "]}";
        store_->publish_cdc_kv("telos:ws:session", sess);
    }

    std::unordered_map<std::string, std::string> fn_key_to_node_id;
    std::unordered_map<std::string, std::string> type_key_to_node_id;
    std::unordered_set<std::string> linear_struct_keys;

    for (const auto& mod : mods) {
        const size_t type_count = mod.structs.size() + mod.enums.size();
        WorkspaceCdcNode mnode;
        mnode.id = "mod:" + mod.module_name;
        mnode.node_id = cdc_fnv1a64(mnode.id);
        mnode.level = 0;
        mnode.kind = "module";
        mnode.title = mod.module_name;
        mnode.subtitle = std::to_string(mod.functions.size()) + " fns" +
                         (type_count > 0 ? (" · " + std::to_string(type_count) + " types") : "") +
                         " · IR v" + std::to_string(mod.ir_version);
        mnode.status = std::string(status);
        mnode.agent = std::string(agent);
        mnode.badges.push_back("IR v" + std::to_string(mod.ir_version));
        mnode.badges.push_back(std::to_string(mod.functions.size()) + " fns");
        if (type_count > 0) {
            mnode.badges.push_back(std::to_string(type_count) + " types");
        }
        mnode.props.emplace_back("irVersion", std::to_string(mod.ir_version));
        store_->publish_cdc_node(mnode);

        // Emit Level-1 Struct nodes with field schema blocks
        for (const auto& s : mod.structs) {
            WorkspaceCdcNode snode;
            snode.id = "type:" + mod.module_name + ":" + s.name;
            snode.node_id = cdc_fnv1a64(snode.id);
            snode.parent_id = mnode.id;
            snode.level = 1;
            snode.kind = "struct";
            snode.title = s.name;
            snode.subtitle = std::to_string(s.fields.size()) + " fields" +
                             (s.is_linear ? " · linear must-consume" : "");
            snode.status = std::string(status);
            snode.agent = std::string(agent);
            snode.badges.push_back(s.is_linear ? "LINEAR STRUCT" : "STRUCT");
            if (s.visibility == Visibility::Public) snode.badges.push_back("PUBLIC");
            if (s.align_bytes > 0) snode.badges.push_back("ALIGN " + std::to_string(s.align_bytes));
            snode.inputs.push_back(WorkspaceCdcPort{"in", "init", s.name});
            snode.outputs.push_back(WorkspaceCdcPort{"out", s.name, s.name});
            for (const auto& f : s.fields) {
                snode.blocks.push_back(WorkspaceCdcBlock{
                    "FIELD", "#06b6d4", {f.name, type_to_string(f.type)}, 0});
            }
            snode.props.emplace_back("irVersion", std::to_string(mod.ir_version));
            snode.props.emplace_back("effects", s.is_linear ? "linear type" : "value struct");
            const std::string tkey = mod.module_name + "::" + s.name;
            type_key_to_node_id.emplace(tkey, snode.id);
            if (s.is_linear) linear_struct_keys.insert(tkey);
            store_->publish_cdc_node(snode);
        }

        // Emit Level-1 Enum nodes with variant schema blocks
        for (const auto& e : mod.enums) {
            WorkspaceCdcNode enode;
            enode.id = "type:" + mod.module_name + ":" + e.name;
            enode.node_id = cdc_fnv1a64(enode.id);
            enode.parent_id = mnode.id;
            enode.level = 1;
            enode.kind = "enum";
            enode.title = e.name;
            enode.subtitle = std::to_string(e.variants.size()) + " variants";
            enode.status = std::string(status);
            enode.agent = std::string(agent);
            enode.badges.push_back("ENUM");
            if (e.visibility == Visibility::Public) enode.badges.push_back("PUBLIC");
            enode.inputs.push_back(WorkspaceCdcPort{"in", "tag", e.name});
            enode.outputs.push_back(WorkspaceCdcPort{"out", e.name, e.name});
            for (const auto& v : e.variants) {
                std::vector<std::string> args = {v.name};
                if (v.payload.has_value()) args.push_back(type_to_string(*v.payload));
                enode.blocks.push_back(WorkspaceCdcBlock{"VARIANT", "#a855f7", std::move(args), 0});
            }
            enode.props.emplace_back("irVersion", std::to_string(mod.ir_version));
            type_key_to_node_id.emplace(mod.module_name + "::" + e.name, enode.id);
            store_->publish_cdc_node(enode);
        }

        // Emit Level-1 Function nodes with real typed ports and full Level-2 AST blocks
        for (const auto& fn : mod.functions) {
            WorkspaceCdcNode fnode;
            fnode.id = "fn:" + mod.module_name + ":" + fn.id;
            fnode.node_id = cdc_fnv1a64(fnode.id);
            fnode.parent_id = mnode.id;
            fnode.level = 1;
            fnode.kind = fn.type_params.empty() ? "function" : "generic_fn";
            fnode.title = fn.name.empty() ? fn.id : fn.name;
            const std::string effects_str = format_effects_summary(fn.effects);
            const std::string sig_str = format_fn_signature(fn);
            fnode.subtitle = sig_str;
            fnode.status = std::string(status);
            fnode.agent = std::string(agent);
            if (fn.export_c) fnode.badges.push_back("EXPORT_C");
            if (!fn.type_params.empty()) fnode.badges.push_back("GENERIC");
            fnode.badges.push_back(effects_str);

            // Typed input ports from function parameters
            if (fn.params.empty()) {
                fnode.inputs.push_back(WorkspaceCdcPort{"call", "call", "void"});
            } else {
                for (const auto& p : fn.params) {
                    fnode.inputs.push_back(WorkspaceCdcPort{p.name, p.name, type_to_string(p.type)});
                }
            }
            fnode.outputs.push_back(WorkspaceCdcPort{"ret", "ret", type_to_string(fn.ret_type)});

            // Structured Level-2 Blockly AST: signature + contracts + real body statements
            if (!fn.params.empty()) {
                std::vector<std::string> pargs;
                pargs.reserve(fn.params.size());
                for (const auto& p : fn.params) {
                    pargs.push_back(p.name + ": " + type_to_string(p.type));
                }
                fnode.blocks.push_back(WorkspaceCdcBlock{"PARAMS", "#475569", std::move(pargs), 0});
            }
            fnode.blocks.push_back(WorkspaceCdcBlock{
                "SIGNATURE", "#475569", {"-> " + type_to_string(fn.ret_type), "effects: " + effects_str}, 0});

            std::string req_summary;
            for (const auto& req : fn.requires_exprs) {
                const std::string expr_s = format_cdc_expr(req);
                if (!req_summary.empty()) req_summary += " && ";
                req_summary += expr_s;
                fnode.blocks.push_back(WorkspaceCdcBlock{"REQUIRES", "#f59e0b", {expr_s}, 0});
            }

            emit_cdc_stmt_blocks(fn.body, fnode.blocks, 0);

            std::string ens_summary;
            for (const auto& ens : fn.ensures_exprs) {
                const std::string expr_s = format_cdc_expr(ens);
                if (!ens_summary.empty()) ens_summary += " && ";
                ens_summary += expr_s;
                fnode.blocks.push_back(WorkspaceCdcBlock{"ENSURES", "#10b981", {expr_s}, 0});
            }

            fnode.props.emplace_back("irVersion", std::to_string(mod.ir_version));
            fnode.props.emplace_back("signature", sig_str);
            fnode.props.emplace_back("effects", effects_str);
            if (!req_summary.empty()) fnode.props.emplace_back("requires", req_summary);
            if (!ens_summary.empty()) fnode.props.emplace_back("ensures", ens_summary);
            if (fn.export_c) fnode.props.emplace_back("exportC", "true");

            fn_key_to_node_id.emplace(mod.module_name + "::" + fn.id, fnode.id);
            store_->publish_cdc_node(fnode);
        }
    }

    // 2. Emit Level-0 module IMPORTS edges.
    for (const auto& mod : mods) {
        const std::string dst_id = "mod:" + mod.module_name;
        for (const auto& imp : mod.imports) {
            const std::string src_id = "mod:" + imp.module_name;
            WorkspaceCdcEdge edge;
            edge.id = "imp:" + imp.module_name + ":" + mod.module_name;
            edge.source = src_id;
            edge.target = dst_id;
            edge.src_id = cdc_fnv1a64(src_id);
            edge.dst_id = cdc_fnv1a64(dst_id);
            edge.label = "IMPORTS";
            edge.kind = "import";
            store_->publish_cdc_edge(edge);
        }
    }

    // 3. Emit Level-1 type relationship edges (struct/enum <-> function) and CALLS edges.
    std::unordered_set<std::string> emitted_edges;
    for (const auto& mod : mods) {
        std::unordered_map<std::string, std::string> alias_to_mod;
        for (const auto& imp : mod.imports) {
            const std::string alias = imp.alias.empty() ? imp.module_name : imp.alias;
            alias_to_mod.emplace(alias, imp.module_name);
        }
        auto resolve_type_key = [&](std::string_view raw) -> std::string {
            if (const auto q = split_qualified_name(raw); q.has_value()) {
                auto ait = alias_to_mod.find(std::string(q->alias));
                const std::string target_mod =
                    (ait != alias_to_mod.end()) ? ait->second : std::string(q->alias);
                return target_mod + "::" + std::string(q->local);
            }
            return mod.module_name + "::" + std::string(raw);
        };

        for (const auto& fn : mod.functions) {
            const std::string src_fn_id = "fn:" + mod.module_name + ":" + fn.id;

            // Parameter struct/enum references: type -> fn (MUTATES / CONSUMES / USES)
            for (const auto& param : fn.params) {
                std::vector<std::pair<std::string, bool>> refs;
                collect_cdc_type_refs(param.type, false, refs);
                for (const auto& [raw_t, is_mut] : refs) {
                    const std::string tkey = resolve_type_key(raw_t);
                    auto tit = type_key_to_node_id.find(tkey);
                    if (tit == type_key_to_node_id.end()) continue;
                    const std::string& type_node_id = tit->second;
                    const bool is_linear_by_val = !is_mut &&
                                                  param.type.kind == TypeKind::Struct &&
                                                  linear_struct_keys.contains(tkey);
                    const std::string lbl = is_mut ? "MUTATES" : (is_linear_by_val ? "CONSUMES" : "USES");
                    const std::string eid = "tref:" + type_node_id + "->" + src_fn_id + ":" + lbl;
                    if (!emitted_edges.insert(eid).second) continue;
                    WorkspaceCdcEdge edge;
                    edge.id = eid;
                    edge.source = type_node_id;
                    edge.target = src_fn_id;
                    edge.src_id = cdc_fnv1a64(type_node_id);
                    edge.dst_id = cdc_fnv1a64(src_fn_id);
                    edge.label = lbl;
                    edge.kind = "type_ref";
                    store_->publish_cdc_edge(edge);
                }
            }

            // Return struct/enum references: fn -> type (RETURNS)
            {
                std::vector<std::pair<std::string, bool>> ret_refs;
                collect_cdc_type_refs(fn.ret_type, false, ret_refs);
                for (const auto& [raw_t, _] : ret_refs) {
                    const std::string tkey = resolve_type_key(raw_t);
                    auto tit = type_key_to_node_id.find(tkey);
                    if (tit == type_key_to_node_id.end()) continue;
                    const std::string& type_node_id = tit->second;
                    const std::string eid = "tret:" + src_fn_id + "->" + type_node_id;
                    if (!emitted_edges.insert(eid).second) continue;
                    WorkspaceCdcEdge edge;
                    edge.id = eid;
                    edge.source = src_fn_id;
                    edge.target = type_node_id;
                    edge.src_id = cdc_fnv1a64(src_fn_id);
                    edge.dst_id = cdc_fnv1a64(type_node_id);
                    edge.label = "RETURNS";
                    edge.kind = "type_ref";
                    store_->publish_cdc_edge(edge);
                }
            }

            // Intra-module and cross-module function CALLS edges
            std::vector<std::string> raw_callees;
            collect_cdc_callees_stmts(fn.body, raw_callees);
            for (const auto& raw : raw_callees) {
                std::string lookup_key;
                if (const auto q = split_qualified_name(raw); q.has_value()) {
                    auto ait = alias_to_mod.find(std::string(q->alias));
                    const std::string target_mod =
                        (ait != alias_to_mod.end()) ? ait->second : std::string(q->alias);
                    lookup_key = target_mod + "::" + std::string(q->local);
                } else {
                    lookup_key = mod.module_name + "::" + raw;
                }
                auto fit = fn_key_to_node_id.find(lookup_key);
                if (fit == fn_key_to_node_id.end()) {
                    continue;  // Ignore externs or unresolved references
                }
                const std::string& dst_fn_id = fit->second;
                const std::string edge_id = "call:" + src_fn_id + "->" + dst_fn_id;
                if (!emitted_edges.insert(edge_id).second) {
                    continue;
                }
                WorkspaceCdcEdge edge;
                edge.id = edge_id;
                edge.source = src_fn_id;
                edge.target = dst_fn_id;
                edge.src_id = cdc_fnv1a64(src_fn_id);
                edge.dst_id = cdc_fnv1a64(dst_fn_id);
                edge.label = "CALLS";
                edge.kind = "call";
                store_->publish_cdc_edge(edge);
            }
        }
    }
}

void TelosWorkspace::publish_verified_cdc_results(const VerifiedWorkspace& verified,
                                                  std::string_view agent) const {
    if (!store_ || !store_->is_cdc_enabled()) {
        return;
    }
    const size_t cache_hits = verified.proof_cache_hits();
    const size_t cache_misses = verified.proof_cache_misses();

    for (const auto& vm : verified.ordered_modules()) {
        const auto& mod = vm.module();
        const auto& rep = vm.report();
        const std::string node_id = "mod:" + mod.module_name;
        const std::string subtitle = std::to_string(rep.vc_checks_passed) + " VCs proved · " +
                                     std::to_string(rep.loops_proved) + " loops";
        std::string payload = "{";
        payload += "\"nodeId\":\"" + json_escape_str(node_id) + "\",";
        payload += "\"agent\":\"" + json_escape_str(agent) + "\",";
        payload += "\"status\":\"verified\",";
        payload += "\"subtitle\":\"" + json_escape_str(subtitle) + "\",";
        payload += "\"summary\":\"" + json_escape_str(mod.module_name + ": " + subtitle) + "\",";
        payload += "\"badges\":[\"Z3 Verified\",\"" + std::to_string(rep.vc_checks_passed) +
                   " VCs\",\"" + std::to_string(rep.loops_proved) + " loops\"],";
        payload += "\"vcCount\":" + std::to_string(rep.vc_checks_passed) + ",";
        payload += "\"vcs_passed\":" + std::to_string(rep.vc_checks_passed) + ",";
        payload += "\"vcs_failed\":" + std::to_string(rep.vc_checks_failed) + ",";
        payload += "\"loops_proved\":" + std::to_string(rep.loops_proved) + ",";
        payload += "\"slice_bounds_proved\":" + std::to_string(rep.slice_bounds_proved) + ",";
        payload += "\"proof_cache_hits\":" + std::to_string(cache_hits) + ",";
        payload += "\"proof_cache_misses\":" + std::to_string(cache_misses) + ",";
        payload += "\"propagateChildren\":true";
        payload += "}";
        store_->publish_cdc_kv("telos:z3:result:" + mod.module_name, payload);
    }
}

WorkspaceVerifyOutcome TelosWorkspace::verify(TelosVerifyOptions opts) {
    auto sync_res = sync(/*force_rebuild=*/false);
    if (!sync_res.ok) {
        WorkspaceVerifyOutcome out;
        out.ok = false;
        out.diagnostics = std::move(sync_res.diagnostics);
        return out;
    }

    publish_workspace_cdc_topology(modules_, "proving", "Verifier");

    const std::vector<std::string> dirty_snapshot = dirty_modules_;
    StagingProofCache staging_cache(*store_);
    WorkspaceVerifyOutcome out = TelosVerifier::verify_workspace(modules_, opts, &staging_cache);
    out.dirty_modules = dirty_snapshot;

    if (out.ok && out.verified.has_value()) {
        staging_cache.flush_to(*store_);
        persist_verified_graph_and_symbols(*out.verified);

        StoredWorkspaceMeta meta = store_->load_meta().value_or(StoredWorkspaceMeta{});
        meta.schema_version = manifest_.schema_version;
        meta.telos_version = std::string(kTelosVersion);
        meta.manifest_sha256 = compute_effective_manifest_sha256(root_dir_, resolved_dependencies_);
        meta.topological_order = out.ordered_module_names;
        store_->save_meta(meta);
        store_->flush();

        topological_order_ = out.ordered_module_names;
        dirty_modules_.clear();

        publish_verified_cdc_results(*out.verified, "Verifier");
    } else if (store_ && store_->is_cdc_enabled()) {
        std::string first_err =
            out.diagnostics.empty() ? "Verification failed" : out.diagnostics.front().message;
        std::string payload = "{\"agent\":\"Verifier\",\"status\":\"failed\",\"summary\":\"" +
                              json_escape_str(first_err) + "\",\"diagnostics\":" +
                              std::to_string(out.diagnostics.size()) + "}";
        store_->publish_cdc_kv("telos:z3:failed:" + manifest_.workspace_name, payload);
    }

    return out;
}

WorkspacePatchOutcome TelosWorkspace::apply_and_verify_patch(const WorkspacePatch& patch,
                                                             TelosVerifyOptions opts,
                                                             bool dry_run) {
    WorkspacePatchOutcome out;
    out.dry_run = dry_run;

    // 0. Sync any out-of-band on-disk edits before validating/applying patch
    auto sync_res = sync(/*force_rebuild=*/false);
    if (!sync_res.ok) {
        out.ok = false;
        out.committed = false;
        out.diagnostics = std::move(sync_res.diagnostics);
        return out;
    }

    // 1. Validate patch module targets & safe relative paths before applying
    std::unordered_map<std::string, const TelosModule*> base_by_name;
    for (const auto& m : modules_) {
        base_by_name.emplace(m.module_name, &m);
    }

    std::unordered_set<std::string> removed_set;
    for (size_t i = 0; i < patch.remove_modules.size(); ++i) {
        const std::string& name = patch.remove_modules[i];
        if (dep_module_names_.contains(name)) {
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed,
                "DependencyModuleReadOnly",
                "$.remove_modules[" + std::to_string(i) + "]",
                "Cannot remove read-only dependency module '" + name + "'"));
            continue;
        }
        if (!root_module_names_.contains(name)) {
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed,
                "UnknownRemoveModule",
                "$.remove_modules[" + std::to_string(i) + "]",
                "Cannot remove unknown module '" + name + "'"));
            continue;
        }
        if (!removed_set.insert(name).second) {
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DuplicateDefinition,
                "DuplicateRemoveModule",
                "$.remove_modules[" + std::to_string(i) + "]",
                "Duplicate module '" + name + "' in remove_modules"));
        }
    }

    for (const auto& [mod_name, _] : patch.module_patches) {
        if (dep_module_names_.contains(mod_name)) {
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed,
                "DependencyModuleReadOnly",
                "$.module_patches." + mod_name,
                "Cannot patch read-only dependency module '" + mod_name + "'"));
        } else if (!root_module_names_.contains(mod_name)) {
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed,
                "UnknownPatchModule",
                "$.module_patches." + mod_name,
                "Cannot patch unknown module '" + mod_name + "'"));
        } else if (removed_set.contains(mod_name)) {
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed,
                "PatchRemovedModule",
                "$.module_patches." + mod_name,
                "Cannot both patch and remove module '" + mod_name + "'"));
        }
    }

    std::unordered_set<std::string> surviving_names;
    for (const auto& dep_mod : dep_module_names_) {
        surviving_names.insert(dep_mod);
    }
    std::unordered_set<std::string> surviving_norm_paths;
    std::unordered_map<std::string, std::string> existing_rel_paths;
    for (const auto& entry : manifest_.modules) {
        existing_rel_paths.emplace(entry.name, entry.path);
        if (!removed_set.contains(entry.name)) {
            surviving_names.insert(entry.name);
            std::filesystem::path resolved;
            if (is_safe_workspace_relative_path(root_dir_, entry.path, &resolved)) {
                surviving_norm_paths.insert(resolved.lexically_normal().string());
            }
        }
    }

    std::unordered_map<std::string, std::string> resolved_add_rel_paths;
    std::unordered_set<std::string> added_names;
    for (size_t i = 0; i < patch.add_modules.size(); ++i) {
        const auto& am = patch.add_modules[i];
        const std::string base_path = "$.add_modules[" + std::to_string(i) + "]";
        if (am.module_name.empty()) {
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::MissingRequiredAttr,
                "EmptyModuleName",
                base_path + ".module_name",
                "Added module_name must not be empty"));
            continue;
        }
        if (!is_valid_workspace_module_name(am.module_name)) {
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed,
                "InvalidModuleName",
                base_path + ".module_name",
                "Added module_name '" + am.module_name + "' contains disallowed characters",
                "ASCII [A-Za-z0-9_-]+",
                am.module_name));
            continue;
        }
        if (removed_set.contains(am.module_name)) {
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed,
                "RemoveAndAddSameModule",
                base_path + ".module_name",
                "Cannot remove and re-add module '" + am.module_name +
                    "' in the same WorkspacePatch; use module_patches to modify an existing module",
                "module_patches entry",
                am.module_name));
            continue;
        }
        if (surviving_names.contains(am.module_name) || !added_names.insert(am.module_name).second) {
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DuplicateDefinition,
                "DuplicateModuleName",
                base_path + ".module_name",
                "Added module '" + am.module_name + "' collides with an existing module"));
            continue;
        }

        std::string rel_path;
        if (auto pit = patch.add_module_paths.find(am.module_name);
            pit != patch.add_module_paths.end()) {
            rel_path = pit->second;
        } else {
            rel_path = default_module_rel_path(am.module_name, manifest_.default_format);
        }

        std::filesystem::path abs_resolved;
        if (!is_safe_workspace_relative_path(root_dir_, rel_path, &abs_resolved)) {
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed,
                "UnsafeModulePath",
                "$.add_module_paths." + am.module_name,
                "Added module path '" + rel_path + "' is invalid or escapes workspace root",
                "safe relative path inside workspace root",
                rel_path));
            continue;
        }
        const std::string norm = abs_resolved.lexically_normal().string();
        if (!surviving_norm_paths.insert(norm).second) {
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DuplicateDefinition,
                "DuplicateModulePath",
                "$.add_module_paths." + am.module_name,
                "Added module path '" + rel_path + "' collides with another module path"));
            continue;
        }
        resolved_add_rel_paths.emplace(am.module_name, std::move(rel_path));
    }

    if (!out.diagnostics.empty()) {
        out.ok = false;
        out.committed = false;
        return out;
    }

    // 2. Apply patch speculatively in memory
    std::vector<TelosModule> staged = apply_workspace_patch_in_memory(modules_, patch);

    std::unordered_map<std::string, const TelosModule*> staged_by_name;
    for (const auto& m : staged) {
        staged_by_name.emplace(m.module_name, &m);
    }

    // 3. Compute added/modified/removed modules, interface_sha256 diffs, and exact dirty cone
    std::unordered_set<std::string> direct_dirty;
    std::unordered_set<std::string> iface_changed;
    std::unordered_map<std::string, std::string> staged_iface_hashes;
    std::vector<std::string> removed_qual_syms;
    std::vector<std::string> changed_qual_syms;

    for (const auto& rem_name : removed_set) {
        out.blast_radius.removed_modules.push_back(rem_name);
        iface_changed.insert(rem_name);
        if (auto bit = base_by_name.find(rem_name); bit != base_by_name.end()) {
            const auto& bm = *bit->second;
            for (const auto& f : bm.functions) removed_qual_syms.push_back(rem_name + "::" + f.id);
            for (const auto& g : bm.globals) removed_qual_syms.push_back(rem_name + "::" + g.id);
            for (const auto& e : bm.externs) removed_qual_syms.push_back(rem_name + "::" + e.id);
        }
    }

    for (const auto& sm : staged) {
        const std::string after_iface = compute_interface_sha256(sm);
        staged_iface_hashes.emplace(sm.module_name, after_iface);

        auto bit = base_by_name.find(sm.module_name);
        if (bit == base_by_name.end()) {
            out.blast_radius.added_modules.push_back(sm.module_name);
            direct_dirty.insert(sm.module_name);
            iface_changed.insert(sm.module_name);
            for (const auto& f : sm.functions) changed_qual_syms.push_back(sm.module_name + "::" + f.id);
            for (const auto& g : sm.globals) changed_qual_syms.push_back(sm.module_name + "::" + g.id);
            for (const auto& e : sm.externs) changed_qual_syms.push_back(sm.module_name + "::" + e.id);
        } else if (!(*bit->second == sm)) {
            out.blast_radius.modified_modules.push_back(sm.module_name);
            direct_dirty.insert(sm.module_name);
            const std::string before_iface = compute_interface_sha256(*bit->second);
            if (before_iface != after_iface) {
                iface_changed.insert(sm.module_name);
            }
            collect_module_symbol_diffs(*bit->second, sm, removed_qual_syms, changed_qual_syms);
        }
    }

    std::sort(out.blast_radius.added_modules.begin(), out.blast_radius.added_modules.end());
    std::sort(out.blast_radius.modified_modules.begin(), out.blast_radius.modified_modules.end());
    std::sort(out.blast_radius.removed_modules.begin(), out.blast_radius.removed_modules.end());
    out.blast_radius.dirty_modules = compute_dirty_cone(staged, direct_dirty, iface_changed);

    // 4. Verify staged workspace against staging proof cache (ZERO l3kvg mutation on failure/dry_run!)
    StagingProofCache staging_cache(*store_);
    WorkspaceVerifyOutcome vres = TelosVerifier::verify_workspace(staged, opts, &staging_cache);
    out.report = vres.report;
    out.proof_cache_hits = vres.proof_cache_hits;
    out.proof_cache_misses = vres.proof_cache_misses;
    out.diagnostics = std::move(vres.diagnostics);

    // 5. Compute cross-module SDGSlicer blast radius (even when verification fails!)
    std::unordered_set<std::string> affected_syms;
    if (!removed_qual_syms.empty()) {
        if (auto base_graph = try_lower_workspace_for_slicing(modules_); base_graph.has_value()) {
            accumulate_workspace_slice(
                base_graph->lowered.graph,
                base_graph->lowered.symbol_id_to_node_id,
                base_graph->lowered.node_id_to_symbol_info,
                removed_qual_syms,
                out.blast_radius.forward_slice_nodes,
                out.blast_radius.backward_slice_nodes,
                affected_syms);
        }
    }
    if (!changed_qual_syms.empty()) {
        if (vres.verified.has_value()) {
            accumulate_workspace_slice(
                vres.verified->graph(),
                vres.verified->symbol_id_to_node_id(),
                vres.verified->node_id_to_symbol_info(),
                changed_qual_syms,
                out.blast_radius.forward_slice_nodes,
                out.blast_radius.backward_slice_nodes,
                affected_syms);
        } else if (auto staged_graph = try_lower_workspace_for_slicing(staged);
                   staged_graph.has_value()) {
            accumulate_workspace_slice(
                staged_graph->lowered.graph,
                staged_graph->lowered.symbol_id_to_node_id,
                staged_graph->lowered.node_id_to_symbol_info,
                changed_qual_syms,
                out.blast_radius.forward_slice_nodes,
                out.blast_radius.backward_slice_nodes,
                affected_syms);
        }
    }
    out.blast_radius.affected_symbol_ids.assign(affected_syms.begin(), affected_syms.end());
    std::sort(out.blast_radius.affected_symbol_ids.begin(),
              out.blast_radius.affected_symbol_ids.end());

    // 6. Zero-damage rollback on failure OR dry_run
    if (!vres.ok || !vres.verified.has_value() || dry_run) {
        out.ok = vres.ok;
        out.committed = false;
        out.verified = std::move(vres.verified);
        return out;
    }

    // 7. Atomic commit to Git source files + manifest + l3kvg store
    WorkspaceManifest next_manifest = manifest_;
    const bool manifest_changed =
        !out.blast_radius.added_modules.empty() || !out.blast_radius.removed_modules.empty();
    if (manifest_changed) {
        next_manifest.modules.erase(
            std::remove_if(next_manifest.modules.begin(), next_manifest.modules.end(),
                           [&](const WorkspaceModuleEntry& e) {
                               return removed_set.contains(e.name);
                           }),
            next_manifest.modules.end());
        for (const auto& am : patch.add_modules) {
            next_manifest.modules.push_back(
                WorkspaceModuleEntry{am.module_name, resolved_add_rel_paths.at(am.module_name)});
        }
    }

    std::unordered_map<std::string, std::string> next_rel_paths;
    std::unordered_set<std::string> next_owned_norm_paths;
    for (const auto& entry : next_manifest.modules) {
        next_rel_paths.emplace(entry.name, entry.path);
        std::filesystem::path resolved;
        if (is_safe_workspace_relative_path(root_dir_, entry.path, &resolved)) {
            next_owned_norm_paths.insert(resolved.lexically_normal().string());
        }
    }

    // Prepare deterministic write list & backup existing file contents for best-effort rollback
    std::vector<std::string> ordered_write_mods;
    ordered_write_mods.reserve(out.blast_radius.added_modules.size() +
                               out.blast_radius.modified_modules.size());
    ordered_write_mods.insert(ordered_write_mods.end(),
                              out.blast_radius.added_modules.begin(),
                              out.blast_radius.added_modules.end());
    ordered_write_mods.insert(ordered_write_mods.end(),
                              out.blast_radius.modified_modules.begin(),
                              out.blast_radius.modified_modules.end());
    std::sort(ordered_write_mods.begin(), ordered_write_mods.end());
    ordered_write_mods.erase(std::unique(ordered_write_mods.begin(), ordered_write_mods.end()),
                             ordered_write_mods.end());

    struct PlannedWrite {
        std::string mod_name;
        std::filesystem::path abs_path;
        std::string serialized;
        std::string source_sha256;
    };
    struct FileBackup {
        std::filesystem::path path;
        bool existed = false;
        std::string original_bytes;
    };

    std::vector<PlannedWrite> planned_writes;
    planned_writes.reserve(ordered_write_mods.size());
    std::vector<FileBackup> file_backups;
    file_backups.reserve(ordered_write_mods.size() + (manifest_changed ? 1 : 0));

    for (const auto& mod_name : ordered_write_mods) {
        const TelosModule* mod_ptr = staged_by_name.at(mod_name);
        const std::string& rel_path = next_rel_paths.at(mod_name);
        std::filesystem::path abs_path;
        if (!is_safe_workspace_relative_path(root_dir_, rel_path, &abs_path)) {
            out.ok = false;
            out.committed = false;
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed, "UnsafeModulePath", "$",
                "Unsafe path during commit: " + rel_path));
            return out;
        }
        std::string serialized =
            serialize_module_for_path(*mod_ptr, rel_path, next_manifest.default_format);
        std::string sha = dendron::synth::sha256_hex(std::string_view(serialized));
        planned_writes.push_back(
            PlannedWrite{mod_name, abs_path, std::move(serialized), std::move(sha)});
    }

    auto record_backup = [&](const std::filesystem::path& p) {
        FileBackup b;
        b.path = p;
        std::error_code ec;
        if (std::filesystem::is_regular_file(p, ec)) {
            if (auto orig = read_file_bytes(p); orig.has_value()) {
                b.existed = true;
                b.original_bytes = std::move(*orig);
            }
        }
        file_backups.push_back(std::move(b));
    };

    auto rollback_disk_files = [&]() noexcept {
        for (auto it = file_backups.rbegin(); it != file_backups.rend(); ++it) {
            try {
                if (it->existed) {
                    (void)write_file_atomic(it->path, it->original_bytes);
                } else {
                    std::error_code ec;
                    std::filesystem::remove(it->path, ec);
                }
            } catch (...) {
            }
        }
    };

    std::unordered_map<std::string, std::string> written_source_hashes;
    for (const auto& pw : planned_writes) {
        record_backup(pw.abs_path);
        auto wres = write_file_atomic(pw.abs_path, pw.serialized);
        if (!wres.ok) {
            rollback_disk_files();
            out.ok = false;
            out.committed = false;
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed, "WorkspaceWriteFailed", "$", wres.error));
            return out;
        }
        written_source_hashes.emplace(pw.mod_name, pw.source_sha256);
    }

    if (manifest_changed) {
        record_backup(root_dir_ / kWorkspaceManifestFilename);
        auto mres = save_workspace_manifest_atomic(root_dir_, next_manifest);
        if (!mres.ok) {
            rollback_disk_files();
            out.ok = false;
            out.committed = false;
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed, "ManifestWriteFailed", "$", mres.error));
            return out;
        }
    }

    // Commit to l3kvg store (exception-safe: rolls back disk writes on store failure!)
    try {
        staging_cache.flush_to(*store_);

        for (const auto& rem_name : out.blast_radius.removed_modules) {
            store_->remove_module(rem_name);
            store_->remove_module_symbols(rem_name);
            store_->remove_obj_cache(rem_name);
        }

        for (const auto& mod_name : ordered_write_mods) {
            const TelosModule* mod_ptr = staged_by_name.at(mod_name);
            auto enc = encode_lite3(*mod_ptr);
            StoredModuleRecord rec;
            rec.module_name = mod_name;
            rec.rel_path = next_rel_paths.at(mod_name);
            rec.source_sha256 = written_source_hashes.at(mod_name);
            rec.interface_sha256 = staged_iface_hashes.at(mod_name);
            if (enc.ok) {
                rec.lite3_blob.assign(enc.value.data(), enc.value.data() + enc.value.size());
            }
            store_->save_module(rec);
        }

        for (const auto& dm : out.blast_radius.dirty_modules) {
            store_->remove_obj_cache(dm);
        }

        persist_verified_graph_and_symbols(*vres.verified);

        StoredWorkspaceMeta meta = store_->load_meta().value_or(StoredWorkspaceMeta{});
        meta.schema_version = next_manifest.schema_version;
        meta.telos_version = std::string(kTelosVersion);
        meta.manifest_sha256 =
            compute_effective_manifest_sha256(root_dir_, resolved_dependencies_);
        meta.epoch += 1;
        meta.topological_order = vres.ordered_module_names;
        store_->save_meta(meta);
        store_->flush();
    } catch (const std::exception& e) {
        rollback_disk_files();
        out.ok = false;
        out.committed = false;
        out.diagnostics.push_back(make_ws_diag(
            ErrorCode::DomainValidationFailed, "StoreCommitFailed", "$",
            std::string("Failed to commit workspace update to store: ") + e.what()));
        return out;
    } catch (...) {
        rollback_disk_files();
        out.ok = false;
        out.committed = false;
        out.diagnostics.push_back(make_ws_diag(
            ErrorCode::DomainValidationFailed, "StoreCommitFailed", "$",
            "Unknown error committing workspace update to store"));
        return out;
    }

    // Delete removed module files only after all new writes, manifest & store commit succeeded,
    // and NEVER delete a path now owned by a surviving/added module in next_manifest!
    for (const auto& rem_name : out.blast_radius.removed_modules) {
        if (auto pit = existing_rel_paths.find(rem_name); pit != existing_rel_paths.end()) {
            std::filesystem::path abs_path;
            if (is_safe_workspace_relative_path(root_dir_, pit->second, &abs_path)) {
                const std::string norm = abs_path.lexically_normal().string();
                if (!next_owned_norm_paths.contains(norm)) {
                    std::error_code ec;
                    std::filesystem::remove(abs_path, ec);
                }
            }
        }
    }

    // Update in-memory workspace state
    manifest_ = std::move(next_manifest);
    modules_ = std::move(staged);
    root_module_names_.clear();
    for (const auto& entry : manifest_.modules) {
        root_module_names_.insert(entry.name);
    }
    topological_order_ = vres.ordered_module_names;
    for (const auto& rem_name : out.blast_radius.removed_modules) {
        module_source_hashes_.erase(rem_name);
        module_interface_hashes_.erase(rem_name);
    }
    for (const auto& [mname, h] : written_source_hashes) {
        module_source_hashes_[mname] = h;
    }
    for (const auto& [mname, ih] : staged_iface_hashes) {
        module_interface_hashes_[mname] = ih;
    }
    dirty_modules_.clear();

    if (store_ && store_->is_cdc_enabled()) {
        for (const auto& rem_name : out.blast_radius.removed_modules) {
            const std::string rem_id = "mod:" + rem_name;
            store_->publish_cdc_node_del(cdc_fnv1a64(rem_id), rem_id);
        }
        publish_workspace_cdc_topology(modules_, "verified", "Implementer");
        if (vres.verified.has_value()) {
            publish_verified_cdc_results(*vres.verified, "Verifier");
        }
    }

    out.ok = true;
    out.committed = true;
    out.verified = std::move(vres.verified);
    return out;
}

WorkspaceRefactorOutcome TelosWorkspace::run_refactor(const RefactorRequest& req,
                                                      TelosVerifyOptions opts,
                                                      bool dry_run) {
    WorkspaceRefactorOutcome out;
    out.dry_run = dry_run;

    auto sync_res = sync(/*force_rebuild=*/false);
    if (!sync_res.ok) {
        out.ok = false;
        out.diagnostics = std::move(sync_res.diagnostics);
        return out;
    }

    if (req.op == RefactorOpKind::ModRefCluster) {
        auto vres = verify(opts);
        if (!vres.ok || !vres.verified.has_value()) {
            out.ok = false;
            out.diagnostics = std::move(vres.diagnostics);
            return out;
        }
        RefactorResult rres = TelosRefactorEngine::modref_cluster(*vres.verified, req.min_cluster_size);
        out.ok = rres.ok;
        out.committed = false;
        out.summary = std::move(rres.summary);
        out.clusters = std::move(rres.clusters);
        out.diagnostics = std::move(rres.diagnostics);
        return out;
    }

    // Fail fast if any explicit refactor target is a read-only dependency module
    auto reject_if_dep_target = [&](const std::string& mod_name, std::string_view field_jp) -> bool {
        if (!mod_name.empty() && dep_module_names_.contains(mod_name)) {
            out.ok = false;
            out.committed = false;
            out.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed,
                "DependencyModuleReadOnly",
                std::string(field_jp),
                "Cannot refactor read-only dependency module '" + mod_name + "'"));
            return true;
        }
        return false;
    };

    switch (req.op) {
        case RefactorOpKind::RenameSymbol:
            if (reject_if_dep_target(req.rename.module_name, "$.module_name")) return out;
            break;
        case RefactorOpKind::MoveSymbol:
            if (reject_if_dep_target(req.move.from_module, "$.from_module")) return out;
            if (reject_if_dep_target(req.move.to_module, "$.to_module")) return out;
            break;
        case RefactorOpKind::ExtractFunction:
            if (reject_if_dep_target(req.extract.module_name, "$.module_name")) return out;
            break;
        case RefactorOpKind::InlineFunction:
            if (reject_if_dep_target(req.inline_fn.module_name, "$.module_name")) return out;
            break;
        case RefactorOpKind::DeadCodeElim:
            if (reject_if_dep_target(req.dce.module_name, "$.module_name")) return out;
            break;
        case RefactorOpKind::ModRefCluster:
            break;
    }

    RefactorResult rres;
    switch (req.op) {
        case RefactorOpKind::RenameSymbol:
            rres = TelosRefactorEngine::rename_symbol(modules_, req.rename);
            break;
        case RefactorOpKind::MoveSymbol:
            rres = TelosRefactorEngine::move_symbol(modules_, req.move);
            break;
        case RefactorOpKind::ExtractFunction:
            rres = TelosRefactorEngine::extract_function(modules_, req.extract);
            break;
        case RefactorOpKind::InlineFunction:
            rres = TelosRefactorEngine::inline_function(modules_, req.inline_fn);
            break;
        case RefactorOpKind::DeadCodeElim:
            rres = TelosRefactorEngine::dead_code_elimination(modules_, req.dce);
            break;
        case RefactorOpKind::ModRefCluster:
            break;
    }

    if (!rres.ok) {
        out.ok = false;
        out.committed = false;
        out.summary = std::move(rres.summary);
        out.diagnostics = std::move(rres.diagnostics);
        return out;
    }

    // For workspace-wide DCE (module_name empty), keep read-only dependency modules untouched
    if (req.op == RefactorOpKind::DeadCodeElim && req.dce.module_name.empty()) {
        for (const auto& dep_mod : dep_module_names_) {
            rres.patch.module_patches.erase(dep_mod);
        }
    }

    WorkspacePatchOutcome pres = apply_and_verify_patch(rres.patch, opts, dry_run);
    out.ok = pres.ok;
    out.committed = pres.committed;
    out.dry_run = pres.dry_run;
    out.summary = std::move(rres.summary);
    out.blast_radius = std::move(pres.blast_radius);
    out.diagnostics = std::move(pres.diagnostics);
    return out;
}

std::string TelosWorkspace::compute_obj_cache_key(
    const std::string& mod_name,
    const std::string& opt_level,
    const std::string& cpu,
    const std::vector<std::string>& overflow_proved_fn_ids,
    const std::vector<std::string>& loops_proved_fn_ids,
    std::string_view target_triple,
    const std::unordered_map<std::string, std::vector<std::string>>*
        imported_pure_terminating_fn_ids) const {
    std::unordered_map<std::string, const TelosModule*> mod_map;
    mod_map.reserve(modules_.size());
    for (const auto& m : modules_) {
        mod_map.emplace(m.module_name, &m);
    }

    const auto mod_it = mod_map.find(mod_name);
    if (mod_it == mod_map.end()) {
        return {};
    }
    const TelosModule* mod = mod_it->second;

    // Traverse full transitive upstream import closure (fail closed if any upstream module is absent)
    std::vector<std::pair<std::string, std::string>> direct_bindings;
    direct_bindings.reserve(mod->imports.size());
    std::queue<std::string> q;
    std::unordered_set<std::string> visited_deps;

    for (const auto& imp : mod->imports) {
        direct_bindings.emplace_back(std::string(imp.effective_alias()), imp.module_name);
        if (visited_deps.insert(imp.module_name).second) {
            q.push(imp.module_name);
        }
    }
    std::sort(direct_bindings.begin(), direct_bindings.end());

    std::vector<std::pair<std::string, std::string>> transitive_ifaces;
    while (!q.empty()) {
        const std::string dep_name = std::move(q.front());
        q.pop();
        const auto dep_it = mod_map.find(dep_name);
        if (dep_it == mod_map.end()) {
            return {};  // Fail closed on unresolved transitive dependency
        }
        std::string iface_hash;
        if (auto it = module_interface_hashes_.find(dep_name);
            it != module_interface_hashes_.end()) {
            iface_hash = it->second;
        } else {
            iface_hash = compute_interface_sha256(*dep_it->second);
        }
        transitive_ifaces.emplace_back(dep_name, std::move(iface_hash));

        for (const auto& sub_imp : dep_it->second->imports) {
            if (visited_deps.insert(sub_imp.module_name).second) {
                q.push(sub_imp.module_name);
            }
        }
    }
    std::sort(transitive_ifaces.begin(), transitive_ifaces.end());

    std::string payload;
    payload.reserve(1024);
    append_lp(payload, "telos.obj.v4");
    append_lp(payload, kTelosVersion);
    append_lp(payload, opt_level);
    append_lp(payload, cpu);
    append_lp(payload, target_triple);

    auto enc = encode_lite3(*mod);
    if (enc.ok) {
        append_lp(payload,
                  std::string_view(reinterpret_cast<const char*>(enc.value.data()), enc.value.size()));
    } else {
        append_lp(payload, encode_json(*mod));
    }

    append_lp(payload, "direct_imports:" + std::to_string(direct_bindings.size()));
    for (const auto& [alias, target_mod] : direct_bindings) {
        append_lp(payload, alias);
        append_lp(payload, target_mod);
    }

    append_lp(payload, "transitive_ifaces:" + std::to_string(transitive_ifaces.size()));
    for (const auto& [dep_mod, ih] : transitive_ifaces) {
        append_lp(payload, dep_mod);
        append_lp(payload, ih);
    }

    std::vector<std::string> sorted_overflow = overflow_proved_fn_ids;
    std::sort(sorted_overflow.begin(), sorted_overflow.end());
    append_lp(payload, "overflow:" + std::to_string(sorted_overflow.size()));
    for (const auto& id : sorted_overflow) {
        append_lp(payload, id);
    }

    std::vector<std::string> sorted_loops = loops_proved_fn_ids;
    std::sort(sorted_loops.begin(), sorted_loops.end());
    append_lp(payload, "loops:" + std::to_string(sorted_loops.size()));
    for (const auto& id : sorted_loops) {
        append_lp(payload, id);
    }

    if (imported_pure_terminating_fn_ids != nullptr) {
        append_lp(payload, "upstream_pure_terminating:" + std::to_string(transitive_ifaces.size()));
        for (const auto& [dep_mod, _ih] : transitive_ifaces) {
            append_lp(payload, dep_mod);
            const auto hint_it = imported_pure_terminating_fn_ids->find(dep_mod);
            if (hint_it == imported_pure_terminating_fn_ids->end()) {
                append_lp(payload, "0");
            } else {
                std::vector<std::string> sorted_pt = hint_it->second;
                std::sort(sorted_pt.begin(), sorted_pt.end());
                sorted_pt.erase(std::unique(sorted_pt.begin(), sorted_pt.end()), sorted_pt.end());
                append_lp(payload, std::to_string(sorted_pt.size()));
                for (const auto& fn_id : sorted_pt) {
                    append_lp(payload, fn_id);
                }
            }
        }
    } else {
        append_lp(payload, "upstream_pure_terminating:none");
    }

    return dendron::synth::sha256_hex(std::string_view(payload));
}

std::string TelosWorkspace::compute_workspace_lto_cache_key(
    const std::string& opt_level,
    const std::string& cpu,
    const std::unordered_map<std::string, std::vector<std::string>>& overflow_by_mod,
    const std::unordered_map<std::string, std::vector<std::string>>& loops_by_mod,
    std::string_view target_triple,
    const std::unordered_map<std::string, std::vector<std::string>>*
        pure_terminating_by_mod) const {
    if (modules_.empty()) {
        return {};
    }

    std::vector<const TelosModule*> sorted_mods;
    sorted_mods.reserve(modules_.size());
    for (const auto& m : modules_) {
        sorted_mods.push_back(&m);
    }
    std::sort(sorted_mods.begin(), sorted_mods.end(),
              [](const TelosModule* a, const TelosModule* b) {
                  return a->module_name < b->module_name;
              });

    std::string payload;
    payload.reserve(4096);
    append_lp(payload, "telos.ws_lto.v8");
    append_lp(payload, kTelosVersion);
    append_lp(payload, opt_level);
    append_lp(payload, cpu);
    append_lp(payload, target_triple);
    append_lp(payload, "modules:" + std::to_string(sorted_mods.size()));

    auto append_sorted_ids = [&](std::string_view tag, const std::vector<std::string>* ids) {
        if (ids == nullptr || ids->empty()) {
            append_lp(payload, std::string(tag) + ":0");
            return;
        }
        std::vector<std::string> copy = *ids;
        std::sort(copy.begin(), copy.end());
        copy.erase(std::unique(copy.begin(), copy.end()), copy.end());
        append_lp(payload, std::string(tag) + ":" + std::to_string(copy.size()));
        for (const auto& id : copy) {
            append_lp(payload, id);
        }
    };

    for (const TelosModule* mod : sorted_mods) {
        append_lp(payload, mod->module_name);
        auto enc = encode_lite3(*mod);
        if (enc.ok) {
            append_lp(payload, std::string_view(reinterpret_cast<const char*>(enc.value.data()),
                                                enc.value.size()));
        } else {
            append_lp(payload, encode_json(*mod));
        }

        const auto ov_it = overflow_by_mod.find(mod->module_name);
        append_sorted_ids("overflow", ov_it == overflow_by_mod.end() ? nullptr : &ov_it->second);
        const auto lp_it = loops_by_mod.find(mod->module_name);
        append_sorted_ids("loops", lp_it == loops_by_mod.end() ? nullptr : &lp_it->second);
        if (pure_terminating_by_mod != nullptr) {
            const auto pt_it = pure_terminating_by_mod->find(mod->module_name);
            append_sorted_ids("pure_term",
                              pt_it == pure_terminating_by_mod->end() ? nullptr : &pt_it->second);
        } else {
            append_lp(payload, "pure_term:none");
        }
    }

    return dendron::synth::sha256_hex(std::string_view(payload));
}

std::optional<std::filesystem::path> TelosWorkspace::lookup_cached_obj(
    const std::string& mod_name,
    const std::string& obj_key) const {
    if (!is_valid_hex_key(obj_key)) {
        return std::nullopt;
    }
    const auto rec = store_->load_obj_cache(mod_name);
    if (!rec.has_value() || rec->obj_cache_key != obj_key) {
        return std::nullopt;
    }
    const std::string expected_rel = ".telos_ws/obj/" + obj_key + ".o";
    if (rec->rel_obj_path != expected_rel) {
        return std::nullopt;
    }
    const std::filesystem::path obj_path =
        root_dir_ / kWorkspaceStateDirName / "obj" / (obj_key + ".o");
    std::error_code ec;
    if (!std::filesystem::is_regular_file(obj_path, ec)) {
        return std::nullopt;
    }
    return obj_path;
}

WorkspaceIoResult TelosWorkspace::record_cached_obj(const std::string& mod_name,
                                                    const std::string& obj_key,
                                                    const std::string& opt_level,
                                                    const std::string& cpu,
                                                    const std::filesystem::path& obj_path) {
    if (mod_name.empty()) {
        return {false, "module_name must not be empty"};
    }
    if (!is_valid_hex_key(obj_key)) {
        return {false, "obj_key must be a valid hex SHA-256 digest"};
    }

    std::error_code ec;
    if (!std::filesystem::is_regular_file(obj_path, ec)) {
        return {false, "Object file does not exist: " + obj_path.string()};
    }

    const std::filesystem::path cache_dir = root_dir_ / kWorkspaceStateDirName / "obj";
    std::filesystem::create_directories(cache_dir, ec);
    if (ec) {
        return {false, "Failed to create object cache directory: " + ec.message()};
    }

    const std::filesystem::path dst_path = cache_dir / (obj_key + ".o");
    const std::filesystem::path src_canon = std::filesystem::weakly_canonical(obj_path, ec);
    const std::filesystem::path dst_canon = std::filesystem::weakly_canonical(dst_path, ec);
    if (src_canon != dst_canon) {
        const auto bytes = read_file_bytes(obj_path);
        if (!bytes.has_value()) {
            return {false, "Failed to read object file: " + obj_path.string()};
        }
        auto wres = write_file_atomic(dst_path, *bytes);
        if (!wres.ok) {
            return wres;
        }
    }

    StoredObjCacheRecord rec;
    rec.module_name = mod_name;
    rec.obj_cache_key = obj_key;
    rec.rel_obj_path = ".telos_ws/obj/" + obj_key + ".o";
    rec.opt_level = opt_level;
    rec.cpu = cpu;
    store_->save_obj_cache(rec);
    store_->flush();
    if (store_->is_cdc_enabled()) {
        const std::string node_id = "mod:" + mod_name;
        std::string payload = "{";
        payload += "\"nodeId\":\"" + json_escape_str(node_id) + "\",";
        payload += "\"agent\":\"Builder\",";
        payload += "\"status\":\"verified\",";
        payload += "\"summary\":\"" + json_escape_str(mod_name + " compiled (-" + opt_level + " " + cpu + ")") + "\",";
        payload += "\"opt_level\":\"" + json_escape_str(opt_level) + "\",";
        payload += "\"cpu\":\"" + json_escape_str(cpu) + "\"";
        payload += "}";
        store_->publish_cdc_kv("telos:build:" + mod_name, payload);
    }
    return {true, {}};
}

std::vector<std::filesystem::path> TelosWorkspace::depfile_prerequisites() const {
    std::vector<std::filesystem::path> prereqs;
    const std::filesystem::path root_manifest =
        (root_dir_ / kWorkspaceManifestFilename).lexically_normal();
    prereqs.push_back(root_manifest);

    std::vector<std::filesystem::path> rest;
    rest.reserve(manifest_.modules.size() + resolved_dependencies_.size() * 4);
    for (const auto& entry : manifest_.modules) {
        std::filesystem::path resolved;
        if (is_safe_workspace_relative_path(root_dir_, entry.path, &resolved)) {
            rest.push_back(resolved.lexically_normal());
        } else {
            rest.push_back((root_dir_ / entry.path).lexically_normal());
        }
    }
    for (const auto& dep : resolved_dependencies_) {
        rest.push_back((dep.root_dir / kWorkspaceManifestFilename).lexically_normal());
        for (const auto& mod : dep.modules) {
            rest.push_back(mod.abs_path.lexically_normal());
        }
    }
    std::sort(rest.begin(), rest.end());
    rest.erase(std::unique(rest.begin(), rest.end()), rest.end());
    for (auto& p : rest) {
        if (p != root_manifest) {
            prereqs.push_back(std::move(p));
        }
    }
    return prereqs;
}

WorkspaceLockResult TelosWorkspace::generate_lockfile(bool write_to_disk) {
    WorkspaceLockResult res;
    res.lockfile_path = root_dir_ / kWorkspaceLockFilename;

    auto sync_res = sync(/*force_rebuild=*/false);
    if (!sync_res.ok) {
        res.ok = false;
        res.error = sync_res.diagnostics.empty() ? "Failed to sync workspace"
                                                 : sync_res.diagnostics.front().message;
        res.diagnostics = std::move(sync_res.diagnostics);
        return res;
    }

    WorkspaceLockfile lf;
    lf.schema_version = 1;
    lf.workspace_name = manifest_.workspace_name;
    lf.dependencies.reserve(resolved_dependencies_.size());

    for (const auto& dep : resolved_dependencies_) {
        LockfileDependencyEntry entry;
        entry.name = dep.name;
        entry.path = dep.declared_path;
        entry.git = dep.git;
        entry.rev = dep.rev;
        entry.workspace_sha256 = dep.workspace_sha256;
        entry.interface_sha256 = dep.interface_sha256;
        entry.modules.reserve(dep.modules.size());
        for (const auto& mod : dep.modules) {
            entry.modules.push_back(LockfileModuleEntry{
                mod.name,
                mod.rel_path,
                mod.module_sha256,
                mod.interface_sha256,
            });
        }
        std::sort(entry.modules.begin(), entry.modules.end(),
                  [](const LockfileModuleEntry& a, const LockfileModuleEntry& b) {
                      if (a.name != b.name) return a.name < b.name;
                      return a.path < b.path;
                  });
        lf.dependencies.push_back(std::move(entry));
    }

    std::sort(lf.dependencies.begin(), lf.dependencies.end(),
              [](const LockfileDependencyEntry& a, const LockfileDependencyEntry& b) {
                  if (a.name != b.name) return a.name < b.name;
                  if (a.path != b.path) return a.path < b.path;
                  return a.workspace_sha256 < b.workspace_sha256;
              });

    res.lockfile = std::move(lf);
    if (write_to_disk) {
        const std::string serialized = serialize_workspace_lockfile(res.lockfile);
        const auto wres = write_file_atomic(res.lockfile_path, serialized);
        if (!wres.ok) {
            res.ok = false;
            res.error = wres.error;
            res.diagnostics.push_back(make_ws_diag(
                ErrorCode::DomainValidationFailed, "LockfileWriteFailed", "$", wres.error));
            return res;
        }
        res.written = true;
    }

    res.ok = true;
    res.up_to_date = true;
    return res;
}

WorkspaceLockResult TelosWorkspace::check_lockfile() {
    WorkspaceLockResult expected_res = generate_lockfile(/*write_to_disk=*/false);
    if (!expected_res.ok) {
        return expected_res;
    }

    WorkspaceLockResult res;
    res.lockfile_path = expected_res.lockfile_path;
    res.lockfile = expected_res.lockfile;

    WorkspaceLockResult loaded = load_workspace_lockfile(res.lockfile_path);
    if (!loaded.ok) {
        res.ok = false;
        res.up_to_date = false;
        res.error = loaded.error;
        res.mismatches.push_back(loaded.error);
        res.diagnostics = std::move(loaded.diagnostics);
        return res;
    }

    const WorkspaceLockfile& actual = loaded.lockfile;
    const WorkspaceLockfile& expected = expected_res.lockfile;

    auto record_diff = [&](std::string jp,
                           std::string msg,
                           std::string exp_val,
                           std::string act_val) {
        res.mismatches.push_back(msg);
        res.diagnostics.push_back(make_ws_diag(
            ErrorCode::DomainValidationFailed,
            "LockfileMismatch",
            std::move(jp),
            std::move(msg),
            std::move(exp_val),
            std::move(act_val)));
    };

    if (actual.schema_version != expected.schema_version) {
        record_diff("$.schema_version",
                    "schema_version mismatch in telos.lock",
                    std::to_string(expected.schema_version),
                    std::to_string(actual.schema_version));
    }
    if (actual.workspace_name != expected.workspace_name) {
        record_diff("$.workspace_name",
                    "workspace_name mismatch: expected '" + expected.workspace_name + "', got '" +
                        actual.workspace_name + "'",
                    expected.workspace_name,
                    actual.workspace_name);
    }

    auto dep_key = [](const LockfileDependencyEntry& d) { return d.name + '\0' + d.path; };
    std::unordered_map<std::string, const LockfileDependencyEntry*> actual_deps;
    for (const auto& d : actual.dependencies) {
        actual_deps.emplace(dep_key(d), &d);
    }
    std::unordered_map<std::string, const LockfileDependencyEntry*> expected_deps;
    for (const auto& d : expected.dependencies) {
        expected_deps.emplace(dep_key(d), &d);
    }

    for (const auto& exp_dep : expected.dependencies) {
        const std::string jp = "$.dependencies." + exp_dep.name;
        auto ait = actual_deps.find(dep_key(exp_dep));
        if (ait == actual_deps.end()) {
            record_diff(jp,
                        "Dependency '" + exp_dep.name + "' (path '" + exp_dep.path +
                            "') is missing from telos.lock",
                        exp_dep.name,
                        "<missing>");
            continue;
        }
        const auto& act_dep = *ait->second;
        if (act_dep.git != exp_dep.git) {
            record_diff(jp + ".git",
                        "Dependency '" + exp_dep.name + "' git mismatch",
                        exp_dep.git, act_dep.git);
        }
        if (act_dep.rev != exp_dep.rev) {
            record_diff(jp + ".rev",
                        "Dependency '" + exp_dep.name + "' rev mismatch",
                        exp_dep.rev, act_dep.rev);
        }
        if (act_dep.workspace_sha256 != exp_dep.workspace_sha256) {
            record_diff(jp + ".workspace_sha256",
                        "Dependency '" + exp_dep.name + "' workspace_sha256 mismatch (stale lockfile)",
                        exp_dep.workspace_sha256, act_dep.workspace_sha256);
        }
        if (act_dep.interface_sha256 != exp_dep.interface_sha256) {
            record_diff(jp + ".interface_sha256",
                        "Dependency '" + exp_dep.name + "' interface_sha256 mismatch (stale lockfile)",
                        exp_dep.interface_sha256, act_dep.interface_sha256);
        }

        std::unordered_map<std::string, const LockfileModuleEntry*> actual_mods;
        for (const auto& m : act_dep.modules) {
            actual_mods.emplace(m.name, &m);
        }
        std::unordered_map<std::string, const LockfileModuleEntry*> expected_mods;
        for (const auto& m : exp_dep.modules) {
            expected_mods.emplace(m.name, &m);
        }

        for (const auto& exp_mod : exp_dep.modules) {
            const std::string mjp = jp + ".modules." + exp_mod.name;
            auto mit = actual_mods.find(exp_mod.name);
            if (mit == actual_mods.end()) {
                record_diff(mjp,
                            "Module '" + exp_mod.name + "' in dependency '" + exp_dep.name +
                                "' is missing from telos.lock",
                            exp_mod.name, "<missing>");
                continue;
            }
            const auto& act_mod = *mit->second;
            if (act_mod.path != exp_mod.path) {
                record_diff(mjp + ".path",
                            "Module '" + exp_mod.name + "' path mismatch in dependency '" +
                                exp_dep.name + "'",
                            exp_mod.path, act_mod.path);
            }
            if (act_mod.module_sha256 != exp_mod.module_sha256) {
                record_diff(mjp + ".module_sha256",
                            "Module '" + exp_mod.name + "' module_sha256 mismatch in dependency '" +
                                exp_dep.name + "'",
                            exp_mod.module_sha256, act_mod.module_sha256);
            }
            if (act_mod.interface_sha256 != exp_mod.interface_sha256) {
                record_diff(mjp + ".interface_sha256",
                            "Module '" + exp_mod.name +
                                "' interface_sha256 mismatch in dependency '" + exp_dep.name + "'",
                            exp_mod.interface_sha256, act_mod.interface_sha256);
            }
        }
        for (const auto& act_mod : act_dep.modules) {
            if (!expected_mods.contains(act_mod.name)) {
                record_diff(jp + ".modules." + act_mod.name,
                            "Stale module '" + act_mod.name + "' in dependency '" + exp_dep.name +
                                "' present in telos.lock",
                            "<absent>", act_mod.name);
            }
        }
    }

    for (const auto& act_dep : actual.dependencies) {
        if (!expected_deps.contains(dep_key(act_dep))) {
            record_diff("$.dependencies." + act_dep.name,
                        "Stale dependency '" + act_dep.name + "' (path '" + act_dep.path +
                            "') present in telos.lock",
                        "<absent>", act_dep.name);
        }
    }

    if (res.mismatches.empty() && !(actual == expected)) {
        record_diff("$",
                    "telos.lock ordering or structure differs from canonical lockfile; run 'telos ws lock'",
                    "canonical sorted telos.lock",
                    "non-canonical telos.lock");
    }

    if (res.mismatches.empty()) {
        res.ok = true;
        res.up_to_date = true;
    } else {
        res.ok = false;
        res.up_to_date = false;
        res.error = "telos.lock is out of date (" + std::to_string(res.mismatches.size()) +
                    " mismatch(es)): " + res.mismatches.front();
    }
    return res;
}

}  // namespace telos
