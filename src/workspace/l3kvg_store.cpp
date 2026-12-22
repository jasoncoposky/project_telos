#include "telos/workspace.hpp"

#if defined(TELOS_HAS_L3KVG)
#include "L3KVG/Engine.hpp"
#include "engine/store.hpp"
#include "buffer.hpp"
#endif

#include <bit>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

namespace telos {

#if defined(TELOS_HAS_L3KVG)

namespace {

inline constexpr size_t kScanLimit = 10000000;
inline constexpr std::string_view kMetaKey = "meta:workspace";
inline constexpr std::string_view kModPrefix = "mod:";
inline constexpr std::string_view kSymPrefix = "sym:";
inline constexpr std::string_view kProofPrefix = "proof:";
inline constexpr std::string_view kObjPrefix = "obj:";

std::optional<uint64_t> parse_node_key_id(std::string_view key) noexcept {
    if (key.size() > 4 && key.starts_with("n:{") && key.back() == '}') {
        const std::string_view hex = key.substr(3, key.size() - 4);
        uint64_t id = 0;
        const auto [ptr, ec] = std::from_chars(hex.data(), hex.data() + hex.size(), id, 16);
        if (ec == std::errc{} && ptr == hex.data() + hex.size()) {
            return id;
        }
    }
    return std::nullopt;
}

using EdgeKeyTuple = std::tuple<uint64_t, uint64_t, std::string, uint32_t>;

struct EdgeTupleHash {
    size_t operator()(const EdgeKeyTuple& t) const noexcept {
        size_t h = std::hash<uint64_t>{}(std::get<0>(t));
        h ^= std::hash<uint64_t>{}(std::get<1>(t)) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        h ^= std::hash<std::string>{}(std::get<2>(t)) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        h ^= std::hash<uint32_t>{}(std::get<3>(t)) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return h;
    }
};

uint32_t float_weight_bits(double w) noexcept {
    const float fw = static_cast<float>(w);
    return std::bit_cast<uint32_t>(fw == 0.0f ? 0.0f : fw);
}

class L3KVGWorkspaceStore final : public IWorkspaceStore {
public:
    explicit L3KVGWorkspaceStore(std::unique_ptr<l3kvg::Engine> engine)
        : engine_(std::move(engine)) {}

    ~L3KVGWorkspaceStore() override {
        if (engine_) {
            try {
                engine_->flush();
            } catch (...) {
            }
            engine_.reset();
        }
    }

    std::string backend_name() const override { return "l3kvg"; }

    // ------------------------------------------------------------------------
    // meta:workspace
    // ------------------------------------------------------------------------
    std::optional<StoredWorkspaceMeta> load_meta() const override {
        auto* store = engine_->get_store();
        if (store == nullptr) return std::nullopt;
        const lite3cpp::Buffer buf = store->get(kMetaKey);
        if (buf.size() < lite3cpp::config::node_size) {
            return std::nullopt;
        }

        StoredWorkspaceMeta meta;
        if (auto sv = buf.try_get_i64(0, lite3cpp::HashedKey("schema_version")); sv && *sv >= 0) {
            meta.schema_version = static_cast<uint32_t>(*sv);
        }
        if (auto tv = buf.try_get_str(0, lite3cpp::HashedKey("telos_version"))) {
            meta.telos_version = std::string(*tv);
        }
        if (auto mh = buf.try_get_str(0, lite3cpp::HashedKey("manifest_sha256"))) {
            meta.manifest_sha256 = std::string(*mh);
        }
        if (auto ep = buf.try_get_i64(0, lite3cpp::HashedKey("epoch")); ep && *ep >= 0) {
            meta.epoch = static_cast<uint64_t>(*ep);
        }
        if (auto arr_ofs = buf.try_get_arr(0, lite3cpp::HashedKey("topological_order"))) {
            for (uint32_t i = 0;; ++i) {
                auto elem = buf.arr_try_get_str(*arr_ofs, i);
                if (!elem.has_value()) break;
                meta.topological_order.emplace_back(*elem);
            }
        }
        return meta;
    }

    void save_meta(const StoredWorkspaceMeta& meta) override {
        auto* store = engine_->get_store();
        if (store == nullptr) return;
        lite3cpp::Buffer buf;
        buf.init_object();
        buf.set_i64(0, lite3cpp::HashedKey("schema_version"),
                    static_cast<int64_t>(meta.schema_version));
        buf.set_str(0, lite3cpp::HashedKey("telos_version"), meta.telos_version);
        buf.set_str(0, lite3cpp::HashedKey("manifest_sha256"), meta.manifest_sha256);
        buf.set_i64(0, lite3cpp::HashedKey("epoch"), static_cast<int64_t>(meta.epoch));
        const size_t arr = buf.set_arr(0, lite3cpp::HashedKey("topological_order"));
        for (const auto& mod_name : meta.topological_order) {
            buf.arr_append_str(arr, mod_name);
        }
        store->put(std::string(kMetaKey), buf.move_to_string());
    }

    // ------------------------------------------------------------------------
    // mod:<module_name>
    // ------------------------------------------------------------------------
    std::optional<StoredModuleRecord> load_module(std::string_view module_name) const override {
        auto* store = engine_->get_store();
        if (store == nullptr) return std::nullopt;
        std::string key;
        key.reserve(kModPrefix.size() + module_name.size());
        key.append(kModPrefix);
        key.append(module_name);

        const lite3cpp::Buffer buf = store->get(key);
        return decode_module_record(buf);
    }

    std::vector<StoredModuleRecord> list_modules() const override {
        std::vector<StoredModuleRecord> out;
        auto entries = engine_->scan_kv_prefix(std::string(kModPrefix), "", kScanLimit);
        out.reserve(entries.size());
        for (const auto& [k, buf] : entries) {
            (void)k;
            if (auto rec = decode_module_record(buf); rec.has_value()) {
                out.push_back(std::move(*rec));
            }
        }
        return out;
    }

    void save_module(const StoredModuleRecord& rec) override {
        auto* store = engine_->get_store();
        if (store == nullptr) return;
        lite3cpp::Buffer buf;
        buf.init_object();
        buf.set_str(0, lite3cpp::HashedKey("module_name"), rec.module_name);
        buf.set_str(0, lite3cpp::HashedKey("rel_path"), rec.rel_path);
        buf.set_str(0, lite3cpp::HashedKey("source_sha256"), rec.source_sha256);
        buf.set_str(0, lite3cpp::HashedKey("interface_sha256"), rec.interface_sha256);
        buf.set_bytes(0, lite3cpp::HashedKey("lite3_blob"),
                      std::span<const std::byte>(
                          reinterpret_cast<const std::byte*>(rec.lite3_blob.data()),
                          rec.lite3_blob.size()));
        store->put(std::string(kModPrefix) + rec.module_name, buf.move_to_string());
    }

    void remove_module(std::string_view module_name) override {
        auto* store = engine_->get_store();
        if (store == nullptr) return;
        store->del(std::string(kModPrefix) + std::string(module_name));
    }

    // ------------------------------------------------------------------------
    // sym:<module_name>::<id>
    // ------------------------------------------------------------------------
    std::vector<StoredSymbolRecord> list_symbols() const override {
        std::vector<StoredSymbolRecord> out;
        auto entries = engine_->scan_kv_prefix(std::string(kSymPrefix), "", kScanLimit);
        out.reserve(entries.size());
        for (const auto& [k, buf] : entries) {
            (void)k;
            if (auto rec = decode_symbol_record(buf); rec.has_value()) {
                out.push_back(std::move(*rec));
            }
        }
        return out;
    }

    void replace_module_symbols(std::string_view module_name,
                                const std::vector<StoredSymbolRecord>& symbols) override {
        auto* store = engine_->get_store();
        if (store == nullptr) return;

        const std::string prefix = std::string(kSymPrefix) + std::string(module_name) + "::";
        const auto existing = engine_->scan_kv_prefix(prefix, "", kScanLimit);
        std::unordered_set<std::string> new_keys;
        new_keys.reserve(symbols.size());
        for (const auto& sym : symbols) {
            std::string key = prefix + sym.symbol_id;
            new_keys.insert(key);

            lite3cpp::Buffer buf;
            buf.init_object();
            buf.set_str(0, lite3cpp::HashedKey("module_name"), sym.module_name);
            buf.set_str(0, lite3cpp::HashedKey("symbol_id"), sym.symbol_id);
            buf.set_str(0, lite3cpp::HashedKey("kind"), sym.kind);
            buf.set_str(0, lite3cpp::HashedKey("name"), sym.name);
            buf.set_i64(0, lite3cpp::HashedKey("visibility"),
                        static_cast<int64_t>(sym.visibility));
            buf.set_i64(0, lite3cpp::HashedKey("node_id"), static_cast<int64_t>(sym.node_id));
            buf.set_str(0, lite3cpp::HashedKey("body_sha256"), sym.body_sha256);
            store->put(std::move(key), buf.move_to_string());
        }
        for (const auto& [old_key, _] : existing) {
            if (!new_keys.contains(old_key)) {
                store->del(old_key);
            }
        }
    }

    void remove_module_symbols(std::string_view module_name) override {
        auto* store = engine_->get_store();
        if (store == nullptr) return;
        const std::string prefix = std::string(kSymPrefix) + std::string(module_name) + "::";
        const auto existing = engine_->scan_kv_prefix(prefix, "", kScanLimit);
        for (const auto& [old_key, _] : existing) {
            store->del(old_key);
        }
    }

    // ------------------------------------------------------------------------
    // proof:<proof_key> (IVcProofCache)
    // ------------------------------------------------------------------------
    std::optional<FnProofCacheEntry> lookup(std::string_view key) const override {
        auto* store = engine_->get_store();
        if (store == nullptr) return std::nullopt;
        std::string full_key;
        full_key.reserve(kProofPrefix.size() + key.size());
        full_key.append(kProofPrefix);
        full_key.append(key);

        const lite3cpp::Buffer buf = store->get(full_key);
        if (buf.size() < lite3cpp::config::node_size) {
            return std::nullopt;
        }
        const auto proved = buf.try_get_bool(0, lite3cpp::HashedKey("proved"));
        if (!proved.has_value()) {
            return std::nullopt;
        }

        FnProofCacheEntry entry;
        entry.proved = *proved;
        if (auto v = buf.try_get_i64(0, lite3cpp::HashedKey("vc_checks_passed")); v && *v >= 0) {
            entry.vc_checks_passed = static_cast<size_t>(*v);
        }
        if (auto v = buf.try_get_i64(0, lite3cpp::HashedKey("loops_proved")); v && *v >= 0) {
            entry.loops_proved = static_cast<size_t>(*v);
        }
        if (auto v = buf.try_get_i64(0, lite3cpp::HashedKey("slice_bounds_proved")); v && *v >= 0) {
            entry.slice_bounds_proved = static_cast<size_t>(*v);
        }
        if (auto v = buf.try_get_bool(0, lite3cpp::HashedKey("overflow_proved"))) {
            entry.overflow_proved = *v;
        }
        if (auto v = buf.try_get_bool(0, lite3cpp::HashedKey("loop_proved"))) {
            entry.loop_proved = *v;
        }
        return entry;
    }

    void store(std::string_view key, const FnProofCacheEntry& entry) override {
        auto* kv = engine_->get_store();
        if (kv == nullptr) return;
        lite3cpp::Buffer buf;
        buf.init_object();
        buf.set_bool(0, lite3cpp::HashedKey("proved"), entry.proved);
        buf.set_i64(0, lite3cpp::HashedKey("vc_checks_passed"),
                    static_cast<int64_t>(entry.vc_checks_passed));
        buf.set_i64(0, lite3cpp::HashedKey("loops_proved"),
                    static_cast<int64_t>(entry.loops_proved));
        buf.set_i64(0, lite3cpp::HashedKey("slice_bounds_proved"),
                    static_cast<int64_t>(entry.slice_bounds_proved));
        buf.set_bool(0, lite3cpp::HashedKey("overflow_proved"), entry.overflow_proved);
        buf.set_bool(0, lite3cpp::HashedKey("loop_proved"), entry.loop_proved);

        std::string full_key;
        full_key.reserve(kProofPrefix.size() + key.size());
        full_key.append(kProofPrefix);
        full_key.append(key);
        kv->put(std::move(full_key), buf.move_to_string());
    }

    size_t count_proof_entries() const override {
        auto* store = engine_->get_store();
        if (store == nullptr) return 0;
        return store->get_prefix_keys_all_shards(std::string(kProofPrefix), "", kScanLimit).size();
    }

    // ------------------------------------------------------------------------
    // obj:<module_name>
    // ------------------------------------------------------------------------
    std::optional<StoredObjCacheRecord> load_obj_cache(std::string_view module_name) const override {
        auto* store = engine_->get_store();
        if (store == nullptr) return std::nullopt;
        const lite3cpp::Buffer buf =
            store->get(std::string(kObjPrefix) + std::string(module_name));
        if (buf.size() < lite3cpp::config::node_size) {
            return std::nullopt;
        }
        StoredObjCacheRecord rec;
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("module_name"))) {
            rec.module_name = std::string(*v);
        }
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("obj_cache_key"))) {
            rec.obj_cache_key = std::string(*v);
        }
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("rel_obj_path"))) {
            rec.rel_obj_path = std::string(*v);
        }
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("opt_level"))) {
            rec.opt_level = std::string(*v);
        }
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("cpu"))) {
            rec.cpu = std::string(*v);
        }
        if (rec.obj_cache_key.empty()) {
            return std::nullopt;
        }
        return rec;
    }

    void save_obj_cache(const StoredObjCacheRecord& rec) override {
        auto* store = engine_->get_store();
        if (store == nullptr) return;
        lite3cpp::Buffer buf;
        buf.init_object();
        buf.set_str(0, lite3cpp::HashedKey("module_name"), rec.module_name);
        buf.set_str(0, lite3cpp::HashedKey("obj_cache_key"), rec.obj_cache_key);
        buf.set_str(0, lite3cpp::HashedKey("rel_obj_path"), rec.rel_obj_path);
        buf.set_str(0, lite3cpp::HashedKey("opt_level"), rec.opt_level);
        buf.set_str(0, lite3cpp::HashedKey("cpu"), rec.cpu);
        store->put(std::string(kObjPrefix) + rec.module_name, buf.move_to_string());
    }

    void remove_obj_cache(std::string_view module_name) override {
        auto* store = engine_->get_store();
        if (store == nullptr) return;
        store->del(std::string(kObjPrefix) + std::string(module_name));
    }

    size_t count_obj_entries() const override {
        auto* store = engine_->get_store();
        if (store == nullptr) return 0;
        return store->get_prefix_keys_all_shards(std::string(kObjPrefix), "", kScanLimit).size();
    }

    // ------------------------------------------------------------------------
    // Persisted whole-workspace InsightGraph nodes & edges
    // ------------------------------------------------------------------------
    void replace_graph(const std::vector<StoredGraphNode>& nodes,
                       const std::vector<StoredGraphEdge>& edges) override {
        std::unordered_set<uint64_t> desired_nodes;
        desired_nodes.reserve(nodes.size());
        for (const auto& n : nodes) {
            desired_nodes.insert(n.node_id);
        }

        // Remove stale nodes (also removes edges incident to those nodes)
        const auto existing_nodes = engine_->scan_kv_prefix("n:", "", kScanLimit);
        for (const auto& [key, _] : existing_nodes) {
            if (auto nid = parse_node_key_id(key); nid.has_value()) {
                if (!desired_nodes.contains(*nid)) {
                    engine_->del_node(*nid);
                }
            }
        }

        // Upsert current nodes as Lite3 payloads
        for (const auto& n : nodes) {
            lite3cpp::Buffer buf;
            buf.init_object();
            buf.set_str(0, lite3cpp::HashedKey("module_name"), n.module_name);
            buf.set_str(0, lite3cpp::HashedKey("kind"), n.kind);
            buf.set_str(0, lite3cpp::HashedKey("symbol_id"), n.symbol_id);
            buf.set_str(0, lite3cpp::HashedKey("json_path"), n.json_path);
            engine_->put_node(n.node_id, buf.move_to_string());
        }

        // Reconcile edges against AdjacencyStore (including float weight matching AdjacencyStore)
        std::unordered_set<EdgeKeyTuple, EdgeTupleHash> desired_edges;
        desired_edges.reserve(edges.size());
        for (const auto& e : edges) {
            desired_edges.emplace(e.src_id, e.dst_id, e.label, float_weight_bits(e.weight));
        }

        struct OldEdge {
            uint64_t src;
            uint64_t dst;
            std::string label;
            double weight;
        };
        std::vector<OldEdge> stale_edges;
        std::unordered_set<EdgeKeyTuple, EdgeTupleHash> active_set;

        const auto& label_reg = engine_->get_label_registry();
        engine_->get_adjacency_store().snapshot_active_edges(
            [&](size_t count) {
                stale_edges.reserve(count);
                active_set.reserve(count);
            },
            [&](uint64_t src_id, const l3kvg::PackedEdge& pe) {
                std::string label(label_reg.get_label(pe.label_id));
                auto tup = std::make_tuple(
                    src_id, pe.target_id, label, float_weight_bits(static_cast<double>(pe.weight)));
                if (!desired_edges.contains(tup)) {
                    stale_edges.push_back(OldEdge{
                        src_id, pe.target_id, std::move(label), static_cast<double>(pe.weight)});
                } else {
                    active_set.insert(std::move(tup));
                }
            });

        for (const auto& se : stale_edges) {
            engine_->del_edge(se.src, se.label, se.weight, se.dst);
        }
        for (const auto& e : edges) {
            auto tup = std::make_tuple(e.src_id, e.dst_id, e.label, float_weight_bits(e.weight));
            if (active_set.insert(std::move(tup)).second) {
                engine_->add_edge(e.src_id, e.label, e.weight, e.dst_id);
            }
        }
    }

    size_t graph_node_count() const override {
        auto* store = engine_->get_store();
        if (store == nullptr) return 0;
        const auto keys = store->get_prefix_keys_all_shards("n:", "", kScanLimit);
        size_t count = 0;
        for (const auto& key : keys) {
            if (parse_node_key_id(key).has_value()) {
                ++count;
            }
        }
        return count;
    }

    size_t graph_edge_count() const override {
        return engine_->get_adjacency_store().total_active_edges();
    }

    void flush() override {
        if (engine_) {
            engine_->flush();
        }
    }

private:
    static std::optional<StoredModuleRecord> decode_module_record(const lite3cpp::Buffer& buf) {
        if (buf.size() < lite3cpp::config::node_size) {
            return std::nullopt;
        }
        StoredModuleRecord rec;
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("module_name"))) {
            rec.module_name = std::string(*v);
        } else {
            return std::nullopt;
        }
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("rel_path"))) {
            rec.rel_path = std::string(*v);
        }
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("source_sha256"))) {
            rec.source_sha256 = std::string(*v);
        }
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("interface_sha256"))) {
            rec.interface_sha256 = std::string(*v);
        }
        if (auto bytes = buf.try_get_bytes(0, lite3cpp::HashedKey("lite3_blob"))) {
            rec.lite3_blob.resize(bytes->size());
            if (!bytes->empty()) {
                std::memcpy(rec.lite3_blob.data(), bytes->data(), bytes->size());
            }
        }
        return rec;
    }

    static std::optional<StoredSymbolRecord> decode_symbol_record(const lite3cpp::Buffer& buf) {
        if (buf.size() < lite3cpp::config::node_size) {
            return std::nullopt;
        }
        StoredSymbolRecord rec;
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("module_name"))) {
            rec.module_name = std::string(*v);
        } else {
            return std::nullopt;
        }
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("symbol_id")); v && !v->empty()) {
            rec.symbol_id = std::string(*v);
        } else {
            return std::nullopt;
        }
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("kind"))) {
            rec.kind = std::string(*v);
        }
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("name"))) {
            rec.name = std::string(*v);
        }
        if (auto v = buf.try_get_i64(0, lite3cpp::HashedKey("visibility"))) {
            rec.visibility = (*v != 0) ? Visibility::Public : Visibility::Private;
        }
        if (auto v = buf.try_get_i64(0, lite3cpp::HashedKey("node_id")); v && *v >= 0) {
            rec.node_id = static_cast<uint64_t>(*v);
        }
        if (auto v = buf.try_get_str(0, lite3cpp::HashedKey("body_sha256"))) {
            rec.body_sha256 = std::string(*v);
        }
        return rec;
    }

    std::unique_ptr<l3kvg::Engine> engine_;
};

}  // namespace

WorkspaceStoreOpenResult make_l3kvg_workspace_store(const std::filesystem::path& db_dir) {
    WorkspaceStoreOpenResult res;
    try {
        std::error_code ec;
        std::filesystem::create_directories(db_dir, ec);
        if (ec) {
            res.error = "Failed to create l3kvg store directory '" + db_dir.string() +
                        "': " + ec.message();
            return res;
        }

        l3kvg::Settings settings;
        settings.prefix_scan_limit = kScanLimit;
        settings.fallback_to_full_scan_on_index_miss = true;

        auto engine = std::make_unique<l3kvg::Engine>(
            db_dir.string(), /*node_id=*/1, /*ring=*/nullptr, /*thread_pool_size=*/2, settings);
        res.store = std::make_unique<L3KVGWorkspaceStore>(std::move(engine));
        res.ok = true;
    } catch (const std::exception& e) {
        res.error = std::string("Failed to initialize l3kvg::Engine at '") + db_dir.string() +
                    "': " + e.what();
    } catch (...) {
        res.error = "Unknown error initializing l3kvg::Engine at '" + db_dir.string() + "'";
    }
    return res;
}

#else

WorkspaceStoreOpenResult make_l3kvg_workspace_store(const std::filesystem::path& db_dir) {
    (void)db_dir;
    WorkspaceStoreOpenResult res;
    res.ok = false;
    res.error =
        "telos_workspace was compiled without native L3KVG support (TELOS_HAS_L3KVG not enabled)";
    return res;
}

#endif

}  // namespace telos
