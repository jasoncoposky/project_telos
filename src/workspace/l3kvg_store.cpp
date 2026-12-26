#include "telos/workspace.hpp"

#if defined(TELOS_HAS_L3KVG) || defined(TELOS_HAS_MORPHEKVG)
#include <morphekvg/cdc_bus.hpp>
#include <morphekvg/engine.hpp>
#include <morphekv/store.hpp>
#include <morphe/morphe.hpp>
#endif

#include <atomic>
#include <bit>
#include <charconv>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <iostream>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace telos {

#if defined(TELOS_HAS_L3KVG) || defined(TELOS_HAS_MORPHEKVG)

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

class MorpheKVGWorkspaceStore final : public IWorkspaceStore {
public:
    explicit MorpheKVGWorkspaceStore(std::unique_ptr<morphekvg::Engine> engine,
                                     std::unique_ptr<morphekvg::CdcBus> cdc_bus = nullptr)
        : engine_(std::move(engine)), cdc_bus_(std::move(cdc_bus)) {}

    ~MorpheKVGWorkspaceStore() override {
        if (cdc_bus_) {
            try {
                cdc_bus_->stop();
            } catch (...) {
            }
            cdc_bus_.reset();
        }
        if (engine_) {
            try {
                engine_->flush();
            } catch (...) {
            }
            engine_.reset();
        }
    }

    std::string backend_name() const override { return "morphekvg"; }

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
            [&](uint64_t src_id, const morphekvg::PackedEdge& pe) {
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

    bool is_cdc_enabled() const override {
        return cdc_bus_ != nullptr && cdc_bus_->is_running();
    }

    std::string cdc_endpoint() const override {
        return cdc_bus_ ? cdc_bus_->bound_endpoint() : std::string{};
    }

    void publish_cdc_node(const WorkspaceCdcNode& node) override {
        if (!is_cdc_enabled()) return;
        lite3cpp::Buffer buf(4096);
        buf.init_object();
        buf.set_str(0, lite3cpp::HashedKey("id"), node.id);
        if (!node.parent_id.empty()) {
            buf.set_str(0, lite3cpp::HashedKey("parentId"), node.parent_id);
        }
        buf.set_i64(0, lite3cpp::HashedKey("level"), node.level);
        buf.set_str(0, lite3cpp::HashedKey("kind"), node.kind);
        buf.set_str(0, lite3cpp::HashedKey("title"), node.title);
        if (!node.subtitle.empty()) {
            buf.set_str(0, lite3cpp::HashedKey("subtitle"), node.subtitle);
        }
        if (!node.status.empty()) {
            buf.set_str(0, lite3cpp::HashedKey("status"), node.status);
        }
        if (!node.agent.empty()) {
            buf.set_str(0, lite3cpp::HashedKey("agent"), node.agent);
        }
        if (!node.badges.empty()) {
            const size_t arr = buf.set_arr(0, lite3cpp::HashedKey("badges"));
            for (const auto& b : node.badges) {
                buf.arr_append_str(arr, b);
            }
        }
        if (!node.inputs.empty()) {
            const size_t in_arr = buf.set_arr(0, lite3cpp::HashedKey("inputs"));
            for (const auto& p : node.inputs) {
                const size_t obj_ofs = buf.arr_append_obj(in_arr);
                buf.set_str(obj_ofs, lite3cpp::HashedKey("id"), p.id);
                buf.set_str(obj_ofs, lite3cpp::HashedKey("label"), p.label);
                buf.set_str(obj_ofs, lite3cpp::HashedKey("dir"), "in");
                buf.set_str(obj_ofs, lite3cpp::HashedKey("dataType"), p.data_type);
            }
        }
        if (!node.outputs.empty()) {
            const size_t out_arr = buf.set_arr(0, lite3cpp::HashedKey("outputs"));
            for (const auto& p : node.outputs) {
                const size_t obj_ofs = buf.arr_append_obj(out_arr);
                buf.set_str(obj_ofs, lite3cpp::HashedKey("id"), p.id);
                buf.set_str(obj_ofs, lite3cpp::HashedKey("label"), p.label);
                buf.set_str(obj_ofs, lite3cpp::HashedKey("dir"), "out");
                buf.set_str(obj_ofs, lite3cpp::HashedKey("dataType"), p.data_type);
            }
        }
        if (!node.blocks.empty()) {
            const size_t blk_arr = buf.set_arr(0, lite3cpp::HashedKey("blocks"));
            for (const auto& blk : node.blocks) {
                const size_t obj_ofs = buf.arr_append_obj(blk_arr);
                buf.set_str(obj_ofs, lite3cpp::HashedKey("op"), blk.op);
                if (!blk.color.empty()) {
                    buf.set_str(obj_ofs, lite3cpp::HashedKey("color"), blk.color);
                }
                if (blk.depth > 0) {
                    buf.set_i64(obj_ofs, lite3cpp::HashedKey("depth"), blk.depth);
                }
                const size_t args_arr = buf.set_arr(obj_ofs, lite3cpp::HashedKey("args"));
                for (const auto& a : blk.args) {
                    buf.arr_append_str(args_arr, a);
                }
            }
        }
        for (const auto& [k, v] : node.props) {
            if (!k.empty()) {
                buf.set_str(0, lite3cpp::HashedKey(k.c_str()), v);
            }
        }

        morphekvg::GraphCdcEvent ev;
        ev.op = morphekvg::GraphCdcOp::NODE_PUT;
        ev.hlc = next_hlc();
        ev.node_id = node.node_id;
        ev.key = node.id;
        ev.payload = buf.move_to_string();
        cdc_bus_->publish(std::move(ev));
    }

    void publish_cdc_node_del(uint64_t node_id, std::string_view id) override {
        if (!is_cdc_enabled()) return;
        lite3cpp::Buffer buf(256);
        buf.init_object();
        buf.set_str(0, lite3cpp::HashedKey("id"), id);

        morphekvg::GraphCdcEvent ev;
        ev.op = morphekvg::GraphCdcOp::NODE_DEL;
        ev.hlc = next_hlc();
        ev.node_id = node_id;
        ev.key = std::string(id);
        ev.payload = buf.move_to_string();
        cdc_bus_->publish(std::move(ev));
    }

    void publish_cdc_edge(const WorkspaceCdcEdge& edge) override {
        if (!is_cdc_enabled()) return;
        lite3cpp::Buffer buf(512);
        buf.init_object();
        buf.set_str(0, lite3cpp::HashedKey("id"), edge.id);
        buf.set_str(0, lite3cpp::HashedKey("source"), edge.source);
        buf.set_str(0, lite3cpp::HashedKey("target"), edge.target);
        buf.set_str(0, lite3cpp::HashedKey("label"), edge.label);
        if (!edge.kind.empty()) {
            buf.set_str(0, lite3cpp::HashedKey("kind"), edge.kind);
        }

        morphekvg::GraphCdcEvent ev;
        ev.op = morphekvg::GraphCdcOp::EDGE_PUT;
        ev.hlc = next_hlc();
        ev.src_id = edge.src_id;
        ev.dst_id = edge.dst_id;
        ev.label = edge.label;
        ev.weight = 1.0;
        ev.payload = buf.move_to_string();
        cdc_bus_->publish(std::move(ev));
    }

    void publish_cdc_kv(std::string_view key, std::string_view json_payload) override {
        if (!is_cdc_enabled()) return;
        morphekvg::GraphCdcEvent ev;
        ev.op = morphekvg::GraphCdcOp::KV_PUT;
        ev.hlc = next_hlc();
        ev.key = std::string(key);
        try {
            morphe::Buffer buf = morphe::json::from_json_string(json_payload);
            ev.payload = buf.move_to_string();
        } catch (...) {
            ev.payload = std::string(json_payload);
        }
        cdc_bus_->publish(std::move(ev));
    }

    void flush() override {
        if (engine_) {
            engine_->flush();
        }
    }

private:
    morphekvg::HLCTimestamp next_hlc() noexcept {
        const uint64_t now_ms = static_cast<uint64_t>(
            std::chrono::duration_cast<std::chrono::milliseconds>(
                std::chrono::system_clock::now().time_since_epoch())
                .count());
        const uint16_t logical = hlc_logical_.fetch_add(1, std::memory_order_relaxed);
        return morphekvg::HLCTimestamp{now_ms, logical, /*node_id=*/1};
    }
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

    std::unique_ptr<morphekvg::Engine> engine_;
    std::unique_ptr<morphekvg::CdcBus> cdc_bus_;
    std::atomic<uint16_t> hlc_logical_{0};
};

}  // namespace

WorkspaceStoreOpenResult make_l3kvg_workspace_store(const std::filesystem::path& db_dir,
                                                    std::string_view cdc_pub_endpoint) {
    WorkspaceStoreOpenResult res;
    try {
        std::error_code ec;
        std::filesystem::create_directories(db_dir, ec);
        if (ec) {
            res.error = "Failed to create morphekvg store directory '" + db_dir.string() +
                        "': " + ec.message();
            return res;
        }

        morphekvg::Settings settings;
        settings.prefix_scan_limit = kScanLimit;
        settings.fallback_to_full_scan_on_index_miss = true;

        auto engine = std::make_unique<morphekvg::Engine>(
            db_dir.string(), /*node_id=*/1, /*ring=*/nullptr, /*thread_pool_size=*/2, settings);

        std::string resolved_cdc_ep(cdc_pub_endpoint);
        if (resolved_cdc_ep.empty()) {
            if (const char* env_ep = std::getenv("TELOS_CDC_PUB_ENDPOINT");
                env_ep != nullptr && env_ep[0] != '\0') {
                resolved_cdc_ep = env_ep;
            }
        }
        std::unique_ptr<morphekvg::CdcBus> cdc_bus;
        if (!resolved_cdc_ep.empty()) {
            auto bus = std::make_unique<morphekvg::CdcBus>();
            if (bus->start(resolved_cdc_ep)) {
                cdc_bus = std::move(bus);
            } else {
                std::cerr << "[TelosWorkspace] Warning: failed to start CDC bus on '"
                          << resolved_cdc_ep << "'; continuing without live CDC\n";
            }
        }

        res.store =
            std::make_unique<MorpheKVGWorkspaceStore>(std::move(engine), std::move(cdc_bus));
        res.ok = true;
    } catch (const std::exception& e) {
        res.error = std::string("Failed to initialize morphekvg::Engine at '") + db_dir.string() +
                    "': " + e.what();
    } catch (...) {
        res.error = "Unknown error initializing morphekvg::Engine at '" + db_dir.string() + "'";
    }
    return res;
}

#else

namespace {

// Stage-0 cold-bootstrap in-memory store used when TELOS_ENABLE_MORPHEKVG=OFF so
// `telos ws build` can compile project_morphe / project_morphekv / project_morphekvg
// from scratch before Stage-1 links persistent MorpheKVG into `telos`.
class BootstrapMemoryWorkspaceStore final : public IWorkspaceStore {
public:
    std::string backend_name() const override { return "memory-bootstrap"; }

    std::optional<StoredWorkspaceMeta> load_meta() const override { return meta_; }
    void save_meta(const StoredWorkspaceMeta& meta) override { meta_ = meta; }

    std::optional<StoredModuleRecord> load_module(std::string_view module_name) const override {
        auto it = modules_.find(std::string(module_name));
        if (it == modules_.end()) return std::nullopt;
        return it->second;
    }

    std::vector<StoredModuleRecord> list_modules() const override {
        std::vector<StoredModuleRecord> out;
        out.reserve(modules_.size());
        for (const auto& [_, rec] : modules_) {
            out.push_back(rec);
        }
        return out;
    }

    void save_module(const StoredModuleRecord& rec) override { modules_[rec.module_name] = rec; }
    void remove_module(std::string_view module_name) override {
        modules_.erase(std::string(module_name));
    }

    std::vector<StoredSymbolRecord> list_symbols() const override {
        std::vector<StoredSymbolRecord> out;
        for (const auto& [_, syms] : symbols_by_module_) {
            out.insert(out.end(), syms.begin(), syms.end());
        }
        return out;
    }

    void replace_module_symbols(std::string_view module_name,
                                const std::vector<StoredSymbolRecord>& symbols) override {
        symbols_by_module_[std::string(module_name)] = symbols;
    }

    void remove_module_symbols(std::string_view module_name) override {
        symbols_by_module_.erase(std::string(module_name));
    }

    std::optional<FnProofCacheEntry> lookup(std::string_view key) const override {
        auto it = proofs_.find(std::string(key));
        if (it == proofs_.end()) return std::nullopt;
        return it->second;
    }

    void store(std::string_view key, const FnProofCacheEntry& entry) override {
        proofs_[std::string(key)] = entry;
    }

    size_t count_proof_entries() const override { return proofs_.size(); }

    std::optional<StoredObjCacheRecord> load_obj_cache(
        std::string_view module_name) const override {
        auto it = objs_.find(std::string(module_name));
        if (it == objs_.end()) return std::nullopt;
        return it->second;
    }

    void save_obj_cache(const StoredObjCacheRecord& rec) override { objs_[rec.module_name] = rec; }
    void remove_obj_cache(std::string_view module_name) override {
        objs_.erase(std::string(module_name));
    }
    size_t count_obj_entries() const override { return objs_.size(); }

    void replace_graph(const std::vector<StoredGraphNode>& nodes,
                       const std::vector<StoredGraphEdge>& edges) override {
        node_count_ = nodes.size();
        edge_count_ = edges.size();
    }

    size_t graph_node_count() const override { return node_count_; }
    size_t graph_edge_count() const override { return edge_count_; }

    void flush() override {}

private:
    std::optional<StoredWorkspaceMeta> meta_;
    std::unordered_map<std::string, StoredModuleRecord> modules_;
    std::unordered_map<std::string, std::vector<StoredSymbolRecord>> symbols_by_module_;
    std::unordered_map<std::string, FnProofCacheEntry> proofs_;
    std::unordered_map<std::string, StoredObjCacheRecord> objs_;
    size_t node_count_ = 0;
    size_t edge_count_ = 0;
};

}  // namespace

WorkspaceStoreOpenResult make_l3kvg_workspace_store(const std::filesystem::path& db_dir,
                                                    std::string_view cdc_pub_endpoint) {
    (void)cdc_pub_endpoint;
    WorkspaceStoreOpenResult res;
    std::error_code ec;
    std::filesystem::create_directories(db_dir, ec);
    res.store = std::make_unique<BootstrapMemoryWorkspaceStore>();
    res.ok = true;
    return res;
}

#endif

}  // namespace telos
