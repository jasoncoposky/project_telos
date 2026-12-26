#include "telos/codec.hpp"
#include "telos/ir.hpp"
#include "telos/module_index.hpp"
#include "telos/refactor.hpp"
#include "telos/verifier.hpp"
#include "telos/workspace.hpp"

#include <nlohmann/json.hpp>

#include <algorithm>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <string_view>
#include <unistd.h>
#include <vector>

namespace {

int g_passed = 0;
int g_failed = 0;

void check(bool cond, std::string_view expr, const char* file, int line) {
    if (cond) {
        ++g_passed;
    } else {
        ++g_failed;
        std::cerr << "[FAIL] " << file << ":" << line << ": " << expr << "\n";
    }
}

#define CHECK(expr) check(static_cast<bool>(expr), #expr, __FILE__, __LINE__)

struct TempDir {
    std::filesystem::path path;

    explicit TempDir(std::string_view tag) {
        const auto now = std::chrono::steady_clock::now().time_since_epoch().count();
        path = std::filesystem::temp_directory_path() /
               ("telos_ws_test_" + std::string(tag) + "_" + std::to_string(::getpid()) + "_" +
                std::to_string(now));
        std::filesystem::create_directories(path);
    }

    ~TempDir() {
        std::error_code ec;
        std::filesystem::remove_all(path, ec);
    }
};

std::string read_file_text(const std::filesystem::path& p) {
    std::ifstream ifs(p, std::ios::binary);
    std::ostringstream oss;
    oss << ifs.rdbuf();
    return oss.str();
}

bool contains_str(const std::vector<std::string>& v, std::string_view s) {
    return std::find(v.begin(), v.end(), s) != v.end();
}

bool has_diag_code(const std::vector<dendron::synth::RepairDiagnostic>& diags,
                   std::string_view code) {
    return std::any_of(diags.begin(), diags.end(),
                       [&](const auto& d) { return d.code == code; });
}

void dump_diags(const std::vector<dendron::synth::RepairDiagnostic>& diags,
                std::string_view label) {
    for (const auto& d : diags) {
        std::cerr << "  [" << label << "] " << d.code << " @ " << d.json_path << ": " << d.message
                  << "\n";
    }
}

telos::TelosVerifyOptions strict_vc_opts() {
    telos::TelosVerifyOptions opts;
    opts.verify_contracts = true;
    opts.strict_overflow_checks = true;
    opts.strict_tautological_ensures = true;
    opts.strict_dead_code = true;
    opts.strict_concurrency = true;
    return opts;
}

telos::TelosModule make_core_module(int32_t add_const = 1, int32_t req_min = 0) {
    using namespace telos;
    TelosModule m;
    m.ir_version = 5;
    m.module_name = "core";

    FuncDecl fn;
    fn.id = "fn:inc_pos";
    fn.name = "inc_pos";
    fn.visibility = Visibility::Public;
    fn.visibility_explicit = true;
    fn.params = {{"x", TelosType::make_primitive(TypeKind::I32)}};
    fn.ret_type = TelosType::make_primitive(TypeKind::I32);
    fn.effects = EffectBits::Pure;
    // requires: x > req_min && x < 100000
    fn.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(req_min)));
    fn.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(100000)));
    // ensures: result > 0
    fn.ensures_exprs.push_back(Expr::make_binary(
        BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(0)));
    fn.body.push_back(Stmt{Stmt::Return{
        Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(add_const))}});
    m.functions.push_back(std::move(fn));
    return m;
}

telos::TelosModule make_app_module() {
    using namespace telos;
    TelosModule m;
    m.ir_version = 5;
    m.module_name = "app";
    m.imports.push_back(ImportDecl{"core", "core", {}});

    FuncDecl fn;
    fn.id = "fn:run_step";
    fn.name = "run_step";
    fn.export_c = true;
    fn.visibility = Visibility::Public;
    fn.visibility_explicit = true;
    fn.params = {{"n", TelosType::make_primitive(TypeKind::I32)}};
    fn.ret_type = TelosType::make_primitive(TypeKind::I32);
    fn.effects = EffectBits::Pure;
    // requires: n >= 0 && n < 1000
    fn.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::Gte, Expr::make_var("n"), Expr::make_i32(0)));
    fn.requires_exprs.push_back(Expr::make_binary(
        BinaryOp::Lt, Expr::make_var("n"), Expr::make_i32(1000)));
    // ensures: result > 0
    fn.ensures_exprs.push_back(Expr::make_binary(
        BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(0)));

    fn.body.push_back(Stmt{Stmt::Let{
        "pos",
        TelosType::make_primitive(TypeKind::I32),
        Expr::make_binary(BinaryOp::Add, Expr::make_var("n"), Expr::make_i32(1))}});
    fn.body.push_back(Stmt{Stmt::Return{
        Expr::make_call("core::fn:inc_pos", {Expr::make_var("pos")})}});
    m.functions.push_back(std::move(fn));
    return m;
}

// ============================================================================
// Scenario 1: init creates manifest, .gitignore .telos_ws/, and .telos_ws/l3kvg/
// ============================================================================
void test_init_and_gitignore() {
    TempDir tmp("init");
    auto init_res = telos::TelosWorkspace::init(tmp.path, "demo_ws", "sexpr");
    CHECK(init_res.ok);
    CHECK(init_res.workspace != nullptr);

    CHECK(std::filesystem::is_regular_file(tmp.path / "telos.workspace.json"));
    CHECK(std::filesystem::is_regular_file(tmp.path / ".gitignore"));
    CHECK(std::filesystem::is_directory(tmp.path / ".telos_ws" / "l3kvg"));

    const std::string gitignore_1 = read_file_text(tmp.path / ".gitignore");
    CHECK(gitignore_1.find(".telos_ws/") != std::string::npos);

    // Idempotent ensure_gitignore_entry
    auto gi2 = telos::ensure_gitignore_entry(tmp.path, ".telos_ws/");
    CHECK(gi2.ok);
    CHECK(read_file_text(tmp.path / ".gitignore") == gitignore_1);

    // Upward find_workspace_root
    const auto nested = tmp.path / "a" / "b" / "c";
    std::filesystem::create_directories(nested);
    auto found = telos::find_workspace_root(nested);
    CHECK(found.has_value());
    CHECK(std::filesystem::weakly_canonical(*found) == std::filesystem::weakly_canonical(tmp.path));

    // Status checks
    auto st = init_res.workspace->status();
    CHECK(st.workspace_name == "demo_ws");
    CHECK(st.default_format == "sexpr");
    CHECK(st.epoch == 0);
    CHECK(st.store_backend == "morphekvg");

    // Re-init on existing workspace fails closed
    auto dup_init = telos::TelosWorkspace::init(tmp.path, "other", "sexpr");
    CHECK(!dup_init.ok);
}

// ============================================================================
// Scenario 2 & 3: Multi-module atomic patch + close & reopen persistence (100% cache hit!)
// ============================================================================
void test_patch_commit_and_reopen_persistence() {
    TempDir tmp("persist");
    size_t persisted_nodes = 0;
    size_t persisted_edges = 0;
    size_t persisted_symbol_count = 0;
    std::vector<telos::StoredSymbolRecord> persisted_symbols;
    {
        auto init_res = telos::TelosWorkspace::init(tmp.path, "persist_ws", "sexpr");
        CHECK(init_res.ok && init_res.workspace != nullptr);
        auto& ws = *init_res.workspace;

        telos::WorkspacePatch patch;
        patch.add_modules.push_back(make_app_module());
        patch.add_modules.push_back(make_core_module());

        auto pres = ws.apply_and_verify_patch(patch, strict_vc_opts(), /*dry_run=*/false);
        if (!pres.ok) dump_diags(pres.diagnostics, "persist_add");
        CHECK(pres.ok);
        CHECK(pres.committed);
        CHECK(!pres.dry_run);
        CHECK(pres.verified.has_value());
        CHECK(pres.proof_cache_misses >= 2);
        CHECK(pres.proof_cache_hits == 0);

        // Verify canonical S-expr files on disk
        const auto core_path = tmp.path / "modules" / "core.telos";
        const auto app_path = tmp.path / "modules" / "app.telos";
        CHECK(std::filesystem::is_regular_file(core_path));
        CHECK(std::filesystem::is_regular_file(app_path));

        auto dec_core = telos::decode_sexpr(read_file_text(core_path));
        auto dec_app = telos::decode_sexpr(read_file_text(app_path));
        CHECK(dec_core.ok && dec_core.value.module_name == "core");
        CHECK(dec_app.ok && dec_app.value.module_name == "app");

        auto st = ws.status();
        CHECK(st.epoch == 1);
        CHECK(st.store_backend == "morphekvg");
        CHECK(st.topological_order.size() == 2);
        CHECK(st.topological_order[0] == "core");
        CHECK(st.topological_order[1] == "app");
        CHECK(st.proof_cache_entries >= 2);
        CHECK(st.symbol_count >= 2);
        CHECK(st.graph_nodes > 0);
        CHECK(st.graph_edges > 0);
        persisted_nodes = st.graph_nodes;
        persisted_edges = st.graph_edges;
        persisted_symbol_count = st.symbol_count;
        persisted_symbols = ws.stored_symbols();
        CHECK(persisted_symbols.size() == persisted_symbol_count);
    }

    // Close & reopen the exact same workspace directory -> 100% Z3 proof cache hits!
    {
        auto open_res = telos::TelosWorkspace::open(tmp.path);
        CHECK(open_res.ok && open_res.workspace != nullptr);
        auto& ws = *open_res.workspace;

        auto st_before = ws.status();
        CHECK(st_before.epoch == 1);
        CHECK(st_before.store_backend == "morphekvg");
        CHECK(st_before.proof_cache_entries >= 2);
        CHECK(st_before.symbol_count == persisted_symbol_count);
        CHECK(ws.stored_symbols() == persisted_symbols);
        CHECK(st_before.graph_nodes == persisted_nodes);
        CHECK(st_before.graph_edges == persisted_edges);

        auto vres = ws.verify(strict_vc_opts());
        if (!vres.ok) dump_diags(vres.diagnostics, "reopen_verify");
        CHECK(vres.ok);
        CHECK(vres.verified.has_value());
        CHECK(vres.proof_cache_hits >= 2);
        CHECK(vres.proof_cache_misses == 0);

        // Changing verify options MUST fail-closed and miss cache
        auto alt_opts = strict_vc_opts();
        alt_opts.strict_overflow_checks = false;
        auto vres_alt = ws.verify(alt_opts);
        CHECK(vres_alt.ok);
        CHECK(vres_alt.proof_cache_misses >= 2);
        CHECK(vres_alt.proof_cache_hits == 0);
    }
}

// ============================================================================
// Scenario 4: Cold-start Git rebuild after deleting .telos_ws/
// ============================================================================
void test_cold_start_git_rebuild() {
    TempDir tmp("cold_rebuild");
    std::string core_iface_before;
    std::string app_iface_before;
    size_t nodes_before = 0;
    size_t edges_before = 0;
    std::vector<telos::StoredSymbolRecord> syms_before;

    {
        auto init_res = telos::TelosWorkspace::init(tmp.path, "rebuild_ws", "sexpr");
        CHECK(init_res.ok);
        telos::WorkspacePatch patch;
        patch.add_modules = {make_core_module(), make_app_module()};
        auto pres = init_res.workspace->apply_and_verify_patch(patch, strict_vc_opts());
        CHECK(pres.ok && pres.committed);
        auto st = init_res.workspace->status();
        core_iface_before = st.module_interface_hashes.at("core");
        app_iface_before = st.module_interface_hashes.at("app");
        nodes_before = st.graph_nodes;
        edges_before = st.graph_edges;
        syms_before = init_res.workspace->stored_symbols();
        CHECK(!core_iface_before.empty());
        CHECK(!app_iface_before.empty());
        CHECK(nodes_before > 0);
        CHECK(edges_before > 0);
        CHECK(syms_before.size() >= 2);
    }

    // Completely wipe .telos_ws/ (simulating fresh git clone!)
    std::filesystem::remove_all(tmp.path / ".telos_ws");
    CHECK(!std::filesystem::exists(tmp.path / ".telos_ws"));

    auto open_res = telos::TelosWorkspace::open(tmp.path);
    CHECK(open_res.ok && open_res.workspace != nullptr);
    auto& ws = *open_res.workspace;

    // BEFORE calling verify(), open()+sync() must already have hydrated graph nodes, edges & sym:*!
    {
        auto st = ws.status();
        CHECK(std::filesystem::is_directory(tmp.path / ".telos_ws" / "l3kvg"));
        CHECK(st.store_backend == "morphekvg");
        CHECK(st.module_interface_hashes.at("core") == core_iface_before);
        CHECK(st.module_interface_hashes.at("app") == app_iface_before);
        CHECK(st.topological_order.size() == 2);
        CHECK(st.topological_order[0] == "core");
        CHECK(st.topological_order[1] == "app");
        CHECK(st.graph_nodes == nodes_before);
        CHECK(st.graph_edges == edges_before);
        CHECK(st.symbol_count == syms_before.size());
        CHECK(ws.stored_symbols() == syms_before);
    }

    // Explicit force_rebuild re-parses all modules and re-hydrates identical graph/symbols before verify()
    {
        auto force_res = ws.sync(/*force_rebuild=*/true);
        CHECK(force_res.ok);
        CHECK(force_res.rebuilt_store);
        CHECK(contains_str(force_res.synced_modules, "core"));
        CHECK(contains_str(force_res.synced_modules, "app"));
        auto st = ws.status();
        CHECK(st.graph_nodes == nodes_before);
        CHECK(st.graph_edges == edges_before);
        CHECK(st.symbol_count == syms_before.size());
        CHECK(ws.stored_symbols() == syms_before);
    }

    auto vres = ws.verify(strict_vc_opts());
    if (!vres.ok) dump_diags(vres.diagnostics, "cold_rebuild_verify");
    CHECK(vres.ok);
    CHECK(vres.proof_cache_misses >= 2);

    // Second verify is now 100% cache hit
    auto vres2 = ws.verify(strict_vc_opts());
    CHECK(vres2.ok);
    CHECK(vres2.proof_cache_hits >= 2);
    CHECK(vres2.proof_cache_misses == 0);

    // Out-of-band external Git edit on disk is automatically picked up by verify()
    {
        auto edited_core = make_core_module(3, 0);
        CHECK(telos::write_file_atomic(tmp.path / "modules" / "core.telos",
                                       telos::encode_sexpr(edited_core) + "\n")
                  .ok);
        auto vres_ext = ws.verify(strict_vc_opts());
        CHECK(vres_ext.ok);
        CHECK(contains_str(vres_ext.dirty_modules, "core"));
        CHECK(!contains_str(vres_ext.dirty_modules, "app"));
        CHECK(vres_ext.proof_cache_hits >= 1);
        CHECK(vres_ext.proof_cache_misses == 1);
    }

    // Remove app module atomically and verify file + l3kvg graph shrink cleanly
    {
        const size_t nodes_before = ws.status().graph_nodes;
        telos::WorkspacePatch rem_patch;
        rem_patch.remove_modules.push_back("app");
        auto rem_res = ws.apply_and_verify_patch(rem_patch, strict_vc_opts());
        CHECK(rem_res.ok && rem_res.committed);
        CHECK(!std::filesystem::exists(tmp.path / "modules" / "app.telos"));
        CHECK(ws.status().topological_order.size() == 1);
        CHECK(ws.status().topological_order[0] == "core");
        CHECK(ws.status().graph_nodes < nodes_before);
    }
}

// ============================================================================
// Scenario 5: Body-only edit keeps downstream cache warm vs. interface edit invalidates
// ============================================================================
void test_body_edit_vs_interface_edit_invalidation() {
    TempDir tmp("iface_inval");
    auto init_res = telos::TelosWorkspace::init(tmp.path, "inval_ws", "sexpr");
    CHECK(init_res.ok);
    auto& ws = *init_res.workspace;

    {
        telos::WorkspacePatch init_patch;
        init_patch.add_modules = {make_core_module(1, 0), make_app_module()};
        auto pres = ws.apply_and_verify_patch(init_patch, strict_vc_opts());
        CHECK(pres.ok && pres.committed);
    }

    const std::string core_iface_v1 = ws.status().module_interface_hashes.at("core");

    // 5a: Body-only edit to core::fn:inc_pos (x + 1 -> x + 2), Public signature/contracts unchanged
    {
        telos::WorkspacePatch body_patch;
        telos::TelosPatch cp;
        cp.upsert_functions.push_back(make_core_module(2, 0).functions[0]);
        body_patch.module_patches.emplace("core", std::move(cp));

        auto pres = ws.apply_and_verify_patch(body_patch, strict_vc_opts());
        if (!pres.ok) dump_diags(pres.diagnostics, "body_only_edit");
        CHECK(pres.ok && pres.committed);
        CHECK(ws.status().module_interface_hashes.at("core") == core_iface_v1);
        CHECK(contains_str(pres.blast_radius.dirty_modules, "core"));
        CHECK(!contains_str(pres.blast_radius.dirty_modules, "app"));
        // app::fn:run_step MUST remain a Z3 proof cache hit, while core::fn:inc_pos misses!
        CHECK(pres.proof_cache_hits >= 1);
        CHECK(pres.proof_cache_misses == 1);
    }

    const std::string core_disk_before = read_file_text(tmp.path / "modules" / "core.telos");
    const uint64_t epoch_before = ws.status().epoch;

    // 5b: Tighten core's Public requires (x > 0 -> x > 100): changes interface_sha256,
    // invalidates app's Z3 proof cache, and rejects broken call in app with full rollback!
    {
        telos::WorkspacePatch iface_patch;
        telos::TelosPatch cp;
        cp.upsert_functions.push_back(make_core_module(2, 100).functions[0]);
        iface_patch.module_patches.emplace("core", std::move(cp));

        auto pres = ws.apply_and_verify_patch(iface_patch, strict_vc_opts());
        CHECK(!pres.ok);
        CHECK(!pres.committed);
        CHECK(contains_str(pres.blast_radius.dirty_modules, "core"));
        CHECK(contains_str(pres.blast_radius.dirty_modules, "app"));
        CHECK(pres.proof_cache_hits == 0);
        CHECK(pres.proof_cache_misses >= 2);
        CHECK(has_diag_code(pres.diagnostics, "PreconditionNotMet"));

        // Zero-damage rollback verified
        CHECK(ws.status().epoch == epoch_before);
        CHECK(read_file_text(tmp.path / "modules" / "core.telos") == core_disk_before);
    }
}

// ============================================================================
// Scenario 6: Zero-damage transactional rollback (type error, Z3 error, AB/BA DeadlockCycle, dry_run)
// ============================================================================
void test_transactional_rollback() {
    using namespace telos;
    TempDir tmp("rollback");
    auto init_res = TelosWorkspace::init(tmp.path, "rollback_ws", "sexpr");
    CHECK(init_res.ok);
    auto& ws = *init_res.workspace;

    {
        WorkspacePatch p;
        p.add_modules = {make_core_module(), make_app_module()};
        auto res = ws.apply_and_verify_patch(p, strict_vc_opts());
        CHECK(res.ok && res.committed);
    }

    const std::string manifest_before = read_file_text(tmp.path / "telos.workspace.json");
    const std::string core_before = read_file_text(tmp.path / "modules" / "core.telos");
    const std::string app_before = read_file_text(tmp.path / "modules" / "app.telos");
    const uint64_t epoch_before = ws.status().epoch;

    auto assert_unchanged = [&]() {
        CHECK(ws.status().epoch == epoch_before);
        CHECK(read_file_text(tmp.path / "telos.workspace.json") == manifest_before);
        CHECK(read_file_text(tmp.path / "modules" / "core.telos") == core_before);
        CHECK(read_file_text(tmp.path / "modules" / "app.telos") == app_before);
    };

    // 6a: Type error
    {
        FuncDecl bad_fn = make_core_module().functions[0];
        bad_fn.body = {Stmt{Stmt::Return{Expr::make_bool(true)}}};  // bool instead of i32
        WorkspacePatch p;
        p.module_patches["core"].upsert_functions.push_back(std::move(bad_fn));
        auto res = ws.apply_and_verify_patch(p, strict_vc_opts());
        CHECK(!res.ok);
        CHECK(!res.committed);
        CHECK(!res.diagnostics.empty());
        CHECK(contains_str(res.blast_radius.modified_modules, "core"));
        assert_unchanged();
    }

    // 6b: Z3 postcondition violation
    {
        FuncDecl bad_vc = make_core_module().functions[0];
        bad_vc.body = {Stmt{Stmt::Return{Expr::make_i32(-5)}}};  // violates ensures result > 0
        WorkspacePatch p;
        p.module_patches["core"].upsert_functions.push_back(std::move(bad_vc));
        auto res = ws.apply_and_verify_patch(p, strict_vc_opts());
        CHECK(!res.ok);
        CHECK(!res.committed);
        CHECK(has_diag_code(res.diagnostics, "PostconditionNotMet"));
        CHECK(res.blast_radius.forward_slice_nodes > 0 || res.blast_radius.backward_slice_nodes > 0);
        CHECK(!res.blast_radius.affected_symbol_ids.empty());
        assert_unchanged();
    }

    // 6c: Cross-module AB/BA DeadlockCycle
    {
        TelosModule locks;
        locks.ir_version = 5;
        locks.module_name = "locks";
        GlobalDecl ga;
        ga.id = "g:mtx_a";
        ga.name = "mtx_a";
        ga.visibility = Visibility::Public;
        ga.type = TelosType::make_mutex(TelosType::make_primitive(TypeKind::I64));
        ga.init = Expr::make_i64(0);
        GlobalDecl gb;
        gb.id = "g:mtx_b";
        gb.name = "mtx_b";
        gb.visibility = Visibility::Public;
        gb.type = TelosType::make_mutex(TelosType::make_primitive(TypeKind::I64));
        gb.init = Expr::make_i64(0);
        locks.globals = {std::move(ga), std::move(gb)};

        auto make_worker = [](std::string mod_name, std::string fn_name,
                              std::string first_mtx, std::string second_mtx) {
            TelosModule w;
            w.ir_version = 5;
            w.module_name = std::move(mod_name);
            w.imports.push_back(ImportDecl{"locks", "locks", {}});
            FuncDecl f;
            f.id = "fn:" + fn_name;
            f.name = std::move(fn_name);
            f.visibility = Visibility::Public;
            f.visibility_explicit = true;
            f.ret_type = TelosType::make_primitive(TypeKind::I64);
            f.effects = EffectBits::Lock | EffectBits::ReadMem | EffectBits::WriteMem;

            std::vector<Stmt> inner_body;
            inner_body.push_back(Stmt{Stmt::DerefAssign{
                "gb", Expr::make_binary(BinaryOp::Add, Expr::make_deref(Expr::make_var("gb")),
                                        Expr::make_i64(1))}});
            std::vector<Stmt> outer_body;
            outer_body.push_back(Stmt::make_with_lock(
                Expr::make_var(std::move(second_mtx)), "gb", std::move(inner_body)));
            f.body.push_back(Stmt::make_with_lock(
                Expr::make_var(std::move(first_mtx)), "ga", std::move(outer_body)));
            f.body.push_back(Stmt{Stmt::Return{Expr::make_i64(0)}});
            w.functions.push_back(std::move(f));
            return w;
        };

        WorkspacePatch deadlock_patch;
        deadlock_patch.add_modules.push_back(std::move(locks));
        deadlock_patch.add_modules.push_back(
            make_worker("worker_ab", "work_ab", "locks::mtx_a", "locks::mtx_b"));
        deadlock_patch.add_modules.push_back(
            make_worker("worker_ba", "work_ba", "locks::mtx_b", "locks::mtx_a"));

        auto res = ws.apply_and_verify_patch(deadlock_patch, strict_vc_opts());
        CHECK(!res.ok);
        CHECK(!res.committed);
        CHECK(std::any_of(res.diagnostics.begin(), res.diagnostics.end(), [](const auto& d) {
            return d.code == "ConcurrencyViolation" && d.actual == "DeadlockCycle";
        }));
        CHECK(!std::filesystem::exists(tmp.path / "modules" / "locks.telos"));
        assert_unchanged();
    }

    // 6d: Valid dry_run leaves files & epoch completely untouched
    {
        WorkspacePatch dry_patch;
        dry_patch.module_patches["core"].upsert_functions.push_back(make_core_module(3, 0).functions[0]);
        auto res = ws.apply_and_verify_patch(dry_patch, strict_vc_opts(), /*dry_run=*/true);
        CHECK(res.ok);
        CHECK(!res.committed);
        CHECK(res.dry_run);
        assert_unchanged();
    }
}

// ============================================================================
// Scenario 7a: Transactional run_refactor across all 6 operations
// ============================================================================
void test_transactional_run_refactor_all_6_ops() {
    using namespace telos;
    TempDir tmp("refactor");
    auto init_res = TelosWorkspace::init(tmp.path, "ref_ws", "sexpr");
    CHECK(init_res.ok);
    auto& ws = *init_res.workspace;

    TelosVerifyOptions opts;
    opts.strict_dead_code = false;
    opts.strict_overflow_checks = false;
    opts.strict_tautological_ensures = false;

    // Seed 2 modules: mod_a (with Public helper + unused private dead_fn + extractable fn) and mod_b (imports mod_a)
    TelosModule mod_a;
    mod_a.ir_version = 5;
    mod_a.module_name = "mod_a";

    // Public helper to rename & move
    {
        FuncDecl f;
        f.id = "fn:helper";
        f.name = "helper";
        f.visibility = Visibility::Public;
        f.visibility_explicit = true;
        f.params = {{"x", TelosType::make_primitive(TypeKind::I32)}};
        f.ret_type = TelosType::make_primitive(TypeKind::I32);
        f.effects = EffectBits::Pure;
        f.body = {Stmt{Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(10))}}};
        mod_a.functions.push_back(std::move(f));
    }
    // Extractable function
    {
        FuncDecl f;
        f.id = "fn:compute";
        f.name = "compute";
        f.export_c = true;
        f.visibility = Visibility::Public;
        f.visibility_explicit = true;
        f.params = {{"a", TelosType::make_primitive(TypeKind::I32)},
                    {"b", TelosType::make_primitive(TypeKind::I32)}};
        f.ret_type = TelosType::make_primitive(TypeKind::I32);
        f.effects = EffectBits::Pure;
        f.body = {
            Stmt{Stmt::Let{"sum", TelosType::make_primitive(TypeKind::I32),
                           Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b"))}},
            Stmt{Stmt::Assign{"sum",
                              Expr::make_binary(BinaryOp::Mul, Expr::make_var("sum"), Expr::make_i32(2))}},
            Stmt{Stmt::Return{Expr::make_var("sum")}},
        };
        mod_a.functions.push_back(std::move(f));
    }
    // Unreferenced private dead function
    {
        FuncDecl dead;
        dead.id = "fn:dead_priv";
        dead.name = "dead_priv";
        dead.visibility = Visibility::Private;
        dead.visibility_explicit = true;
        dead.ret_type = TelosType::make_primitive(TypeKind::I32);
        dead.effects = EffectBits::Pure;
        dead.body = {Stmt{Stmt::Return{Expr::make_i32(0)}}};
        mod_a.functions.push_back(std::move(dead));
    }

    TelosModule mod_b;
    mod_b.ir_version = 5;
    mod_b.module_name = "mod_b";
    mod_b.imports.push_back(ImportDecl{"mod_a", "mod_a", {}});
    {
        FuncDecl caller;
        caller.id = "fn:entry";
        caller.name = "entry";
        caller.export_c = true;
        caller.visibility = Visibility::Public;
        caller.visibility_explicit = true;
        caller.params = {{"v", TelosType::make_primitive(TypeKind::I32)}};
        caller.ret_type = TelosType::make_primitive(TypeKind::I32);
        caller.effects = EffectBits::Pure;
        caller.body = {Stmt{Stmt::Return{
            Expr::make_call("mod_a::fn:helper", {Expr::make_var("v")})}}};
        mod_b.functions.push_back(std::move(caller));
    }

    {
        WorkspacePatch seed;
        seed.add_modules = {std::move(mod_a), std::move(mod_b)};
        auto pres = ws.apply_and_verify_patch(seed, opts);
        if (!pres.ok) dump_diags(pres.diagnostics, "ref_seed");
        CHECK(pres.ok && pres.committed);
    }

    // 1. RenameSymbol (dry_run then commit)
    {
        RenameSymbolRequest rr;
        rr.module_name = "mod_a";
        rr.symbol_id_or_name = "fn:helper";
        rr.new_id = "fn:add_ten";
        rr.new_name = "add_ten";
        const uint64_t ep = ws.status().epoch;

        auto dry = ws.run_refactor(RefactorRequest::make_rename(rr), opts, /*dry_run=*/true);
        if (!dry.ok) dump_diags(dry.diagnostics, "rename_dry");
        CHECK(dry.ok && !dry.committed && dry.dry_run);
        CHECK(ws.status().epoch == ep);

        auto commit = ws.run_refactor(RefactorRequest::make_rename(rr), opts, /*dry_run=*/false);
        if (!commit.ok) dump_diags(commit.diagnostics, "rename_commit");
        CHECK(commit.ok && commit.committed && !commit.dry_run);
        CHECK(ws.status().epoch == ep + 1);
    }

    // 2. MoveSymbol (move fn:add_ten from mod_a to mod_b)
    {
        MoveSymbolRequest mr;
        mr.from_module = "mod_a";
        mr.to_module = "mod_b";
        mr.symbol_id_or_name = "fn:add_ten";
        auto res = ws.run_refactor(RefactorRequest::make_move(mr), opts, /*dry_run=*/false);
        if (!res.ok) dump_diags(res.diagnostics, "move_commit");
        CHECK(res.ok && res.committed);
    }

    // 3. ExtractFunction (extract body[1..2] of mod_a::fn:compute -> fn:double_val)
    {
        ExtractFunctionRequest er;
        er.module_name = "mod_a";
        er.fn_id = "fn:compute";
        er.stmt_start = 1;
        er.stmt_end = 2;
        er.new_fn_id = "fn:double_val";
        er.new_fn_name = "double_val";
        auto res = ws.run_refactor(RefactorRequest::make_extract(er), opts, /*dry_run=*/false);
        if (!res.ok) dump_diags(res.diagnostics, "extract_commit");
        CHECK(res.ok && res.committed);
    }

    // 4. InlineFunction (inline fn:double_val back into fn:compute and remove unused)
    {
        InlineFunctionRequest ir;
        ir.module_name = "mod_a";
        ir.target_fn_id = "fn:double_val";
        ir.caller_fn_id = "fn:compute";
        ir.remove_if_unused = true;
        auto res = ws.run_refactor(RefactorRequest::make_inline(ir), opts, /*dry_run=*/false);
        if (!res.ok) dump_diags(res.diagnostics, "inline_commit");
        CHECK(res.ok && res.committed);
    }

    // 5. DeadCodeElim (prunes fn:dead_priv)
    {
        auto res = ws.run_refactor(RefactorRequest::make_dce({}), opts, /*dry_run=*/false);
        if (!res.ok) dump_diags(res.diagnostics, "dce_commit");
        CHECK(res.ok && res.committed);
        bool dead_still_exists = false;
        for (const auto& m : ws.modules()) {
            for (const auto& f : m.functions) {
                if (f.id == "fn:dead_priv") dead_still_exists = true;
            }
        }
        CHECK(!dead_still_exists);
    }

    // 6. ModRefCluster (add multi-concern module with 2 disjoint global+fn clusters)
    {
        TelosModule multi;
        multi.ir_version = 5;
        multi.module_name = "multi";

        auto add_cluster = [&](const std::string& tag) {
            GlobalDecl g;
            g.id = "g:" + tag;
            g.name = tag;
            g.visibility = Visibility::Private;
            g.type = TelosType::make_atomic(TelosType::make_primitive(TypeKind::I64));
            g.init = Expr::make_i64(0);
            multi.globals.push_back(std::move(g));

            for (int i = 1; i <= 2; ++i) {
                FuncDecl f;
                f.id = "fn:" + tag + "_" + std::to_string(i);
                f.name = tag + "_" + std::to_string(i);
                f.export_c = true;
                f.visibility = Visibility::Public;
                f.visibility_explicit = true;
                f.ret_type = TelosType::make_primitive(TypeKind::I64);
                f.effects = EffectBits::Lock | EffectBits::ReadMem | EffectBits::WriteMem;
                f.body.push_back(Stmt{Stmt::Return{
                    Expr::make_atomic_fetch_add(Expr::make_var(tag), Expr::make_i64(i))}});
                multi.functions.push_back(std::move(f));
            }
        };
        add_cluster("alpha");
        add_cluster("beta");

        WorkspacePatch p;
        p.add_modules.push_back(std::move(multi));
        auto pres = ws.apply_and_verify_patch(p, opts);
        if (!pres.ok) dump_diags(pres.diagnostics, "cluster_seed");
        CHECK(pres.ok && pres.committed);

        const uint64_t ep = ws.status().epoch;
        auto cres = ws.run_refactor(RefactorRequest::make_modref_cluster(2), opts, /*dry_run=*/false);
        if (!cres.ok) dump_diags(cres.diagnostics, "modref_cluster");
        CHECK(cres.ok);
        CHECK(!cres.committed);  // advisory non-mutating
        CHECK(ws.status().epoch == ep);
        CHECK(cres.clusters.size() >= 2);
    }
}

// ============================================================================
// Scenario 7b: .o Object cache lookup/record/invalidation + path-traversal rejection
// ============================================================================
void test_obj_cache_and_path_traversal() {
    TempDir tmp("obj_and_sec");
    {
        auto init_res = telos::TelosWorkspace::init(tmp.path, "obj_ws", "sexpr");
        CHECK(init_res.ok);
        auto& ws = *init_res.workspace;

        telos::WorkspacePatch p;
        p.add_modules = {make_core_module(), make_app_module()};
        auto pres = ws.apply_and_verify_patch(p, strict_vc_opts());
        CHECK(pres.ok && pres.committed);

        const std::string key1 = ws.compute_obj_cache_key("app", "O2", "generic", {"fn:run_step"}, {});
        const std::string key2 = ws.compute_obj_cache_key("app", "O3", "generic", {"fn:run_step"}, {});
        const std::string key3 = ws.compute_obj_cache_key("app", "O2", "generic", {}, {});
        CHECK(!key1.empty());
        CHECK(key1 != key2);
        CHECK(key1 != key3);

        // Miss before recording
        CHECK(!ws.lookup_cached_obj("app", key1).has_value());

        // Write dummy .o file and record
        const auto dummy_obj = tmp.path / "dummy.o";
        {
            std::ofstream ofs(dummy_obj, std::ios::binary);
            ofs << "FAKE_ELF_OBJECT_BYTES";
        }
        auto rec_res = ws.record_cached_obj("app", key1, "O2", "generic", dummy_obj);
        CHECK(rec_res.ok);
        CHECK(ws.status().obj_cache_entries == 1);

        auto hit = ws.lookup_cached_obj("app", key1);
        CHECK(hit.has_value());
        CHECK(std::filesystem::is_regular_file(*hit));
        CHECK(read_file_text(*hit) == "FAKE_ELF_OBJECT_BYTES");
    }

    // Reopen and verify .o cache hit persists in l3kvg
    {
        auto open_res = telos::TelosWorkspace::open(tmp.path);
        CHECK(open_res.ok && open_res.workspace != nullptr);
        auto& ws = *open_res.workspace;
        const std::string key1 = ws.compute_obj_cache_key("app", "O2", "generic", {"fn:run_step"}, {});
        auto hit = ws.lookup_cached_obj("app", key1);
        CHECK(hit.has_value());

        // Deleting cached .o file on disk MUST fail closed to cache miss
        std::filesystem::remove(*hit);
        CHECK(!ws.lookup_cached_obj("app", key1).has_value());

        // Re-record and verify module edit invalidates key
        const auto dummy_obj = tmp.path / "dummy2.o";
        {
            std::ofstream ofs(dummy_obj, std::ios::binary);
            ofs << "OBJ2";
        }
        CHECK(ws.record_cached_obj("core", ws.compute_obj_cache_key("core", "O2", "generic", {}, {}),
                                   "O2", "generic", dummy_obj)
                  .ok);
        telos::WorkspacePatch edit;
        edit.module_patches["core"].upsert_functions.push_back(make_core_module(5, 0).functions[0]);
        auto pres = ws.apply_and_verify_patch(edit, strict_vc_opts());
        CHECK(pres.ok && pres.committed);
        const std::string new_core_key = ws.compute_obj_cache_key("core", "O2", "generic", {}, {});
        CHECK(!ws.lookup_cached_obj("core", new_core_key).has_value());
    }

    // Path-traversal guard tests
    {
        TempDir sec_tmp("sec");
        telos::WorkspaceManifest bad_manifest;
        bad_manifest.workspace_name = "bad_ws";
        bad_manifest.modules.push_back({"evil", "../outside.telos"});
        CHECK(!telos::save_workspace_manifest_atomic(sec_tmp.path, bad_manifest).ok);

        // Write raw JSON with ../ path traversal directly and verify load rejects it
        const std::string raw_evil = R"({
            "schema_version": 1,
            "workspace_name": "evil_ws",
            "default_format": "sexpr",
            "modules": [{ "name": "evil", "path": "sub/../../outside.telos" }],
            "build": { "opt_level": "O2", "cpu": "generic", "artifact_kind": "exe" }
        })";
        CHECK(telos::write_file_atomic(sec_tmp.path / "telos.workspace.json", raw_evil).ok);
        auto loaded = telos::load_workspace_manifest(sec_tmp.path);
        CHECK(!loaded.ok);

        // Absolute path also rejected
        const std::string raw_abs = R"({
            "schema_version": 1,
            "workspace_name": "abs_ws",
            "default_format": "sexpr",
            "modules": [{ "name": "abs", "path": "/tmp/evil.telos" }],
            "build": { "opt_level": "O2", "cpu": "generic", "artifact_kind": "exe" }
        })";
        CHECK(telos::write_file_atomic(sec_tmp.path / "telos.workspace.json", raw_abs).ok);
        CHECK(!telos::load_workspace_manifest(sec_tmp.path).ok);

        // Patch with path traversal in add_module_paths rejected
        TempDir sec_ws("sec_patch");
        auto init_res = telos::TelosWorkspace::init(sec_ws.path, "sec_ws", "sexpr");
        CHECK(init_res.ok);
        telos::WorkspacePatch evil_patch;
        evil_patch.add_modules.push_back(make_core_module());
        evil_patch.add_module_paths["core"] = "../escape.telos";
        auto pres = init_res.workspace->apply_and_verify_patch(evil_patch, strict_vc_opts());
        CHECK(!pres.ok);
        CHECK(!pres.committed);
    }
}

// ============================================================================
// Scenario 8: Fail-closed partial sync() + apply_and_verify_patch() auto-sync
// ============================================================================
void test_sync_fail_closed_and_patch_autosync() {
    TempDir tmp("sync_atomic");
    auto init_res = telos::TelosWorkspace::init(tmp.path, "sync_ws", "sexpr");
    CHECK(init_res.ok && init_res.workspace != nullptr);
    auto& ws = *init_res.workspace;

    {
        telos::WorkspacePatch seed;
        seed.add_modules = {make_core_module(1, 0), make_app_module()};
        auto pres = ws.apply_and_verify_patch(seed, strict_vc_opts());
        CHECK(pres.ok && pres.committed);
    }

    const std::string orig_core_src = read_file_text(tmp.path / "modules" / "core.telos");
    const std::string orig_app_src = read_file_text(tmp.path / "modules" / "app.telos");
    const auto st_before = ws.status();
    const auto syms_before = ws.stored_symbols();

    // Edit core.telos validly on disk AND corrupt app.telos on disk:
    // sync() MUST fail closed and NEVER write the partial core update into l3kvg!
    const std::string ext_core_src = telos::encode_sexpr(make_core_module(7, 0)) + "\n";
    CHECK(telos::write_file_atomic(tmp.path / "modules" / "core.telos", ext_core_src).ok);
    CHECK(telos::write_file_atomic(tmp.path / "modules" / "app.telos", "(module broken ???").ok);

    auto bad_sync = ws.sync(/*force_rebuild=*/false);
    CHECK(!bad_sync.ok);
    CHECK(!bad_sync.diagnostics.empty());
    CHECK(ws.status().epoch == st_before.epoch);
    CHECK(ws.status().module_source_hashes.at("core") == st_before.module_source_hashes.at("core"));
    CHECK(ws.status().graph_nodes == st_before.graph_nodes);
    CHECK(ws.stored_symbols() == syms_before);

    // Also verify l3kvg itself was not partially mutated: restoring original files keeps cache 100% warm
    // without re-syncing core!
    CHECK(telos::write_file_atomic(tmp.path / "modules" / "core.telos", orig_core_src).ok);
    CHECK(telos::write_file_atomic(tmp.path / "modules" / "app.telos", orig_app_src).ok);
    auto clean_sync = ws.sync(/*force_rebuild=*/false);
    CHECK(clean_sync.ok);
    CHECK(clean_sync.synced_modules.empty());

    // Now write a valid external Git edit to core.telos (add_const = 7) and call apply_and_verify_patch
    // directly on app WITHOUT calling sync() first -> must auto-sync core first and preserve core's edit!
    CHECK(telos::write_file_atomic(tmp.path / "modules" / "core.telos", ext_core_src).ok);
    telos::TelosModule app_v2 = make_app_module();
    app_v2.functions[0].body[0] = telos::Stmt{telos::Stmt::Let{
        "pos",
        telos::TelosType::make_primitive(telos::TypeKind::I32),
        telos::Expr::make_binary(telos::BinaryOp::Add, telos::Expr::make_var("n"),
                                 telos::Expr::make_i32(2))}};
    telos::WorkspacePatch app_patch;
    app_patch.module_patches["app"].upsert_functions.push_back(app_v2.functions[0]);

    auto pres = ws.apply_and_verify_patch(app_patch, strict_vc_opts(), /*dry_run=*/false);
    if (!pres.ok) dump_diags(pres.diagnostics, "patch_autosync");
    CHECK(pres.ok && pres.committed);
    // On-disk core.telos MUST still reflect the external edit (add_const = 7) and in-memory core matches!
    CHECK(read_file_text(tmp.path / "modules" / "core.telos") == ext_core_src);
    bool found_core_v7 = false;
    for (const auto& m : ws.modules()) {
        if (m.module_name == "core" && m == make_core_module(7, 0)) {
            found_core_v7 = true;
        }
    }
    CHECK(found_core_v7);
}

// ============================================================================
// Scenario 9: Stage 2 Code Quality Regression Tests
//  - 3-module A -> B -> C transitive dirty cone & .o cache invalidation + target_triple
//  - Symlink into .telos_ws/ & telos.workspace.json + backslash + trailing slash rejection
//  - Remove+add same path (preserves new file) & remove+add same name (rejected)
//  - Cross-module CONTAINS blast_radius attribution (app::fn:run_step)
//  - Manifest schema_version overflow, non-string build.*, invalid module_name, json format
// ============================================================================
void test_stage2_hardening_regressions() {
    using namespace telos;

    // 9a: 3-module chain (leaf -> mid -> top) transitive dirty cone & .o cache invalidation
    {
        TempDir tmp("chain3");
        auto init_res = TelosWorkspace::init(tmp.path, "chain3_ws", "sexpr");
        CHECK(init_res.ok && init_res.workspace != nullptr);
        auto& ws = *init_res.workspace;

        TelosModule leaf;
        leaf.ir_version = 5;
        leaf.module_name = "leaf";
        {
            FuncDecl f;
            f.id = "fn:base_val";
            f.name = "base_val";
            f.visibility = Visibility::Public;
            f.visibility_explicit = true;
            f.params = {{"x", TelosType::make_primitive(TypeKind::I32)}};
            f.ret_type = TelosType::make_primitive(TypeKind::I32);
            f.effects = EffectBits::Pure;
            f.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)));
            f.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(1000)));
            f.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(0)));
            f.body = {Stmt{Stmt::Return{
                Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_i32(1))}}};
            leaf.functions.push_back(std::move(f));
        }

        TelosModule mid;
        mid.ir_version = 5;
        mid.module_name = "mid";
        mid.imports.push_back(ImportDecl{"leaf", "leaf", {}});
        {
            FuncDecl f;
            f.id = "fn:wrap";
            f.name = "wrap";
            f.visibility = Visibility::Public;
            f.visibility_explicit = true;
            f.params = {{"x", TelosType::make_primitive(TypeKind::I32)}};
            f.ret_type = TelosType::make_primitive(TypeKind::I32);
            f.effects = EffectBits::Pure;
            f.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)));
            f.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(1000)));
            f.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(0)));
            f.body = {Stmt{Stmt::Return{
                Expr::make_call("leaf::fn:base_val", {Expr::make_var("x")})}}};
            mid.functions.push_back(std::move(f));
        }

        TelosModule top;
        top.ir_version = 5;
        top.module_name = "top";
        top.imports.push_back(ImportDecl{"mid", "mid", {}});
        {
            FuncDecl f;
            f.id = "fn:entry";
            f.name = "entry";
            f.export_c = true;
            f.visibility = Visibility::Public;
            f.visibility_explicit = true;
            f.params = {{"x", TelosType::make_primitive(TypeKind::I32)}};
            f.ret_type = TelosType::make_primitive(TypeKind::I32);
            f.effects = EffectBits::Pure;
            f.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)));
            f.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(1000)));
            f.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(0)));
            f.body = {Stmt{Stmt::Return{
                Expr::make_call("mid::fn:wrap", {Expr::make_var("x")})}}};
            top.functions.push_back(std::move(f));
        }

        WorkspacePatch seed;
        seed.add_modules = {top, mid, leaf};
        auto pres = ws.apply_and_verify_patch(seed, strict_vc_opts());
        if (!pres.ok) dump_diags(pres.diagnostics, "chain3_seed");
        CHECK(pres.ok && pres.committed);

        // target_triple changes obj cache key
        const std::string top_key_default =
            ws.compute_obj_cache_key("top", "O2", "generic", {}, {}, "");
        const std::string top_key_x86 =
            ws.compute_obj_cache_key("top", "O2", "generic", {}, {}, "x86_64-unknown-linux-gnu");
        const std::string top_key_arm =
            ws.compute_obj_cache_key("top", "O2", "generic", {}, {}, "aarch64-unknown-linux-gnu");
        CHECK(!top_key_default.empty());
        CHECK(top_key_default != top_key_x86);
        CHECK(top_key_x86 != top_key_arm);

        // Changing leaf's Public interface (adding an extra Public ensures) keeps mid's own
        // interface identical, YET MUST invalidate top's transitive .o cache key & mark top dirty!
        TelosModule leaf_v2 = leaf;
        leaf_v2.functions[0].ensures_exprs.push_back(
            Expr::make_binary(BinaryOp::Gte, Expr::make_var("result"), Expr::make_i32(1)));
        WorkspacePatch leaf_iface_patch;
        leaf_iface_patch.module_patches["leaf"].upsert_functions.push_back(leaf_v2.functions[0]);

        auto res = ws.apply_and_verify_patch(leaf_iface_patch, strict_vc_opts());
        if (!res.ok) dump_diags(res.diagnostics, "chain3_leaf_iface");
        CHECK(res.ok && res.committed);
        CHECK(contains_str(res.blast_radius.dirty_modules, "leaf"));
        CHECK(contains_str(res.blast_radius.dirty_modules, "mid"));
        CHECK(contains_str(res.blast_radius.dirty_modules, "top"));

        const std::string top_key_after =
            ws.compute_obj_cache_key("top", "O2", "generic", {}, {}, "");
        CHECK(top_key_after != top_key_default);
    }

    // 9b: Cross-module CONTAINS blast_radius attribution (patching core::fn:inc_pos affects app::fn:run_step)
    //     + remove+add same path preserves new file & remove+add same name rejected!
    {
        TempDir tmp("blast_and_replace");
        auto init_res = TelosWorkspace::init(tmp.path, "br_ws", "sexpr");
        CHECK(init_res.ok);
        auto& ws = *init_res.workspace;

        WorkspacePatch seed;
        seed.add_modules = {make_core_module(), make_app_module()};
        CHECK(ws.apply_and_verify_patch(seed, strict_vc_opts()).ok);

        // Body edit on core::fn:inc_pos must attribute downstream app::fn:run_step in affected_symbol_ids
        WorkspacePatch body_edit;
        body_edit.module_patches["core"].upsert_functions.push_back(
            make_core_module(4, 0).functions[0]);
        auto bres = ws.apply_and_verify_patch(body_edit, strict_vc_opts(), /*dry_run=*/true);
        CHECK(bres.ok);
        CHECK(contains_str(bres.blast_radius.affected_symbol_ids, "core::fn:inc_pos"));
        CHECK(contains_str(bres.blast_radius.affected_symbol_ids, "app::fn:run_step"));

        // Reject removing and re-adding the SAME module_name in one patch
        WorkspacePatch same_name;
        same_name.remove_modules.push_back("app");
        same_name.add_modules.push_back(make_app_module());
        auto sn_res = ws.apply_and_verify_patch(same_name, strict_vc_opts());
        CHECK(!sn_res.ok);
        CHECK(!sn_res.committed);
        CHECK(has_diag_code(sn_res.diagnostics, "RemoveAndAddSameModule"));

        // Removing 'app' at modules/app.telos and adding 'app2' at the SAME path modules/app.telos
        // MUST succeed and MUST NOT delete modules/app.telos after writing it!
        TelosModule app2 = make_app_module();
        app2.module_name = "app2";
        WorkspacePatch same_path;
        same_path.remove_modules.push_back("app");
        same_path.add_modules.push_back(std::move(app2));
        same_path.add_module_paths["app2"] = "modules/app.telos";
        auto sp_res = ws.apply_and_verify_patch(same_path, strict_vc_opts());
        if (!sp_res.ok) dump_diags(sp_res.diagnostics, "same_path");
        CHECK(sp_res.ok && sp_res.committed);
        CHECK(std::filesystem::is_regular_file(tmp.path / "modules" / "app.telos"));
        auto dec_app2 = decode_sexpr(read_file_text(tmp.path / "modules" / "app.telos"));
        CHECK(dec_app2.ok && dec_app2.value.module_name == "app2");
    }

    // 9c: Symlink into .telos_ws/, symlink to telos.workspace.json, backslash, trailing slash
    {
        TempDir tmp("symlink_sec");
        auto init_res = TelosWorkspace::init(tmp.path, "sym_ws", "sexpr");
        CHECK(init_res.ok);

        std::filesystem::create_directories(tmp.path / "modules");
        std::error_code ec;
        std::filesystem::create_symlink(tmp.path / ".telos_ws" / "l3kvg",
                                        tmp.path / "modules" / "link_ws", ec);
        if (!ec) {
            CHECK(!is_safe_workspace_relative_path(tmp.path, "modules/link_ws/kv.wal"));
        }
        std::filesystem::create_symlink(tmp.path / "telos.workspace.json",
                                        tmp.path / "modules" / "link_manifest.telos", ec);
        if (!ec) {
            CHECK(!is_safe_workspace_relative_path(tmp.path, "modules/link_manifest.telos"));
        }
        CHECK(!is_safe_workspace_relative_path(tmp.path, "telos.workspace.json"));
        CHECK(!is_safe_workspace_relative_path(tmp.path, "modules/foo.telos/"));
        CHECK(!is_safe_workspace_relative_path(tmp.path, "modules\\foo.telos"));
    }

    // 9d: Manifest validation errors (schema_version overflow, non-string fields, reserved module names)
    {
        TempDir tmp("man_val");
        auto write_and_load = [&](std::string_view json_text) {
            CHECK(write_file_atomic(tmp.path / "telos.workspace.json", json_text).ok);
            return load_workspace_manifest(tmp.path);
        };

        // 4294967297 == (1ULL << 32) + 1 -> must NOT wrap to schema_version 1!
        CHECK(!write_and_load(R"({
            "schema_version": 4294967297,
            "workspace_name": "ovf",
            "default_format": "sexpr",
            "modules": []
        })")
                   .ok);

        // Non-string workspace_name
        CHECK(!write_and_load(R"({
            "schema_version": 1,
            "workspace_name": 123,
            "default_format": "sexpr",
            "modules": []
        })")
                   .ok);

        // Non-string build.opt_level / build.cpu / build.artifact_kind
        CHECK(!write_and_load(R"({
            "schema_version": 1,
            "workspace_name": "w",
            "default_format": "sexpr",
            "modules": [],
            "build": { "opt_level": 2, "cpu": "generic", "artifact_kind": "exe" }
        })")
                   .ok);
        CHECK(!write_and_load(R"({
            "schema_version": 1,
            "workspace_name": "w",
            "default_format": "sexpr",
            "modules": [],
            "build": { "opt_level": "O2", "cpu": true, "artifact_kind": "exe" }
        })")
                   .ok);
        CHECK(!write_and_load(R"({
            "schema_version": 1,
            "workspace_name": "w",
            "default_format": "sexpr",
            "modules": [],
            "build": { "opt_level": "O2", "cpu": "generic", "artifact_kind": [] }
        })")
                   .ok);

        // Reserved/disallowed module names (:meta, ::, {tag}, whitespace)
        CHECK(!is_valid_workspace_module_name("foo:meta"));
        CHECK(!is_valid_workspace_module_name("a::b"));
        CHECK(!is_valid_workspace_module_name("mod{shard}"));
        CHECK(!is_valid_workspace_module_name("has space"));
        CHECK(is_valid_workspace_module_name("math_utils-2"));

        CHECK(!write_and_load(R"({
            "schema_version": 1,
            "workspace_name": "w",
            "default_format": "sexpr",
            "modules": [{ "name": "evil:meta", "path": "modules/evil.telos" }]
        })")
                   .ok);
    }

    // 9e: default_format = "json" workspace round-trip
    {
        TempDir tmp("json_fmt");
        auto init_res = TelosWorkspace::init(tmp.path, "json_ws", "json");
        CHECK(init_res.ok && init_res.workspace != nullptr);
        WorkspacePatch seed;
        seed.add_modules = {make_core_module(), make_app_module()};
        auto pres = init_res.workspace->apply_and_verify_patch(seed, strict_vc_opts());
        CHECK(pres.ok && pres.committed);
        CHECK(std::filesystem::is_regular_file(tmp.path / "modules" / "core.telos.json"));
        CHECK(std::filesystem::is_regular_file(tmp.path / "modules" / "app.telos.json"));
        auto dec = decode_json(read_file_text(tmp.path / "modules" / "core.telos.json"));
        CHECK(dec.ok && dec.value.module_name == "core");
    }
}

void test_cross_workspace_dependencies_and_lockfile() {
    using namespace telos;

    // 10a. Manifest validation & backward compatibility (omit dependencies when empty)
    {
        TempDir tmp("dep_manifest_val");
        WorkspaceManifest m;
        m.schema_version = 1;
        m.workspace_name = "plain_ws";
        m.default_format = "sexpr";
        CHECK(save_workspace_manifest_atomic(tmp.path, m).ok);
        const std::string raw = read_file_text(tmp.path / kWorkspaceManifestFilename);
        const auto parsed = nlohmann::json::parse(raw);
        CHECK(!parsed.contains("dependencies"));

        // Invalid dependency name (starts with digit / hyphen)
        CHECK(!is_valid_workspace_dependency_name(""));
        CHECK(!is_valid_workspace_dependency_name("123dep"));
        CHECK(!is_valid_workspace_dependency_name("bad-dep"));
        CHECK(is_valid_workspace_dependency_name("valid_dep_1"));

        auto write_and_load = [&](std::string_view content) {
            std::ofstream ofs(tmp.path / kWorkspaceManifestFilename,
                              std::ios::binary | std::ios::trunc);
            ofs << content;
            ofs.close();
            return load_workspace_manifest(tmp.path);
        };

        // Invalid dep name
        CHECK(!write_and_load(R"({
            "schema_version": 1,
            "workspace_name": "w",
            "default_format": "sexpr",
            "modules": [],
            "dependencies": [{ "name": "1bad", "path": "../lib" }]
        })")
                   .ok);

        // Duplicate dep name
        CHECK(!write_and_load(R"({
            "schema_version": 1,
            "workspace_name": "w",
            "default_format": "sexpr",
            "modules": [],
            "dependencies": [
                { "name": "dup", "path": "../lib1" },
                { "name": "dup", "path": "../lib2" }
            ]
        })")
                   .ok);

        // Control char / empty dep path
        CHECK(!write_and_load(R"({
            "schema_version": 1,
            "workspace_name": "w",
            "default_format": "sexpr",
            "modules": [],
            "dependencies": [{ "name": "mylib", "path": "" }]
        })")
                   .ok);
        CHECK(!write_and_load(R"({
            "schema_version": 1,
            "workspace_name": "w",
            "default_format": "sexpr",
            "modules": [],
            "dependencies": [{ "name": "mylib", "path": "../lib\nbad" }]
        })")
                   .ok);

        // Unknown field in dependencies entry
        CHECK(!write_and_load(R"({
            "schema_version": 1,
            "workspace_name": "w",
            "default_format": "sexpr",
            "modules": [],
            "dependencies": [{ "name": "mylib", "path": "../lib", "extra": 1 }]
        })")
                   .ok);

        // telos.lock MUST be rejected as a workspace module path (like telos.workspace.json)
        CHECK(!is_safe_workspace_relative_path(tmp.path, "telos.lock"));
        CHECK(!is_safe_workspace_relative_path(tmp.path, "./telos.lock"));
        CHECK(!write_and_load(R"({
            "schema_version": 1,
            "workspace_name": "w",
            "default_format": "sexpr",
            "modules": [{ "name": "evil", "path": "telos.lock" }]
        })")
                   .ok);
    }

    // 10b. Cross-workspace import, verify, depfile prerequisites, read-only patch guard & lockfile
    {
        TempDir tmp("dep_e2e_unit");
        const auto lib_dir = tmp.path / "lib_ws";
        const auto app_dir = tmp.path / "app_ws";

        // Build lib_ws with module `core`
        auto lib_init = TelosWorkspace::init(lib_dir, "lib_ws", "sexpr");
        CHECK(lib_init.ok && lib_init.workspace != nullptr);
        WorkspacePatch lib_seed;
        lib_seed.add_modules = {make_core_module(/*add_const=*/1, /*req_min=*/0)};
        auto lib_patch = lib_init.workspace->apply_and_verify_patch(lib_seed, strict_vc_opts());
        CHECK(lib_patch.ok && lib_patch.committed);
        lib_init.workspace.reset();

        // Build app_ws depending on ../lib_ws with module `app` importing `core`
        auto app_init = TelosWorkspace::init(app_dir, "app_ws", "sexpr");
        CHECK(app_init.ok && app_init.workspace != nullptr);
        app_init.workspace.reset();

        // Write app.telos and manifest with dependencies
        std::filesystem::create_directories(app_dir / "modules");
        const std::string app_src = encode_sexpr(make_app_module()) + "\n";
        CHECK(write_file_atomic(app_dir / "modules" / "app.telos", app_src).ok);

        WorkspaceManifest app_man;
        app_man.schema_version = 1;
        app_man.workspace_name = "app_ws";
        app_man.default_format = "sexpr";
        app_man.modules = {{"app", "modules/app.telos"}};
        app_man.dependencies = {
            WorkspaceDependency{"mylib", "../lib_ws", "https://example.invalid/lib_ws.git", "abc1234"}};
        CHECK(save_workspace_manifest_atomic(app_dir, app_man).ok);

        auto app_open = TelosWorkspace::open(app_dir);
        if (!app_open.ok) dump_diags(app_open.diagnostics, "dep_open");
        CHECK(app_open.ok && app_open.workspace != nullptr);
        CHECK(app_open.workspace->modules().size() == 2);
        CHECK(app_open.workspace->resolved_dependencies().size() == 1);
        CHECK(app_open.workspace->resolved_dependencies()[0].name == "mylib");

        // Verify across workspace boundary
        auto vres = app_open.workspace->verify(strict_vc_opts());
        if (!vres.ok) dump_diags(vres.diagnostics, "dep_verify");
        CHECK(vres.ok && vres.verified.has_value());
        CHECK(vres.ordered_module_names.size() == 2);
        CHECK(vres.ordered_module_names[0] == "core");
        CHECK(vres.ordered_module_names[1] == "app");

        // depfile prerequisites MUST contain root manifest/module AND dep manifest/module!
        const auto prereqs = app_open.workspace->depfile_prerequisites();
        auto has_prereq_suffix = [&](std::string_view suffix) {
            return std::any_of(prereqs.begin(), prereqs.end(), [&](const std::filesystem::path& p) {
                const std::string s = p.string();
                return s.size() >= suffix.size() &&
                       s.compare(s.size() - suffix.size(), suffix.size(), suffix) == 0;
            });
        };
        CHECK(has_prereq_suffix("app_ws/telos.workspace.json"));
        CHECK(has_prereq_suffix("app_ws/modules/app.telos"));
        CHECK(has_prereq_suffix("lib_ws/telos.workspace.json"));
        CHECK(has_prereq_suffix("lib_ws/modules/core.telos"));

        // Read-only safety: patching OR removing a dependency module MUST fail closed!
        {
            const std::string lib_before = read_file_text(lib_dir / "modules" / "core.telos");
            WorkspacePatch bad_patch;
            TelosPatch mp;
            mp.remove_symbol_ids = {"fn:inc_pos"};
            bad_patch.module_patches.emplace("core", std::move(mp));
            auto bp_res = app_open.workspace->apply_and_verify_patch(bad_patch, strict_vc_opts());
            CHECK(!bp_res.ok && !bp_res.committed);
            CHECK(has_diag_code(bp_res.diagnostics, "DependencyModuleReadOnly"));
            CHECK(read_file_text(lib_dir / "modules" / "core.telos") == lib_before);

            WorkspacePatch bad_rem;
            bad_rem.remove_modules = {"core"};
            auto br_res = app_open.workspace->apply_and_verify_patch(bad_rem, strict_vc_opts());
            CHECK(!br_res.ok && !br_res.committed);
            CHECK(has_diag_code(br_res.diagnostics, "DependencyModuleReadOnly"));

            WorkspacePatch bad_add;
            bad_add.add_modules = {make_core_module()};
            auto ba_res = app_open.workspace->apply_and_verify_patch(bad_add, strict_vc_opts());
            CHECK(!ba_res.ok && !ba_res.committed);
            CHECK(has_diag_code(ba_res.diagnostics, "DuplicateModuleName"));
        }

        // Lockfile lifecycle: missing -> generate -> check passes -> mutate dep -> check fails -> relock
        {
            auto chk0 = app_open.workspace->check_lockfile();
            CHECK(!chk0.ok && !chk0.up_to_date);
            CHECK(has_diag_code(chk0.diagnostics, "LockfileNotFound"));

            auto gen1 = app_open.workspace->generate_lockfile(true);
            CHECK(gen1.ok && gen1.written && gen1.up_to_date);
            CHECK(std::filesystem::is_regular_file(app_dir / kWorkspaceLockFilename));
            CHECK(gen1.lockfile.schema_version == 1);
            CHECK(gen1.lockfile.workspace_name == "app_ws");
            CHECK(gen1.lockfile.dependencies.size() == 1);
            CHECK(gen1.lockfile.dependencies[0].name == "mylib");
            CHECK(gen1.lockfile.dependencies[0].git == "https://example.invalid/lib_ws.git");
            CHECK(gen1.lockfile.dependencies[0].rev == "abc1234");
            CHECK(gen1.lockfile.dependencies[0].modules.size() == 1);
            CHECK(gen1.lockfile.dependencies[0].modules[0].name == "core");
            CHECK(gen1.lockfile.dependencies[0].workspace_sha256.size() == 64);
            CHECK(gen1.lockfile.dependencies[0].interface_sha256.size() == 64);

            auto chk1 = app_open.workspace->check_lockfile();
            CHECK(chk1.ok && chk1.up_to_date && chk1.mismatches.empty());

            // Mutate dependency module body on disk (add_const: 1 -> 2)
            const std::string mutated_core =
                encode_sexpr(make_core_module(/*add_const=*/2, /*req_min=*/0)) + "\n";
            CHECK(write_file_atomic(lib_dir / "modules" / "core.telos", mutated_core).ok);

            auto chk2 = app_open.workspace->check_lockfile();
            CHECK(!chk2.ok && !chk2.up_to_date);
            CHECK(!chk2.mismatches.empty());
            CHECK(has_diag_code(chk2.diagnostics, "LockfileMismatch"));

            // Re-generate lockfile -> check passes again!
            auto gen2 = app_open.workspace->generate_lockfile(true);
            CHECK(gen2.ok && gen2.written);
            CHECK(gen2.lockfile.dependencies[0].workspace_sha256 !=
                  gen1.lockfile.dependencies[0].workspace_sha256);

            auto chk3 = app_open.workspace->check_lockfile();
            CHECK(chk3.ok && chk3.up_to_date && chk3.mismatches.empty());

            // Malformed JSON in telos.lock -> fails cleanly
            CHECK(write_file_atomic(app_dir / kWorkspaceLockFilename, "{ not valid json").ok);
            auto chk4 = app_open.workspace->check_lockfile();
            CHECK(!chk4.ok && !chk4.up_to_date);
            CHECK(has_diag_code(chk4.diagnostics, "InvalidLockfileJson"));

            // Unknown fields in telos.lock -> rejected fail-closed
            CHECK(write_file_atomic(app_dir / kWorkspaceLockFilename, R"({
                "schema_version": 1,
                "workspace_name": "app_ws",
                "dependencies": [],
                "unexpected_root": true
            })")
                      .ok);
            auto chk5 = app_open.workspace->check_lockfile();
            CHECK(!chk5.ok && has_diag_code(chk5.diagnostics, "UnknownLockfileField"));
        }
    }

    // 10c. Dependency cycle detection (A -> B -> A and self-cycle A -> A),
    //      duplicate canonical dependency path in one manifest, & module-name collision
    {
        TempDir tmp("dep_cycle_collision");
        const auto ws_a = tmp.path / "ws_a";
        const auto ws_b = tmp.path / "ws_b";
        std::filesystem::create_directories(ws_a);
        std::filesystem::create_directories(ws_b);

        WorkspaceManifest ma;
        ma.schema_version = 1;
        ma.workspace_name = "ws_a";
        ma.dependencies = {WorkspaceDependency{"dep_b", "../ws_b", {}, {}}};
        CHECK(save_workspace_manifest_atomic(ws_a, ma).ok);

        WorkspaceManifest mb;
        mb.schema_version = 1;
        mb.workspace_name = "ws_b";
        mb.dependencies = {WorkspaceDependency{"dep_a", "../ws_a", {}, {}}};
        CHECK(save_workspace_manifest_atomic(ws_b, mb).ok);

        auto cyc_open = TelosWorkspace::open(ws_a);
        CHECK(!cyc_open.ok);
        CHECK(has_diag_code(cyc_open.diagnostics, "DependencyCycle"));

        // Self-dependency (A -> A)
        const auto ws_self = tmp.path / "ws_self";
        std::filesystem::create_directories(ws_self);
        WorkspaceManifest mself;
        mself.schema_version = 1;
        mself.workspace_name = "ws_self";
        mself.dependencies = {WorkspaceDependency{"self_dep", ".", {}, {}}};
        CHECK(save_workspace_manifest_atomic(ws_self, mself).ok);
        auto self_open = TelosWorkspace::open(ws_self);
        CHECK(!self_open.ok);
        CHECK(has_diag_code(self_open.diagnostics, "DependencyCycle"));

        // Duplicate canonical dependency path within one manifest (two different alias names
        // resolving to the same dependency directory)
        const auto dup_target = tmp.path / "dup_target";
        const auto dup_root = tmp.path / "dup_root";
        std::filesystem::create_directories(dup_target);
        std::filesystem::create_directories(dup_root);
        WorkspaceManifest mdt{1, "dup_target", "sexpr", {}, {}, {}};
        WorkspaceManifest mdr{
            1,
            "dup_root",
            "sexpr",
            {},
            {WorkspaceDependency{"alias1", "../dup_target", {}, {}},
             WorkspaceDependency{"alias2", "./../dup_target", {}, {}}},
            {},
        };
        CHECK(save_workspace_manifest_atomic(dup_target, mdt).ok);
        CHECK(save_workspace_manifest_atomic(dup_root, mdr).ok);
        auto dup_open = TelosWorkspace::open(dup_root);
        CHECK(!dup_open.ok);
        CHECK(has_diag_code(dup_open.diagnostics, "DuplicateDependencyPath"));

        // Module name collision across root + dependency
        const auto col_lib = tmp.path / "col_lib";
        const auto col_app = tmp.path / "col_app";
        std::filesystem::create_directories(col_lib / "modules");
        std::filesystem::create_directories(col_app / "modules");
        const std::string core_src = encode_sexpr(make_core_module()) + "\n";
        CHECK(write_file_atomic(col_lib / "modules" / "core.telos", core_src).ok);
        CHECK(write_file_atomic(col_app / "modules" / "core.telos", core_src).ok);

        WorkspaceManifest mlib;
        mlib.schema_version = 1;
        mlib.workspace_name = "col_lib";
        mlib.modules = {{"core", "modules/core.telos"}};
        CHECK(save_workspace_manifest_atomic(col_lib, mlib).ok);

        WorkspaceManifest mapp;
        mapp.schema_version = 1;
        mapp.workspace_name = "col_app";
        mapp.modules = {{"core", "modules/core.telos"}};
        mapp.dependencies = {WorkspaceDependency{"col_lib", "../col_lib", {}, {}}};
        CHECK(save_workspace_manifest_atomic(col_app, mapp).ok);

        auto col_open = TelosWorkspace::open(col_app);
        CHECK(!col_open.ok);
        CHECK(has_diag_code(col_open.diagnostics, "ModuleNameCollision"));
    }

    // 10d. Diamond dependency DAG (app -> left/right -> base) MUST succeed cleanly!
    {
        TempDir tmp("dep_diamond");
        const auto base_dir = tmp.path / "base";
        const auto left_dir = tmp.path / "left";
        const auto right_dir = tmp.path / "right";
        const auto top_dir = tmp.path / "top";
        std::filesystem::create_directories(base_dir / "modules");
        std::filesystem::create_directories(left_dir);
        std::filesystem::create_directories(right_dir);
        std::filesystem::create_directories(top_dir / "modules");

        CHECK(write_file_atomic(base_dir / "modules" / "core.telos",
                                encode_sexpr(make_core_module()) + "\n")
                  .ok);
        CHECK(write_file_atomic(top_dir / "modules" / "app.telos",
                                encode_sexpr(make_app_module()) + "\n")
                  .ok);

        WorkspaceManifest mbase{1, "base", "sexpr", {{"core", "modules/core.telos"}}, {}, {}};
        WorkspaceManifest mleft{1, "left", "sexpr", {}, {{"base", "../base", {}, {}}}, {}};
        WorkspaceManifest mright{1, "right", "sexpr", {}, {{"base", "../base", {}, {}}}, {}};
        WorkspaceManifest mtop{1,
                               "top",
                               "sexpr",
                               {{"app", "modules/app.telos"}},
                               {{"left", "../left", {}, {}}, {"right", "../right", {}, {}}},
                               {}};
        CHECK(save_workspace_manifest_atomic(base_dir, mbase).ok);
        CHECK(save_workspace_manifest_atomic(left_dir, mleft).ok);
        CHECK(save_workspace_manifest_atomic(right_dir, mright).ok);
        CHECK(save_workspace_manifest_atomic(top_dir, mtop).ok);

        auto top_open = TelosWorkspace::open(top_dir);
        if (!top_open.ok) dump_diags(top_open.diagnostics, "diamond_open");
        CHECK(top_open.ok && top_open.workspace != nullptr);
        CHECK(top_open.workspace->modules().size() == 2);
        auto vres = top_open.workspace->verify(strict_vc_opts());
        CHECK(vres.ok);
    }

    // 10e. 3-hop transitive dependencies (A -> B -> C) with modules in both B and C,
    //      absolute path in A normalized to canonical root-relative POSIX path in telos.lock,
    //      and full --depfile prerequisite propagation across all 3 workspaces!
    {
        TempDir tmp("dep_3hop");
        const auto ws_c = tmp.path / "ws_c";
        const auto ws_b = tmp.path / "ws_b";
        const auto ws_a = tmp.path / "ws_a";
        std::filesystem::create_directories(ws_c / "modules");
        std::filesystem::create_directories(ws_b / "modules");
        std::filesystem::create_directories(ws_a / "modules");

        // C: module `core` (inc_pos)
        CHECK(write_file_atomic(ws_c / "modules" / "core.telos",
                                encode_sexpr(make_core_module(1, 0)) + "\n")
                  .ok);
        WorkspaceManifest mc{1, "ws_c", "sexpr", {{"core", "modules/core.telos"}}, {}, {}};
        CHECK(save_workspace_manifest_atomic(ws_c, mc).ok);

        // B: module `mid` importing `core`
        TelosModule mid_mod;
        mid_mod.ir_version = 5;
        mid_mod.module_name = "mid";
        mid_mod.imports.push_back(ImportDecl{"core", "core", {}});
        {
            FuncDecl fn;
            fn.id = "fn:inc_twice";
            fn.name = "inc_twice";
            fn.visibility = Visibility::Public;
            fn.visibility_explicit = true;
            fn.params = {{"x", TelosType::make_primitive(TypeKind::I32)}};
            fn.ret_type = TelosType::make_primitive(TypeKind::I32);
            fn.effects = EffectBits::Pure;
            fn.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)));
            fn.requires_exprs.push_back(
                Expr::make_binary(BinaryOp::Lt, Expr::make_var("x"), Expr::make_i32(50000)));
            fn.ensures_exprs.push_back(
                Expr::make_binary(BinaryOp::Gt, Expr::make_var("result"), Expr::make_i32(0)));
            fn.body.push_back(Stmt{Stmt::Return{
                Expr::make_call("core::fn:inc_pos", {Expr::make_var("x")})}});
            mid_mod.functions.push_back(std::move(fn));
        }
        CHECK(write_file_atomic(ws_b / "modules" / "mid.telos", encode_sexpr(mid_mod) + "\n").ok);
        WorkspaceManifest mb{1,
                             "ws_b",
                             "sexpr",
                             {{"mid", "modules/mid.telos"}},
                             {WorkspaceDependency{"dep_c", "../ws_c", {}, {}}},
                             {}};
        CHECK(save_workspace_manifest_atomic(ws_b, mb).ok);

        // A: module `top_app` importing `mid`, declaring dep_b via ABSOLUTE path!
        TelosModule top_mod;
        top_mod.ir_version = 5;
        top_mod.module_name = "top_app";
        top_mod.imports.push_back(ImportDecl{"mid", "mid", {}});
        {
            FuncDecl fn;
            fn.id = "fn:main";
            fn.name = "main";
            fn.visibility = Visibility::Public;
            fn.visibility_explicit = true;
            fn.export_c = true;
            fn.ret_type = TelosType::make_primitive(TypeKind::I32);
            fn.effects = EffectBits::Pure;
            fn.body.push_back(
                Stmt{Stmt::Return{Expr::make_call("mid::fn:inc_twice", {Expr::make_i32(10)})}});
            top_mod.functions.push_back(std::move(fn));
        }
        CHECK(write_file_atomic(ws_a / "modules" / "top_app.telos", encode_sexpr(top_mod) + "\n")
                  .ok);
        WorkspaceManifest ma{
            1,
            "ws_a",
            "sexpr",
            {{"top_app", "modules/top_app.telos"}},
            {WorkspaceDependency{"dep_b", std::filesystem::weakly_canonical(ws_b).string(), {}, {}}},
            {},
        };
        CHECK(save_workspace_manifest_atomic(ws_a, ma).ok);

        auto open_a = TelosWorkspace::open(ws_a);
        if (!open_a.ok) dump_diags(open_a.diagnostics, "3hop_open");
        CHECK(open_a.ok && open_a.workspace != nullptr);
        CHECK(open_a.workspace->modules().size() == 3);

        auto v_a = open_a.workspace->verify(strict_vc_opts());
        if (!v_a.ok) dump_diags(v_a.diagnostics, "3hop_verify");
        CHECK(v_a.ok && v_a.ordered_module_names.size() == 3);
        CHECK(v_a.ordered_module_names[0] == "core");
        CHECK(v_a.ordered_module_names[1] == "mid");
        CHECK(v_a.ordered_module_names[2] == "top_app");

        // telos.lock MUST normalize BOTH dep_b (declared absolute!) and dep_c to root-relative POSIX paths!
        auto lk = open_a.workspace->generate_lockfile(true);
        CHECK(lk.ok && lk.written && lk.lockfile.dependencies.size() == 2);
        CHECK(lk.lockfile.dependencies[0].name == "dep_b");
        CHECK(lk.lockfile.dependencies[0].path == "../ws_b");
        CHECK(lk.lockfile.dependencies[1].name == "dep_c");
        CHECK(lk.lockfile.dependencies[1].path == "../ws_c");
        CHECK(open_a.workspace->check_lockfile().ok);

        // depfile prerequisites MUST include all 3 manifests and all 3 module files!
        const auto prereqs = open_a.workspace->depfile_prerequisites();
        auto has_suffix = [&](std::string_view suffix) {
            return std::any_of(prereqs.begin(), prereqs.end(), [&](const std::filesystem::path& p) {
                const std::string s = p.string();
                return s.size() >= suffix.size() &&
                       s.compare(s.size() - suffix.size(), suffix.size(), suffix) == 0;
            });
        };
        CHECK(has_suffix("ws_a/telos.workspace.json"));
        CHECK(has_suffix("ws_a/modules/top_app.telos"));
        CHECK(has_suffix("ws_b/telos.workspace.json"));
        CHECK(has_suffix("ws_b/modules/mid.telos"));
        CHECK(has_suffix("ws_c/telos.workspace.json"));
        CHECK(has_suffix("ws_c/modules/core.telos"));
    }

    // 10f. Dependency edit on disk: body-only vs interface edit proof-cache & .o cache invalidation
    {
        TempDir tmp("dep_cache_inval");
        const auto lib_dir = tmp.path / "lib_ws";
        const auto app_dir = tmp.path / "app_ws";
        std::filesystem::create_directories(lib_dir / "modules");
        std::filesystem::create_directories(app_dir / "modules");

        CHECK(write_file_atomic(lib_dir / "modules" / "core.telos",
                                encode_sexpr(make_core_module(/*add_const=*/1, /*req_min=*/0)) +
                                    "\n")
                  .ok);
        WorkspaceManifest mlib{1, "lib_ws", "sexpr", {{"core", "modules/core.telos"}}, {}, {}};
        CHECK(save_workspace_manifest_atomic(lib_dir, mlib).ok);

        CHECK(write_file_atomic(app_dir / "modules" / "app.telos",
                                encode_sexpr(make_app_module()) + "\n")
                  .ok);
        WorkspaceManifest mapp{1,
                               "app_ws",
                               "sexpr",
                               {{"app", "modules/app.telos"}},
                               {WorkspaceDependency{"mylib", "../lib_ws", {}, {}}},
                               {}};
        CHECK(save_workspace_manifest_atomic(app_dir, mapp).ok);

        auto open_res = TelosWorkspace::open(app_dir);
        CHECK(open_res.ok && open_res.workspace != nullptr);
        auto& ws = *open_res.workspace;

        // Initial verify warms proof cache; record fake .o files for both `core` and `app`
        auto v1 = ws.verify(strict_vc_opts());
        CHECK(v1.ok && v1.proof_cache_misses > 0);

        const auto fake_obj = tmp.path / "fake.o";
        CHECK(write_file_atomic(fake_obj, "ELF_OBJ_BYTES").ok);
        const std::string core_key_v1 = ws.compute_obj_cache_key("core", "O2", "generic", {}, {});
        const std::string app_key_v1 = ws.compute_obj_cache_key("app", "O2", "generic", {}, {});
        CHECK(!core_key_v1.empty() && !app_key_v1.empty());
        CHECK(ws.record_cached_obj("core", core_key_v1, "O2", "generic", fake_obj).ok);
        CHECK(ws.record_cached_obj("app", app_key_v1, "O2", "generic", fake_obj).ok);
        CHECK(ws.lookup_cached_obj("core", core_key_v1).has_value());
        CHECK(ws.lookup_cached_obj("app", app_key_v1).has_value());

        // Body-only edit to dependency `core` (add_const: 1 -> 2, identical interface!)
        CHECK(write_file_atomic(lib_dir / "modules" / "core.telos",
                                encode_sexpr(make_core_module(/*add_const=*/2, /*req_min=*/0)) +
                                    "\n")
                  .ok);
        auto sync_body = ws.sync(false);
        CHECK(sync_body.ok);
        CHECK(contains_str(sync_body.dirty_modules, "core"));
        CHECK(!contains_str(sync_body.dirty_modules, "app"));
        // `core` .o cache invalidated, `app` .o cache key unchanged & STILL cached!
        const std::string core_key_v2 = ws.compute_obj_cache_key("core", "O2", "generic", {}, {});
        const std::string app_key_v2 = ws.compute_obj_cache_key("app", "O2", "generic", {}, {});
        CHECK(core_key_v2 != core_key_v1);
        CHECK(app_key_v2 == app_key_v1);
        CHECK(!ws.lookup_cached_obj("core", core_key_v1).has_value());
        CHECK(ws.lookup_cached_obj("app", app_key_v2).has_value());
        // Verify re-proves `core` (cache miss) while hitting proof cache for `app`!
        auto v2 = ws.verify(strict_vc_opts());
        CHECK(v2.ok && v2.proof_cache_hits > 0 && v2.proof_cache_misses > 0);

        // Interface edit to dependency `core` (req_min: 0 -> -1, changes contract interface while staying compatible!)
        CHECK(write_file_atomic(lib_dir / "modules" / "core.telos",
                                encode_sexpr(make_core_module(/*add_const=*/2, /*req_min=*/-1)) +
                                    "\n")
                  .ok);
        auto sync_iface = ws.sync(false);
        CHECK(sync_iface.ok);
        CHECK(contains_str(sync_iface.dirty_modules, "core"));
        CHECK(contains_str(sync_iface.dirty_modules, "app"));
        const std::string app_key_v3 = ws.compute_obj_cache_key("app", "O2", "generic", {}, {});
        CHECK(app_key_v3 != app_key_v2);
        CHECK(!ws.lookup_cached_obj("app", app_key_v2).has_value());
        auto v3 = ws.verify(strict_vc_opts());
        CHECK(v3.ok && v3.proof_cache_misses >= 2);

        // Interface-breaking edit to dependency `core` (req_min: -1 -> 10) MUST fail downstream `app` verify!
        CHECK(write_file_atomic(lib_dir / "modules" / "core.telos",
                                encode_sexpr(make_core_module(/*add_const=*/2, /*req_min=*/10)) +
                                    "\n")
                  .ok);
        auto v4 = ws.verify(strict_vc_opts());
        CHECK(!v4.ok && has_diag_code(v4.diagnostics, "PreconditionNotMet"));
    }

    // 10g. `run_refactor` read-only dependency guard:
    //      - Explicit dep-targeted refactor MUST fail fast with DependencyModuleReadOnly (even on no-op!)
    //      - Workspace-wide DCE (`module_name = ""`) MUST strip dep patches and cleanly optimize root!
    {
        TempDir tmp("dep_refactor_guard");
        const auto lib_dir = tmp.path / "lib_ws";
        const auto app_dir = tmp.path / "app_ws";
        std::filesystem::create_directories(lib_dir / "modules");
        std::filesystem::create_directories(app_dir / "modules");

        // Dependency `core` has BOTH `inc_pos` AND an unused private function `dead_dep_helper`
        TelosModule core_with_dead = make_core_module(1, 0);
        {
            FuncDecl dead_fn;
            dead_fn.id = "fn:dead_dep_helper";
            dead_fn.name = "dead_dep_helper";
            dead_fn.visibility = Visibility::Private;
            dead_fn.visibility_explicit = true;
            dead_fn.ret_type = TelosType::make_primitive(TypeKind::I32);
            dead_fn.effects = EffectBits::Pure;
            dead_fn.body.push_back(Stmt{Stmt::Return{Expr::make_i32(7)}});
            core_with_dead.functions.push_back(std::move(dead_fn));
        }
        const std::string core_disk_before = encode_sexpr(core_with_dead) + "\n";
        CHECK(write_file_atomic(lib_dir / "modules" / "core.telos", core_disk_before).ok);
        WorkspaceManifest mlib{1, "lib_ws", "sexpr", {{"core", "modules/core.telos"}}, {}, {}};
        CHECK(save_workspace_manifest_atomic(lib_dir, mlib).ok);

        // Root `app` also has an unused private function `dead_root_helper`
        TelosModule app_with_dead = make_app_module();
        {
            FuncDecl dead_fn;
            dead_fn.id = "fn:dead_root_helper";
            dead_fn.name = "dead_root_helper";
            dead_fn.visibility = Visibility::Private;
            dead_fn.visibility_explicit = true;
            dead_fn.ret_type = TelosType::make_primitive(TypeKind::I32);
            dead_fn.effects = EffectBits::Pure;
            dead_fn.body.push_back(Stmt{Stmt::Return{Expr::make_i32(9)}});
            app_with_dead.functions.push_back(std::move(dead_fn));
        }
        CHECK(write_file_atomic(app_dir / "modules" / "app.telos",
                                encode_sexpr(app_with_dead) + "\n")
                  .ok);
        WorkspaceManifest mapp{1,
                               "app_ws",
                               "sexpr",
                               {{"app", "modules/app.telos"}},
                               {WorkspaceDependency{"mylib", "../lib_ws", {}, {}}},
                               {}};
        CHECK(save_workspace_manifest_atomic(app_dir, mapp).ok);

        auto open_res = TelosWorkspace::open(app_dir);
        CHECK(open_res.ok && open_res.workspace != nullptr);
        auto& ws = *open_res.workspace;

        // Explicit dep-targeted refactors MUST fail fast with DependencyModuleReadOnly
        {
            DeadCodeElimRequest dce_dep;
            dce_dep.module_name = "core";
            auto r1 = ws.run_refactor(RefactorRequest::make_dce(dce_dep), strict_vc_opts());
            CHECK(!r1.ok && !r1.committed);
            CHECK(has_diag_code(r1.diagnostics, "DependencyModuleReadOnly"));

            RenameSymbolRequest ren_dep;
            ren_dep.module_name = "core";
            ren_dep.symbol_id_or_name = "fn:inc_pos";
            ren_dep.new_name = "inc_pos_v2";
            auto r2 = ws.run_refactor(RefactorRequest::make_rename(ren_dep), strict_vc_opts());
            CHECK(!r2.ok && !r2.committed);
            CHECK(has_diag_code(r2.diagnostics, "DependencyModuleReadOnly"));
        }

        // Workspace-wide DCE (`module_name = ""`) MUST succeed cleanly:
        // removes `dead_root_helper` from `app` and leaves `lib_ws/modules/core.telos` UNTOUCHED!
        {
            TelosVerifyOptions dce_opts = strict_vc_opts();
            dce_opts.strict_dead_code = false;  // core still has its own private dead helper
            auto r_all = ws.run_refactor(RefactorRequest::make_dce(DeadCodeElimRequest{}), dce_opts);
            if (!r_all.ok) dump_diags(r_all.diagnostics, "ws_wide_dce");
            CHECK(r_all.ok && r_all.committed);
            CHECK(read_file_text(lib_dir / "modules" / "core.telos") == core_disk_before);
            const std::string app_after = read_file_text(app_dir / "modules" / "app.telos");
            CHECK(app_after.find("dead_root_helper") == std::string::npos);
        }
    }
}

void test_v6_cross_module_generics_and_cache_invalidation() {
    using namespace telos;
    TempDir tmp("v6_generics");

    const std::string kLibV1 = R"sexpr((module "lib"
  (struct "Pair" (vis public) (type_params T U) (field first (type_param T)) (field second (type_param U)))
  (fn "fn:clamp_t" (name "clamp_t") (export_c false) (vis public) (type_params T) (params (x (type_param T)) (lo (type_param T)) (hi (type_param T))) (ret (type_param T)) (effects pure)
    (requires (lte (var lo) (var hi)))
    (ensures (gte (var result) (var lo)) (lte (var result) (var hi)))
    (body
      (if (lt (var x) (var lo))
        (then
          (ret (var lo)))
        (else
          (if (gt (var x) (var hi))
            (then
              (ret (var hi)))
            (else
              (ret (var x)))))))))
)sexpr";

    // Body change in generic function (still satisfies ensures, returns lo when x <= lo instead of x < lo)
    const std::string kLibV2 = R"sexpr((module "lib"
  (struct "Pair" (vis public) (type_params T U) (field first (type_param T)) (field second (type_param U)))
  (fn "fn:clamp_t" (name "clamp_t") (export_c false) (vis public) (type_params T) (params (x (type_param T)) (lo (type_param T)) (hi (type_param T))) (ret (type_param T)) (effects pure)
    (requires (lte (var lo) (var hi)))
    (ensures (gte (var result) (var lo)) (lte (var result) (var hi)))
    (body
      (if (lte (var x) (var lo))
        (then
          (ret (var lo)))
        (else
          (if (gte (var x) (var hi))
            (then
              (ret (var hi)))
            (else
              (ret (var x)))))))))
)sexpr";

    // Buggy body change in generic function (returns x unclamped -> violates ensures!)
    const std::string kLibBuggy = R"sexpr((module "lib"
  (struct "Pair" (vis public) (type_params T U) (field first (type_param T)) (field second (type_param U)))
  (fn "fn:clamp_t" (name "clamp_t") (export_c false) (vis public) (type_params T) (params (x (type_param T)) (lo (type_param T)) (hi (type_param T))) (ret (type_param T)) (effects pure)
    (requires (lte (var lo) (var hi)))
    (ensures (gte (var result) (var lo)) (lte (var result) (var hi)))
    (body
      (ret (var x)))))
)sexpr";

    const std::string kAppSrc = R"sexpr((module "app"
  (import "lib")
  (fn "fn:main" (name "main") (export_c true) (vis public) (params) (ret i64) (effects pure)
    (body
      (let p (type_app lib::Pair i64 u32) (struct_init "lib::Pair" (type_args i64 u32) (i64 250) (u32 12)))
      (let c i64 (call "lib::fn:clamp_t" (type_args i64) (field (var p) first) (i64 0) (i64 100)))
      (ret (add (var c) (cast i64 (field (var p) second)))))))
)sexpr";

    auto init_res = TelosWorkspace::init(tmp.path, "generics_ws", "sexpr");
    CHECK(init_res.ok && init_res.workspace != nullptr);
    if (!init_res.ok) return;

    CHECK(write_file_atomic(tmp.path / "modules" / "lib.telos", kLibV1).ok);
    CHECK(write_file_atomic(tmp.path / "modules" / "app.telos", kAppSrc).ok);
    WorkspaceManifest m;
    m.schema_version = 1;
    m.workspace_name = "generics_ws";
    m.default_format = "sexpr";
    m.modules = {
        WorkspaceModuleEntry{"lib", "modules/lib.telos"},
        WorkspaceModuleEntry{"app", "modules/app.telos"},
    };
    CHECK(save_workspace_manifest_atomic(tmp.path, m).ok);

    auto open_res = TelosWorkspace::open(tmp.path);
    CHECK(open_res.ok && open_res.workspace != nullptr);
    if (!open_res.ok) return;
    auto& ws = *open_res.workspace;

    // 1. Cold verify: Z3 proves instantiated lib::fn:clamp_t<i64> inside app!
    const auto v1 = ws.verify(strict_vc_opts());
    if (!v1.ok) dump_diags(v1.diagnostics, "v6_ws_cold");
    CHECK(v1.ok && v1.verified.has_value());
    CHECK(v1.report.vc_checks_passed > 0);
    CHECK(v1.proof_cache_misses > 0);

    const std::string app_obj_key_v1 = ws.compute_obj_cache_key("app", "O2", "generic", {}, {});
    CHECK(!app_obj_key_v1.empty());

    // 2. Warm re-verify: 0 misses, all proof cache hits!
    const auto v1_warm = ws.verify(strict_vc_opts());
    CHECK(v1_warm.ok);
    CHECK(v1_warm.proof_cache_misses == 0);
    CHECK(v1_warm.proof_cache_hits > 0);

    // 3. Edit generic function BODY in `lib` -> MUST invalidate `lib` interface_sha256,
    //    mark `app` dirty, change `app`'s .o cache key, and trigger Z3 proof cache miss on `app`!
    CHECK(write_file_atomic(tmp.path / "modules" / "lib.telos", kLibV2).ok);
    const auto sync2 = ws.sync();
    CHECK(sync2.ok);
    CHECK(std::find(sync2.dirty_modules.begin(), sync2.dirty_modules.end(), "lib") !=
          sync2.dirty_modules.end());
    CHECK(std::find(sync2.dirty_modules.begin(), sync2.dirty_modules.end(), "app") !=
          sync2.dirty_modules.end());

    const std::string app_obj_key_v2 = ws.compute_obj_cache_key("app", "O2", "generic", {}, {});
    CHECK(!app_obj_key_v2.empty());
    CHECK(app_obj_key_v2 != app_obj_key_v1);

    const auto v2 = ws.verify(strict_vc_opts());
    if (!v2.ok) dump_diags(v2.diagnostics, "v6_ws_after_body_edit");
    CHECK(v2.ok);
    CHECK(v2.proof_cache_misses > 0);  // Monomorphized body in `app` was re-proved!

    // 4. Buggy generic function body edit in `lib` -> MUST fail Z3 verification in `app`!
    CHECK(write_file_atomic(tmp.path / "modules" / "lib.telos", kLibBuggy).ok);
    const auto sync_bug = ws.sync();
    CHECK(sync_bug.ok);
    const auto v_bug = ws.verify(strict_vc_opts());
    CHECK(!v_bug.ok);
    CHECK(v_bug.report.vc_checks_failed > 0);
}

void test_cdc_session_reset_and_calls_edges() {
    using namespace telos;
    TempDir tmp("cdc_session_calls");

    struct CapturingStore final : public IWorkspaceStore {
        std::unique_ptr<IWorkspaceStore> inner;
        std::vector<std::pair<std::string, std::string>> kvs;
        std::vector<WorkspaceCdcNode> nodes;
        std::vector<WorkspaceCdcEdge> edges;

        explicit CapturingStore(std::unique_ptr<IWorkspaceStore> s) : inner(std::move(s)) {}
        std::string backend_name() const override { return inner->backend_name(); }
        std::optional<FnProofCacheEntry> lookup(std::string_view key) const override {
            return inner->lookup(key);
        }
        void store(std::string_view key, const FnProofCacheEntry& entry) override {
            inner->store(key, entry);
        }
        std::optional<StoredWorkspaceMeta> load_meta() const override { return inner->load_meta(); }
        void save_meta(const StoredWorkspaceMeta& m) override { inner->save_meta(m); }
        std::optional<StoredModuleRecord> load_module(std::string_view n) const override {
            return inner->load_module(n);
        }
        std::vector<StoredModuleRecord> list_modules() const override {
            return inner->list_modules();
        }
        void save_module(const StoredModuleRecord& r) override { inner->save_module(r); }
        void remove_module(std::string_view n) override { inner->remove_module(n); }
        std::vector<StoredSymbolRecord> list_symbols() const override {
            return inner->list_symbols();
        }
        void replace_module_symbols(std::string_view n,
                                    const std::vector<StoredSymbolRecord>& s) override {
            inner->replace_module_symbols(n, s);
        }
        void remove_module_symbols(std::string_view n) override { inner->remove_module_symbols(n); }
        size_t count_proof_entries() const override { return inner->count_proof_entries(); }
        std::optional<StoredObjCacheRecord> load_obj_cache(std::string_view n) const override {
            return inner->load_obj_cache(n);
        }
        void save_obj_cache(const StoredObjCacheRecord& r) override { inner->save_obj_cache(r); }
        void remove_obj_cache(std::string_view n) override { inner->remove_obj_cache(n); }
        size_t count_obj_entries() const override { return inner->count_obj_entries(); }
        void replace_graph(const std::vector<StoredGraphNode>& n,
                           const std::vector<StoredGraphEdge>& e) override {
            inner->replace_graph(n, e);
        }
        size_t graph_node_count() const override { return inner->graph_node_count(); }
        size_t graph_edge_count() const override { return inner->graph_edge_count(); }
        bool is_cdc_enabled() const override { return true; }
        std::string cdc_endpoint() const override { return "inproc://test"; }
        void publish_cdc_node(const WorkspaceCdcNode& node) override { nodes.push_back(node); }
        void publish_cdc_edge(const WorkspaceCdcEdge& edge) override { edges.push_back(edge); }
        void publish_cdc_kv(std::string_view k, std::string_view p) override {
            kvs.emplace_back(std::string(k), std::string(p));
        }
        void flush() override { inner->flush(); }
    };

    const std::string kCoreSrc = R"sexpr((module "core"
  (fn "fn:leaf" (name "leaf") (export_c false) (vis private) (params (x i64)) (ret i64) (effects pure)
    (body (ret (var x))))
  (fn "fn:api" (name "api") (export_c true) (vis public) (params (x i64)) (ret i64) (effects pure)
    (body (ret (call "fn:leaf" (var x))))))
)sexpr";

    const std::string kAppSrc = R"sexpr((module "app"
  (import "core")
  (fn "fn:main" (name "main") (export_c true) (vis public) (params) (ret i64) (effects pure)
    (body (ret (call "core::fn:api" (i64 42))))))
)sexpr";

    auto init_res = TelosWorkspace::init(tmp.path, "cdc_ws", "sexpr");
    CHECK(init_res.ok);
    CHECK(write_file_atomic(tmp.path / "modules" / "core.telos", kCoreSrc).ok);
    CHECK(write_file_atomic(tmp.path / "modules" / "app.telos", kAppSrc).ok);
    WorkspaceManifest m;
    m.schema_version = 1;
    m.workspace_name = "cdc_ws";
    m.default_format = "sexpr";
    m.modules = {
        WorkspaceModuleEntry{"core", "modules/core.telos"},
        WorkspaceModuleEntry{"app", "modules/app.telos"},
    };
    CHECK(save_workspace_manifest_atomic(tmp.path, m).ok);

    auto raw_store = make_l3kvg_workspace_store(tmp.path / ".telos_ws" / "l3kvg");
    CHECK(raw_store.ok && raw_store.store != nullptr);
    auto cap = std::make_unique<CapturingStore>(std::move(raw_store.store));
    auto* cap_ptr = cap.get();

    auto open_res = TelosWorkspace::open_with_store(tmp.path, std::move(cap));
    CHECK(open_res.ok && open_res.workspace != nullptr);
    if (!open_res.ok) return;

    const auto ver = open_res.workspace->verify(strict_vc_opts());
    CHECK(ver.ok);

    // Must emit telos:ws:session with reset:true and workspace name
    bool saw_session = false;
    for (const auto& [k, v] : cap_ptr->kvs) {
        if (k == "telos:ws:session" && v.find("\"workspace\":\"cdc_ws\"") != std::string::npos &&
            v.find("\"reset\":true") != std::string::npos) {
            saw_session = true;
        }
    }
    CHECK(saw_session);

    // Must emit Level-0 IMPORTS edge and Level-1 intra-module + cross-module CALLS edges
    bool saw_imports = false;
    bool saw_intra_call = false;
    bool saw_cross_call = false;
    for (const auto& e : cap_ptr->edges) {
        if (e.label == "IMPORTS" && e.source == "mod:core" && e.target == "mod:app") {
            saw_imports = true;
        }
        if (e.label == "CALLS" && e.source == "fn:core:fn:api" && e.target == "fn:core:fn:leaf") {
            saw_intra_call = true;
        }
        if (e.label == "CALLS" && e.source == "fn:app:fn:main" && e.target == "fn:core:fn:api") {
            saw_cross_call = true;
        }
    }
    CHECK(saw_imports);
    CHECK(saw_intra_call);
    CHECK(saw_cross_call);
}

}  // namespace

int main() {
    test_init_and_gitignore();
    test_patch_commit_and_reopen_persistence();
    test_cold_start_git_rebuild();
    test_body_edit_vs_interface_edit_invalidation();
    test_transactional_rollback();
    test_transactional_run_refactor_all_6_ops();
    test_obj_cache_and_path_traversal();
    test_sync_fail_closed_and_patch_autosync();
    test_stage2_hardening_regressions();
    test_cross_workspace_dependencies_and_lockfile();
    test_v6_cross_module_generics_and_cache_invalidation();
    test_cdc_session_reset_and_calls_edges();

    std::cout << "test_telos_workspace: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
