#include "telos/ir.hpp"
#include "telos/module_index.hpp"
#include "telos/refactor.hpp"
#include "telos/verifier.hpp"

#include <algorithm>
#include <iostream>
#include <string>
#include <string_view>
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

bool has_diag_code(const std::vector<dendron::synth::RepairDiagnostic>& diags,
                   std::string_view code) {
    return std::any_of(diags.begin(), diags.end(),
                       [&](const auto& d) { return d.code == code; });
}

bool contains_str(const std::vector<std::string>& v, std::string_view s) {
    return std::find(v.begin(), v.end(), s) != v.end();
}

const telos::TelosModule* find_mod(const std::vector<telos::TelosModule>& mods,
                                   std::string_view name) {
    for (const auto& m : mods) {
        if (m.module_name == name) return &m;
    }
    return nullptr;
}

const telos::FuncDecl* find_fn(const telos::TelosModule& mod, std::string_view id) {
    for (const auto& f : mod.functions) {
        if (f.id == id) return &f;
    }
    return nullptr;
}

const telos::GlobalDecl* find_global(const telos::TelosModule& mod, std::string_view id) {
    for (const auto& g : mod.globals) {
        if (g.id == id) return &g;
    }
    return nullptr;
}

const telos::StructDecl* find_struct(const telos::TelosModule& mod, std::string_view name) {
    for (const auto& s : mod.structs) {
        if (s.name == name) return &s;
    }
    return nullptr;
}

const telos::EnumDecl* find_enum(const telos::TelosModule& mod, std::string_view name) {
    for (const auto& e : mod.enums) {
        if (e.name == name) return &e;
    }
    return nullptr;
}

void dump_diags(const std::vector<dendron::synth::RepairDiagnostic>& diags,
                std::string_view label) {
    for (const auto& d : diags) {
        std::cerr << "  [" << label << "] " << d.code << " @ " << d.json_path << ": " << d.message
                  << "\n";
    }
}

telos::TelosVerifyOptions default_ws_opts() {
    telos::TelosVerifyOptions opts;
    opts.strict_dead_code = false;
    opts.strict_overflow_checks = false;
    opts.strict_tautological_ensures = false;
    return opts;
}

// ============================================================================
// Test 1: rename_symbol across 3 modules (fn, struct, enum, global) + guards
// ============================================================================

void test_rename_symbol_cross_module_and_guards() {
    using namespace telos;

    TelosModule core;
    core.ir_version = 5;
    core.module_name = "core";

    StructDecl pt;
    pt.name = "Point";
    pt.visibility = Visibility::Public;
    pt.fields.push_back(FieldDecl{"x", TelosType{TypeKind::I32}});
    pt.fields.push_back(FieldDecl{"y", TelosType{TypeKind::I32}});
    core.structs.push_back(pt);

    EnumDecl tag;
    tag.name = "Tag";
    tag.visibility = Visibility::Public;
    tag.variants.push_back(VariantDecl{"A", TelosType{TypeKind::I32}});
    tag.variants.push_back(VariantDecl{"B", std::nullopt});
    core.enums.push_back(tag);

    GlobalDecl cnt;
    cnt.id = "g:counter";
    cnt.name = "counter";
    cnt.type = TelosType::make_atomic(TelosType{TypeKind::I64});
    cnt.init = Expr::make_i64(0);
    cnt.visibility = Visibility::Public;
    core.globals.push_back(cnt);

    // Public fn:helper(x: i32) -> i32 (uses Point and g:counter)
    FuncDecl helper;
    helper.id = "fn:helper";
    helper.name = "helper";
    helper.visibility = Visibility::Public;
    helper.visibility_explicit = true;
    helper.effects = EffectBits::Lock;
    helper.params.push_back(ParamDecl{"x", TelosType{TypeKind::I32}});
    helper.ret_type = TelosType{TypeKind::I32};
    helper.body.push_back(Stmt::Let{
        "p", TelosType::make_struct("Point"),
        Expr::make_struct_init("Point", {Expr::make_var("x"), Expr::make_i32(1)})});
    helper.body.push_back(Stmt::Let{
        "n", TelosType{TypeKind::I64},
        Expr::make_atomic_load(Expr::make_var("counter"), MemoryOrder::Acquire)});
    helper.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Add,
                          Expr::make_field_get(Expr::make_var("p"), "x"),
                          Expr::make_cast(TelosType{TypeKind::I32}, Expr::make_var("n")))});
    core.functions.push_back(helper);

    // Function taking Point by value (tests Struct type rewriting in params + contracts)
    FuncDecl use_pt;
    use_pt.id = "fn:use_pt";
    use_pt.name = "use_pt";
    use_pt.visibility = Visibility::Public;
    use_pt.visibility_explicit = true;
    use_pt.params.push_back(ParamDecl{"p", TelosType::make_struct("Point")});
    use_pt.ret_type = TelosType{TypeKind::I32};
    use_pt.body.push_back(Stmt::Return{Expr::make_field_get(Expr::make_var("p"), "x")});
    core.functions.push_back(use_pt);

    // Function with a local variable `counter` shadowing global `counter`
    FuncDecl shadow_fn;
    shadow_fn.id = "fn:shadow_test";
    shadow_fn.name = "shadow_test";
    shadow_fn.visibility = Visibility::Public;
    shadow_fn.visibility_explicit = true;
    shadow_fn.params.push_back(ParamDecl{"counter", TelosType{TypeKind::I32}});
    shadow_fn.ret_type = TelosType{TypeKind::I32};
    shadow_fn.body.push_back(Stmt::Return{Expr::make_var("counter")});
    core.functions.push_back(shadow_fn);

    FuncDecl c_api;
    c_api.id = "fn:c_api";
    c_api.name = "c_api";
    c_api.export_c = true;
    c_api.visibility = Visibility::Public;
    c_api.visibility_explicit = true;
    c_api.ret_type = TelosType{TypeKind::I32};
    c_api.body.push_back(Stmt::Return{Expr::make_i32(7)});
    core.functions.push_back(c_api);

    TestDecl t_core;
    t_core.id = "test:core_helper";
    t_core.target_fn_id = "fn:helper";
    t_core.args.push_back(Expr::make_i32(3));
    t_core.expected_ret = Expr::make_i32(3);
    core.tests.push_back(t_core);

    // Module `mid`: selective import of core as alias "c"
    TelosModule mid;
    mid.ir_version = 5;
    mid.module_name = "mid";
    mid.imports.push_back(
        ImportDecl{"core", "c", {"fn:helper", "fn:use_pt", "struct:Point", "enum:Tag", "g:counter"}});

    FuncDecl mid_fn;
    mid_fn.id = "fn:mid_run";
    mid_fn.name = "mid_run";
    mid_fn.visibility = Visibility::Public;
    mid_fn.visibility_explicit = true;
    mid_fn.effects = EffectBits::Lock;
    mid_fn.params.push_back(ParamDecl{"v", TelosType{TypeKind::I32}});
    mid_fn.ret_type = TelosType{TypeKind::I32};
    mid_fn.body.push_back(Stmt::Let{
        "pt", TelosType::make_struct("c::Point"),
        Expr::make_struct_init("c::Point", {Expr::make_var("v"), Expr::make_i32(1)})});
    mid_fn.body.push_back(Stmt::Let{
        "px", TelosType{TypeKind::I32}, Expr::make_call("c::fn:use_pt", {Expr::make_var("pt")})});
    mid_fn.body.push_back(Stmt::Let{
        "tg", TelosType::make_enum("c::Tag"),
        Expr::make_enum_init("c::Tag", "A", Expr::make_var("px"))});
    mid_fn.body.push_back(Stmt::AtomicStore{
        Expr::make_var("c::counter"), Expr::make_i64(2), MemoryOrder::Release});
    mid_fn.body.push_back(Stmt::Let{"out", TelosType{TypeKind::I32}, Expr::make_i32(0)});
    {
        MatchArm arm_a{
            "A", std::string("a_val"),
            {Stmt::Assign{"out", Expr::make_binary(BinaryOp::Add, Expr::make_var("a_val"),
                                                   Expr::make_call("c::fn:helper",
                                                                   {Expr::make_var("px")}))}}};
        MatchArm arm_b{"B", std::nullopt, {Stmt::Assign{"out", Expr::make_i32(0)}}};
        mid_fn.body.push_back(Stmt::make_match(Expr::make_var("tg"), {arm_a, arm_b}));
    }
    mid_fn.body.push_back(Stmt::Return{Expr::make_var("out")});
    mid.functions.push_back(mid_fn);

    // Module `app`: wildcard import of core and mid
    TelosModule app;
    app.ir_version = 5;
    app.module_name = "app";
    app.imports.push_back(ImportDecl{"core", "core", {}});
    app.imports.push_back(ImportDecl{"mid", "mid", {}});

    FuncDecl main_fn;
    main_fn.id = "fn:main";
    main_fn.name = "main";
    main_fn.export_c = true;
    main_fn.visibility = Visibility::Public;
    main_fn.visibility_explicit = true;
    main_fn.effects = EffectBits::Lock;
    main_fn.ret_type = TelosType{TypeKind::I32};
    main_fn.body.push_back(Stmt::Let{
        "p", TelosType::make_struct("core::Point"),
        Expr::make_struct_init("core::Point", {Expr::make_i32(10), Expr::make_i32(20)})});
    main_fn.body.push_back(Stmt::Let{
        "a", TelosType{TypeKind::I32},
        Expr::make_call("core::fn:helper", {Expr::make_field_get(Expr::make_var("p"), "x")})});
    main_fn.body.push_back(Stmt::Let{
        "b", TelosType{TypeKind::I32},
        Expr::make_call("mid::fn:mid_run", {Expr::make_var("a")})});
    main_fn.body.push_back(Stmt::Return{Expr::make_var("b")});
    app.functions.push_back(main_fn);

    TestDecl t_app;
    t_app.id = "test:app_core_helper";
    t_app.target_fn_id = "core::fn:helper";
    t_app.args.push_back(Expr::make_i32(5));
    t_app.expected_ret = Expr::make_i32(5);
    app.tests.push_back(t_app);

    std::vector<TelosModule> ws = {core, mid, app};
    {
        const auto v0 = TelosVerifier::verify_workspace(ws, default_ws_opts());
        if (!v0.ok) dump_diags(v0.diagnostics, "rename_base");
        CHECK(v0.ok);
    }

    // 1a. Fail-closed: reject export_c rename without allow_export_c_rename
    {
        RenameSymbolRequest req;
        req.module_name = "core";
        req.symbol_id_or_name = "fn:c_api";
        req.new_id = "fn:c_api_v2";
        req.new_name = "c_api_v2";
        req.allow_export_c_rename = false;
        const auto r = TelosRefactorEngine::rename_symbol(ws, req);
        CHECK(!r.ok);
        CHECK(has_diag_code(r.diagnostics, "RefactorPreconditionFailed"));
    }

    // 1b. Allow export_c rename when explicitly opted in
    {
        RenameSymbolRequest req;
        req.module_name = "core";
        req.symbol_id_or_name = "fn:c_api";
        req.new_id = "fn:c_api_v2";
        req.new_name = "c_api_v2";
        req.allow_export_c_rename = true;
        const auto r = TelosRefactorEngine::rename_symbol(ws, req);
        CHECK(r.ok);
        const auto patched = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(patched, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "rename_export_c");
        CHECK(v.ok);
        CHECK(find_fn(*find_mod(patched, "core"), "fn:c_api_v2") != nullptr);
    }

    // 1c. Fail-closed: reject collision with existing symbol + invalid identifier + global capture
    {
        RenameSymbolRequest req;
        req.module_name = "core";
        req.symbol_id_or_name = "fn:helper";
        req.new_id = "fn:shadow_test";
        req.new_name = "shadow_test";
        const auto r = TelosRefactorEngine::rename_symbol(ws, req);
        CHECK(!r.ok);
        CHECK(has_diag_code(r.diagnostics, "SymbolCollision"));
    }
    {
        RenameSymbolRequest req;
        req.module_name = "core";
        req.symbol_id_or_name = "fn:helper";
        req.new_id = "fn:1bad";
        req.new_name = "1bad";
        const auto r = TelosRefactorEngine::rename_symbol(ws, req);
        CHECK(!r.ok);
        CHECK(has_diag_code(r.diagnostics, "RefactorPreconditionFailed"));
    }
    {
        // Renaming global `counter` -> `p` would be captured by local `let p: Point` in fn:helper!
        RenameSymbolRequest req;
        req.module_name = "core";
        req.symbol_id_or_name = "g:counter";
        req.new_id = "g:p";
        req.new_name = "p";
        const auto r = TelosRefactorEngine::rename_symbol(ws, req);
        CHECK(!r.ok);
        CHECK(has_diag_code(r.diagnostics, "SymbolCollision"));
    }

    // 1d. Rename fn:helper -> fn:compute_pt across all 3 modules
    {
        RenameSymbolRequest req;
        req.module_name = "core";
        req.symbol_id_or_name = "fn:helper";
        req.new_id = "fn:compute_pt";
        req.new_name = "compute_pt";
        const auto r = TelosRefactorEngine::rename_symbol(ws, req);
        if (!r.ok) dump_diags(r.diagnostics, "rename_fn");
        CHECK(r.ok);
        ws = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(ws, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_rename_fn");
        CHECK(v.ok);
        CHECK(find_fn(*find_mod(ws, "core"), "fn:compute_pt") != nullptr);
        CHECK(find_fn(*find_mod(ws, "core"), "fn:helper") == nullptr);
        CHECK(find_mod(ws, "core")->tests[0].target_fn_id == "fn:compute_pt");
        CHECK(find_mod(ws, "app")->tests[0].target_fn_id == "core::fn:compute_pt");
        CHECK(contains_str(find_mod(ws, "mid")->imports[0].symbols, "fn:compute_pt"));
    }

    // 1e. Rename struct Point -> Vec2 across all 3 modules
    {
        RenameSymbolRequest req;
        req.module_name = "core";
        req.symbol_id_or_name = "Point";
        req.new_name = "Vec2";
        const auto r = TelosRefactorEngine::rename_symbol(ws, req);
        if (!r.ok) dump_diags(r.diagnostics, "rename_struct");
        CHECK(r.ok);
        ws = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(ws, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_rename_struct");
        CHECK(v.ok);
        CHECK(find_struct(*find_mod(ws, "core"), "Vec2") != nullptr);
        CHECK(find_struct(*find_mod(ws, "core"), "Point") == nullptr);
        CHECK(contains_str(find_mod(ws, "mid")->imports[0].symbols, "struct:Vec2"));
    }

    // 1f. Rename enum Tag -> Kind across all 3 modules
    {
        RenameSymbolRequest req;
        req.module_name = "core";
        req.symbol_id_or_name = "Tag";
        req.new_name = "Kind";
        const auto r = TelosRefactorEngine::rename_symbol(ws, req);
        if (!r.ok) dump_diags(r.diagnostics, "rename_enum");
        CHECK(r.ok);
        ws = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(ws, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_rename_enum");
        CHECK(v.ok);
        CHECK(find_enum(*find_mod(ws, "core"), "Kind") != nullptr);
        CHECK(contains_str(find_mod(ws, "mid")->imports[0].symbols, "enum:Kind"));
    }

    // 1g. Rename global g:counter -> g:total_ops across all 3 modules; shadowed param stays "counter"
    {
        RenameSymbolRequest req;
        req.module_name = "core";
        req.symbol_id_or_name = "g:counter";
        req.new_id = "g:total_ops";
        req.new_name = "total_ops";
        const auto r = TelosRefactorEngine::rename_symbol(ws, req);
        if (!r.ok) dump_diags(r.diagnostics, "rename_global");
        CHECK(r.ok);
        ws = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(ws, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_rename_global");
        CHECK(v.ok);
        CHECK(find_global(*find_mod(ws, "core"), "g:total_ops") != nullptr);
        CHECK(find_global(*find_mod(ws, "core"), "g:counter") == nullptr);
        CHECK(contains_str(find_mod(ws, "mid")->imports[0].symbols, "g:total_ops"));
        const auto* sfn = find_fn(*find_mod(ws, "core"), "fn:shadow_test");
        CHECK(sfn != nullptr);
        if (sfn != nullptr) {
            CHECK(sfn->params[0].name == "counter");
            const auto* ret = std::get_if<Stmt::Return>(&sfn->body[0].node);
            CHECK(ret != nullptr && ret->value.has_value());
            if (ret && ret->value) {
                const auto* var = std::get_if<Expr::Var>(&ret->value->node);
                CHECK(var != nullptr && var->name == "counter");
            }
        }
    }
}

// ============================================================================
// Test 2: move_symbol across modules + auto-ImportDecl + upstream + cycle guard
// ============================================================================

void test_move_symbol_and_cycle_guard() {
    using namespace telos;

    // Upstream module `up` providing fn:up_const() -> i32
    TelosModule up;
    up.ir_version = 5;
    up.module_name = "up";
    FuncDecl up_fn;
    up_fn.id = "fn:up_const";
    up_fn.name = "up_const";
    up_fn.visibility = Visibility::Public;
    up_fn.visibility_explicit = true;
    up_fn.ret_type = TelosType{TypeKind::I32};
    up_fn.body.push_back(Stmt::Return{Expr::make_i32(4)});
    up.functions.push_back(up_fn);

    // mod_a imports `up` and defines Config (Private), fn:base_offset (Private), g:shared_flag, fn:compute (Public)
    TelosModule mod_a;
    mod_a.ir_version = 5;
    mod_a.module_name = "mod_a";
    mod_a.imports.push_back(ImportDecl{"up", "u", {}});

    StructDecl cfg;
    cfg.name = "Config";
    cfg.visibility = Visibility::Private;
    cfg.fields.push_back(FieldDecl{"scale", TelosType{TypeKind::I32}});
    mod_a.structs.push_back(cfg);

    GlobalDecl sflag;
    sflag.id = "g:shared_flag";
    sflag.name = "shared_flag";
    sflag.type = TelosType::make_atomic(TelosType{TypeKind::I32});
    sflag.init = Expr::make_i32(1);
    sflag.visibility = Visibility::Public;
    mod_a.globals.push_back(sflag);

    FuncDecl base_off;
    base_off.id = "fn:base_offset";
    base_off.name = "base_offset";
    base_off.visibility = Visibility::Private;
    base_off.visibility_explicit = true;
    base_off.ret_type = TelosType{TypeKind::I32};
    base_off.body.push_back(Stmt::Return{Expr::make_i32(10)});
    mod_a.functions.push_back(base_off);

    FuncDecl compute;
    compute.id = "fn:compute";
    compute.name = "compute";
    compute.visibility = Visibility::Public;
    compute.visibility_explicit = true;
    compute.params.push_back(ParamDecl{"x", TelosType{TypeKind::I32}});
    compute.ret_type = TelosType{TypeKind::I32};
    compute.body.push_back(Stmt::Let{
        "c", TelosType::make_struct("Config"),
        Expr::make_struct_init("Config", {Expr::make_i32(2)})});
    compute.body.push_back(Stmt::Let{
        "off", TelosType{TypeKind::I32}, Expr::make_call("fn:base_offset", {})});
    compute.body.push_back(Stmt::Let{
        "uc", TelosType{TypeKind::I32}, Expr::make_call("u::fn:up_const", {})});
    compute.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Add,
                          Expr::make_binary(BinaryOp::Mul, Expr::make_var("x"),
                                            Expr::make_field_get(Expr::make_var("c"), "scale")),
                          Expr::make_binary(BinaryOp::Add, Expr::make_var("off"),
                                            Expr::make_var("uc")))});
    mod_a.functions.push_back(compute);

    TelosModule mod_b;
    mod_b.ir_version = 5;
    mod_b.module_name = "mod_b";
    FuncDecl unrel;
    unrel.id = "fn:unrelated";
    unrel.name = "unrelated";
    unrel.visibility = Visibility::Public;
    unrel.visibility_explicit = true;
    unrel.ret_type = TelosType{TypeKind::I32};
    unrel.body.push_back(Stmt::Return{Expr::make_i32(1)});
    mod_b.functions.push_back(unrel);

    TelosModule mod_c;
    mod_c.ir_version = 5;
    mod_c.module_name = "mod_c";
    mod_c.imports.push_back(ImportDecl{"mod_a", "a", {"fn:compute", "g:shared_flag"}});
    FuncDecl main_fn;
    main_fn.id = "fn:main";
    main_fn.name = "main";
    main_fn.export_c = true;
    main_fn.visibility = Visibility::Public;
    main_fn.visibility_explicit = true;
    main_fn.effects = EffectBits::Lock;
    main_fn.ret_type = TelosType{TypeKind::I32};
    main_fn.body.push_back(Stmt::Let{
        "fl", TelosType{TypeKind::I32},
        Expr::make_atomic_load(Expr::make_var("a::shared_flag"), MemoryOrder::Acquire)});
    main_fn.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Add,
                          Expr::make_call("a::fn:compute", {Expr::make_i32(5)}),
                          Expr::make_var("fl"))});
    mod_c.functions.push_back(main_fn);

    std::vector<TelosModule> ws = {up, mod_a, mod_b, mod_c};
    CHECK(TelosVerifier::verify_workspace(ws, default_ws_opts()).ok);

    // 2a. Move fn:compute from mod_a -> mod_b (pulls upstream `up` import + promotes local Config/base_offset)
    {
        MoveSymbolRequest req{"mod_a", "mod_b", "fn:compute"};
        const auto r = TelosRefactorEngine::move_symbol(ws, req);
        if (!r.ok) dump_diags(r.diagnostics, "move_compute");
        CHECK(r.ok);
        ws = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(ws, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_move_compute");
        CHECK(v.ok);
        CHECK(find_fn(*find_mod(ws, "mod_a"), "fn:compute") == nullptr);
        CHECK(find_fn(*find_mod(ws, "mod_b"), "fn:compute") != nullptr);
        CHECK(find_struct(*find_mod(ws, "mod_a"), "Config")->visibility == Visibility::Public);
        CHECK(find_fn(*find_mod(ws, "mod_a"), "fn:base_offset")->visibility == Visibility::Public);
    }

    // 2b. Move struct Config from mod_a -> mod_b (unqualifies Config inside mod_b!)
    {
        MoveSymbolRequest req{"mod_a", "mod_b", "Config"};
        const auto r = TelosRefactorEngine::move_symbol(ws, req);
        if (!r.ok) dump_diags(r.diagnostics, "move_config");
        CHECK(r.ok);
        ws = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(ws, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_move_config");
        CHECK(v.ok);
        CHECK(find_struct(*find_mod(ws, "mod_a"), "Config") == nullptr);
        CHECK(find_struct(*find_mod(ws, "mod_b"), "Config") != nullptr);
    }

    // 2c. Move GlobalDecl g:shared_flag from mod_a -> mod_b (rewrites mod_c!)
    {
        MoveSymbolRequest req{"mod_a", "mod_b", "g:shared_flag"};
        const auto r = TelosRefactorEngine::move_symbol(ws, req);
        if (!r.ok) dump_diags(r.diagnostics, "move_global");
        CHECK(r.ok);
        ws = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(ws, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_move_global");
        CHECK(v.ok);
        CHECK(find_global(*find_mod(ws, "mod_a"), "g:shared_flag") == nullptr);
        CHECK(find_global(*find_mod(ws, "mod_b"), "g:shared_flag") != nullptr);
    }

    // 2d. Fail-closed destination collision rejection
    {
        TelosModule mb = *find_mod(ws, "mod_b");
        FuncDecl dup;
        dup.id = "fn:base_offset";
        dup.name = "base_offset";
        dup.visibility = Visibility::Private;
        dup.ret_type = TelosType{TypeKind::I32};
        dup.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mb.functions.push_back(dup);
        std::vector<TelosModule> col_ws = {
            *find_mod(ws, "up"), *find_mod(ws, "mod_a"), mb, *find_mod(ws, "mod_c")};
        const auto r = TelosRefactorEngine::move_symbol(col_ws, {"mod_a", "mod_b", "fn:base_offset"});
        CHECK(!r.ok);
        CHECK(has_diag_code(r.diagnostics, "SymbolCollision"));
    }

    // 2e. Fail-closed CircularModuleImport rejection:
    //     mod_c imports mod_b which imports mod_a. Adding a caller in mod_a calling fn:base_offset,
    //     then moving fn:base_offset -> mod_c would create cycle mod_a -> mod_c -> mod_b -> mod_a!
    {
        TelosModule ma = *find_mod(ws, "mod_a");
        FuncDecl caller;
        caller.id = "fn:local_user";
        caller.name = "local_user";
        caller.visibility = Visibility::Private;
        caller.ret_type = TelosType{TypeKind::I32};
        caller.body.push_back(Stmt::Return{Expr::make_call("fn:base_offset", {})});
        ma.functions.push_back(caller);

        std::vector<TelosModule> cyc_ws = {
            *find_mod(ws, "up"), ma, *find_mod(ws, "mod_b"), *find_mod(ws, "mod_c")};
        CHECK(TelosVerifier::verify_workspace(cyc_ws, default_ws_opts()).ok);

        MoveSymbolRequest req{"mod_a", "mod_c", "fn:base_offset"};
        const auto r = TelosRefactorEngine::move_symbol(cyc_ws, req);
        CHECK(!r.ok);
        CHECK(has_diag_code(r.diagnostics, "CircularModuleImport"));
    }
}

// ============================================================================
// Test 3: extract_function (0 live-out void, 1 let live-out, 1 mutated live-out, guards)
// ============================================================================

void test_extract_function() {
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 5;
    mod.module_name = "calc";

    GlobalDecl g;
    g.id = "g:bias";
    g.name = "bias";
    g.type = TelosType::make_atomic(TelosType{TypeKind::I32});
    g.init = Expr::make_i32(3);
    g.visibility = Visibility::Private;
    mod.globals.push_back(g);

    // 1 mutated pre-existing live-out + Lock effect
    FuncDecl pipe;
    pipe.id = "fn:pipeline";
    pipe.name = "pipeline";
    pipe.export_c = true;
    pipe.visibility = Visibility::Public;
    pipe.visibility_explicit = true;
    pipe.effects = EffectBits::Lock;
    pipe.params.push_back(ParamDecl{"a", TelosType{TypeKind::I32}});
    pipe.params.push_back(ParamDecl{"b", TelosType{TypeKind::I32}});
    pipe.ret_type = TelosType{TypeKind::I32};
    pipe.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_var("a")});
    pipe.body.push_back(Stmt::Let{
        "loaded", TelosType{TypeKind::I32},
        Expr::make_atomic_load(Expr::make_var("bias"), MemoryOrder::Acquire)});
    pipe.body.push_back(Stmt::Assign{
        "acc", Expr::make_binary(BinaryOp::Add,
                                 Expr::make_binary(BinaryOp::Add, Expr::make_var("acc"),
                                                   Expr::make_var("b")),
                                 Expr::make_var("loaded"))});
    pipe.body.push_back(Stmt::Return{Expr::make_var("acc")});
    mod.functions.push_back(pipe);

    // 0 live-out (void side-effecting store) + 1 newly-declared live-out (`res_val`)
    FuncDecl side_fn;
    side_fn.id = "fn:side_and_let";
    side_fn.name = "side_and_let";
    side_fn.export_c = true;
    side_fn.visibility = Visibility::Public;
    side_fn.visibility_explicit = true;
    side_fn.effects = EffectBits::Lock;
    side_fn.params.push_back(ParamDecl{"x", TelosType{TypeKind::I32}});
    side_fn.ret_type = TelosType{TypeKind::I32};
    side_fn.body.push_back(Stmt::AtomicStore{
        Expr::make_var("bias"), Expr::make_var("x"), MemoryOrder::Release});
    side_fn.body.push_back(Stmt::Let{
        "res_val", TelosType{TypeKind::I32},
        Expr::make_binary(BinaryOp::Mul, Expr::make_var("x"), Expr::make_i32(2))});
    side_fn.body.push_back(Stmt::Return{Expr::make_var("res_val")});
    mod.functions.push_back(side_fn);

    // >= 2 mutated live-out locals for fail-closed test
    FuncDecl multi;
    multi.id = "fn:multi_out";
    multi.name = "multi_out";
    multi.export_c = true;
    multi.visibility = Visibility::Public;
    multi.visibility_explicit = true;
    multi.params.push_back(ParamDecl{"x", TelosType{TypeKind::I32}});
    multi.ret_type = TelosType{TypeKind::I32};
    multi.body.push_back(Stmt::Let{"u", TelosType{TypeKind::I32}, Expr::make_var("x")});
    multi.body.push_back(Stmt::Let{"v", TelosType{TypeKind::I32}, Expr::make_var("x")});
    multi.body.push_back(Stmt::Assign{
        "u", Expr::make_binary(BinaryOp::Add, Expr::make_var("u"), Expr::make_i32(1))});
    multi.body.push_back(Stmt::Assign{
        "v", Expr::make_binary(BinaryOp::Add, Expr::make_var("v"), Expr::make_i32(2))});
    multi.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Add, Expr::make_var("u"), Expr::make_var("v"))});
    mod.functions.push_back(multi);

    std::vector<TelosModule> ws = {mod};
    CHECK(TelosVerifier::verify_workspace(ws, default_ws_opts()).ok);

    // 3a. 1 mutated live-out + 2 free inputs + Lock effect
    {
        ExtractFunctionRequest req{"calc", "fn:pipeline", 1, 3, "fn:step", "step"};
        const auto r = TelosRefactorEngine::extract_function(ws, req);
        if (!r.ok) dump_diags(r.diagnostics, "extract_step");
        CHECK(r.ok);
        const auto patched = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(patched, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_extract");
        CHECK(v.ok);

        const auto* step = find_fn(*find_mod(patched, "calc"), "fn:step");
        CHECK(step != nullptr);
        if (step != nullptr) {
            CHECK(step->visibility == Visibility::Private);
            CHECK(step->params.size() == 2);
            CHECK(step->ret_type == TelosType{TypeKind::I32});
            CHECK((step->effects & EffectBits::Lock) != 0);
        }
        const auto* updated_pipe = find_fn(*find_mod(patched, "calc"), "fn:pipeline");
        CHECK(updated_pipe != nullptr && updated_pipe->body.size() == 3);
    }

    // 3b. 0 live-out -> void helper + Stmt::ExprStmt(Call)
    {
        ExtractFunctionRequest req{"calc", "fn:side_and_let", 0, 1, "fn:store_bias", "store_bias"};
        const auto r = TelosRefactorEngine::extract_function(ws, req);
        if (!r.ok) dump_diags(r.diagnostics, "extract_void");
        CHECK(r.ok);
        const auto patched = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(patched, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_extract_void");
        CHECK(v.ok);
        const auto* h = find_fn(*find_mod(patched, "calc"), "fn:store_bias");
        CHECK(h != nullptr && h->ret_type == TelosType{TypeKind::Void});
        CHECK(h != nullptr && (h->effects & EffectBits::Lock) != 0);
    }

    // 3c. 1 newly-declared live-out (`let res_val`) -> Stmt::Let from Call
    {
        ExtractFunctionRequest req{"calc", "fn:side_and_let", 1, 2, "fn:dbl", "dbl"};
        const auto r = TelosRefactorEngine::extract_function(ws, req);
        if (!r.ok) dump_diags(r.diagnostics, "extract_let");
        CHECK(r.ok);
        const auto patched = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(patched, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_extract_let");
        CHECK(v.ok);
        const auto* h = find_fn(*find_mod(patched, "calc"), "fn:dbl");
        CHECK(h != nullptr && h->ret_type == TelosType{TypeKind::I32} && h->effects == EffectBits::Pure);
    }

    // 3c2. Conditional mutation (`if (flag) { acc = 10; }`) passes `acc` as input param so else path stays initialized!
    {
        TelosModule cm = mod;
        FuncDecl cond_fn;
        cond_fn.id = "fn:cond_upd";
        cond_fn.name = "cond_upd";
        cond_fn.export_c = true;
        cond_fn.visibility = Visibility::Public;
        cond_fn.visibility_explicit = true;
        cond_fn.params.push_back(ParamDecl{"flag", TelosType{TypeKind::Bool}});
        cond_fn.ret_type = TelosType{TypeKind::I32};
        cond_fn.body.push_back(Stmt::Let{"acc", TelosType{TypeKind::I32}, Expr::make_i32(5)});
        cond_fn.body.push_back(Stmt::If{
            Expr::make_var("flag"),
            {Stmt::Assign{"acc", Expr::make_i32(10)}},
            {}});
        cond_fn.body.push_back(Stmt::Return{Expr::make_var("acc")});
        cm.functions.push_back(cond_fn);

        const auto r = TelosRefactorEngine::extract_function(
            {cm}, {"calc", "fn:cond_upd", 1, 2, "fn:maybe_set", "maybe_set"});
        if (!r.ok) dump_diags(r.diagnostics, "extract_cond_mut");
        CHECK(r.ok);
        const auto patched = apply_workspace_patch_in_memory({cm}, r.patch);
        const auto v = TelosVerifier::verify_workspace(patched, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_extract_cond_mut");
        CHECK(v.ok);
        const auto* h = find_fn(*find_mod(patched, "calc"), "fn:maybe_set");
        CHECK(h != nullptr && h->params.size() == 2);  // both `flag` and `acc`!
    }

    // 3d. Fail-closed: mid-slice Return rejected
    {
        ExtractFunctionRequest req{"calc", "fn:pipeline", 2, 4, "fn:bad_ret", "bad_ret"};
        const auto r = TelosRefactorEngine::extract_function(ws, req);
        CHECK(!r.ok);
        CHECK(has_diag_code(r.diagnostics, "RefactorPreconditionFailed"));
    }

    // 3e. Fail-closed: >= 2 live-out mutated locals rejected
    {
        ExtractFunctionRequest req{"calc", "fn:multi_out", 2, 4, "fn:bad_multi", "bad_multi"};
        const auto r = TelosRefactorEngine::extract_function(ws, req);
        CHECK(!r.ok);
        CHECK(has_diag_code(r.diagnostics, "RefactorPreconditionFailed"));
    }

    // 3f. Fail-closed: invalid range rejected
    {
        ExtractFunctionRequest req{"calc", "fn:pipeline", 3, 2, "fn:bad_range", "bad_range"};
        const auto r = TelosRefactorEngine::extract_function(ws, req);
        CHECK(!r.ok);
        CHECK(has_diag_code(r.diagnostics, "RefactorPreconditionFailed"));
    }
}

// ============================================================================
// Test 4: inline_function (alpha-renaming, single eval, call_site_index, guards)
// ============================================================================

void test_inline_function() {
    using namespace telos;

    TelosModule mod;
    mod.ir_version = 5;
    mod.module_name = "inl_mod";

    ExternFuncDecl ext;
    ext.id = "extern:c_ping";
    ext.c_name = "c_ping";
    ext.ret_type = TelosType{TypeKind::I32};
    ext.effects = EffectBits::Ffi;
    mod.externs.push_back(ext);

    // Private helper whose local `tmp` shadows caller's local `tmp`:
    FuncDecl helper;
    helper.id = "fn:double_plus";
    helper.name = "double_plus";
    helper.visibility = Visibility::Private;
    helper.params.push_back(ParamDecl{"x", TelosType{TypeKind::I32}});
    helper.ret_type = TelosType{TypeKind::I32};
    helper.body.push_back(Stmt::Let{
        "tmp", TelosType{TypeKind::I32},
        Expr::make_binary(BinaryOp::Add, Expr::make_var("x"), Expr::make_var("x"))});
    helper.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Add, Expr::make_var("tmp"), Expr::make_i32(1))});
    mod.functions.push_back(helper);

    // Caller with its own `tmp` and TWO calls (one in Stmt::Let, one in Stmt::Assign):
    FuncDecl caller;
    caller.id = "fn:caller";
    caller.name = "caller";
    caller.export_c = true;
    caller.visibility = Visibility::Public;
    caller.visibility_explicit = true;
    caller.params.push_back(ParamDecl{"a", TelosType{TypeKind::I32}});
    caller.ret_type = TelosType{TypeKind::I32};
    caller.body.push_back(Stmt::Let{
        "tmp", TelosType{TypeKind::I32},
        Expr::make_binary(BinaryOp::Mul, Expr::make_var("a"), Expr::make_i32(3))});
    caller.body.push_back(Stmt::Let{
        "r", TelosType{TypeKind::I32},
        Expr::make_call("fn:double_plus",
                        {Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_i32(2))})});
    caller.body.push_back(Stmt::Assign{
        "r", Expr::make_call("fn:double_plus", {Expr::make_var("r")})});
    caller.body.push_back(Stmt::Return{
        Expr::make_binary(BinaryOp::Add, Expr::make_var("tmp"), Expr::make_var("r"))});
    mod.functions.push_back(caller);

    // Multi-return function for fail-closed test:
    FuncDecl multi_ret;
    multi_ret.id = "fn:multi_ret";
    multi_ret.name = "multi_ret";
    multi_ret.visibility = Visibility::Private;
    multi_ret.params.push_back(ParamDecl{"x", TelosType{TypeKind::I32}});
    multi_ret.ret_type = TelosType{TypeKind::I32};
    multi_ret.body.push_back(Stmt::If{
        Expr::make_binary(BinaryOp::Gt, Expr::make_var("x"), Expr::make_i32(0)),
        {Stmt::Return{Expr::make_i32(1)}},
        {}});
    multi_ret.body.push_back(Stmt::Return{Expr::make_i32(0)});
    mod.functions.push_back(multi_ret);

    std::vector<TelosModule> ws = {mod};
    {
        const auto v0 = TelosVerifier::verify_workspace(ws, default_ws_opts());
        if (!v0.ok) dump_diags(v0.diagnostics, "inline_base");
        CHECK(v0.ok);
    }

    // 4a. Inline ONLY call_site_index = 0 -> second call remains so helper is NOT deleted!
    {
        InlineFunctionRequest req;
        req.module_name = "inl_mod";
        req.target_fn_id = "fn:double_plus";
        req.caller_fn_id = "fn:caller";
        req.call_site_index = 0;
        req.remove_if_unused = true;
        const auto r = TelosRefactorEngine::inline_function(ws, req);
        if (!r.ok) dump_diags(r.diagnostics, "inline_site_0");
        CHECK(r.ok);
        const auto patched = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(patched, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_inline_site_0");
        CHECK(v.ok);
        CHECK(find_fn(*find_mod(patched, "inl_mod"), "fn:double_plus") != nullptr);
    }

    // 4b. Inline ALL call sites -> both Let and Assign inlined with alpha-renaming, helper deleted!
    {
        InlineFunctionRequest req;
        req.module_name = "inl_mod";
        req.target_fn_id = "fn:double_plus";
        req.caller_fn_id = "fn:caller";
        req.remove_if_unused = true;
        const auto r = TelosRefactorEngine::inline_function(ws, req);
        if (!r.ok) dump_diags(r.diagnostics, "inline_all");
        CHECK(r.ok);
        const auto patched = apply_workspace_patch_in_memory(ws, r.patch);
        const auto v = TelosVerifier::verify_workspace(patched, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_inline_all");
        CHECK(v.ok);

        CHECK(find_fn(*find_mod(patched, "inl_mod"), "fn:double_plus") == nullptr);

        const auto* updated_caller = find_fn(*find_mod(patched, "inl_mod"), "fn:caller");
        CHECK(updated_caller != nullptr);
        if (updated_caller != nullptr) {
            bool saw_inl0_x = false;
            bool saw_inl0_tmp = false;
            bool saw_inl1_x = false;
            bool saw_inl1_tmp = false;
            bool saw_orig_tmp = false;
            for (const auto& s : updated_caller->body) {
                if (const auto* l = std::get_if<Stmt::Let>(&s.node)) {
                    if (l->name == "tmp") saw_orig_tmp = true;
                    if (l->name == "__inl_0_x") saw_inl0_x = true;
                    if (l->name == "__inl_0_tmp") saw_inl0_tmp = true;
                    if (l->name == "__inl_1_x") saw_inl1_x = true;
                    if (l->name == "__inl_1_tmp") saw_inl1_tmp = true;
                }
            }
            CHECK(saw_orig_tmp);
            CHECK(saw_inl0_x);
            CHECK(saw_inl0_tmp);
            CHECK(saw_inl1_x);
            CHECK(saw_inl1_tmp);
        }
    }

    // 4c. Fail-closed: reject extern function
    {
        InlineFunctionRequest req{"inl_mod", "extern:c_ping", "", std::nullopt, true};
        const auto r = TelosRefactorEngine::inline_function(ws, req);
        CHECK(!r.ok);
        CHECK(has_diag_code(r.diagnostics, "RefactorPreconditionFailed"));
    }

    // 4d. Fail-closed: reject direct & mutual recursion
    {
        TelosModule rec_mod;
        rec_mod.ir_version = 5;
        rec_mod.module_name = "rec_mod";

        FuncDecl rec_self;
        rec_self.id = "fn:self_rec";
        rec_self.name = "self_rec";
        rec_self.visibility = Visibility::Private;
        rec_self.params.push_back(ParamDecl{"n", TelosType{TypeKind::I32}});
        rec_self.ret_type = TelosType{TypeKind::I32};
        rec_self.body.push_back(Stmt::Return{Expr::make_call("fn:self_rec", {Expr::make_var("n")})});
        rec_mod.functions.push_back(rec_self);

        FuncDecl rec_a;
        rec_a.id = "fn:rec_a";
        rec_a.name = "rec_a";
        rec_a.visibility = Visibility::Private;
        rec_a.params.push_back(ParamDecl{"n", TelosType{TypeKind::I32}});
        rec_a.ret_type = TelosType{TypeKind::I32};
        rec_a.body.push_back(Stmt::Return{Expr::make_call("fn:rec_b", {Expr::make_var("n")})});
        rec_mod.functions.push_back(rec_a);

        FuncDecl rec_b;
        rec_b.id = "fn:rec_b";
        rec_b.name = "rec_b";
        rec_b.visibility = Visibility::Private;
        rec_b.params.push_back(ParamDecl{"n", TelosType{TypeKind::I32}});
        rec_b.ret_type = TelosType{TypeKind::I32};
        rec_b.body.push_back(Stmt::Return{Expr::make_call("fn:rec_a", {Expr::make_var("n")})});
        rec_mod.functions.push_back(rec_b);

        const auto r_self = TelosRefactorEngine::inline_function(
            {rec_mod}, {"rec_mod", "fn:self_rec", "", std::nullopt, true});
        CHECK(!r_self.ok);
        CHECK(has_diag_code(r_self.diagnostics, "RefactorPreconditionFailed"));

        const auto r_mut = TelosRefactorEngine::inline_function(
            {rec_mod}, {"rec_mod", "fn:rec_b", "", std::nullopt, true});
        CHECK(!r_mut.ok);
        CHECK(has_diag_code(r_mut.diagnostics, "RefactorPreconditionFailed"));
    }

    // 4e. Fail-closed: reject non-tail / multiple returns
    {
        InlineFunctionRequest req{"inl_mod", "fn:multi_ret", "", std::nullopt, true};
        const auto r = TelosRefactorEngine::inline_function(ws, req);
        CHECK(!r.ok);
        CHECK(has_diag_code(r.diagnostics, "RefactorPreconditionFailed"));
    }

    // 4f. Nested call expression hoisting (`return double_plus(a) + 1;`)
    {
        TelosModule nm = mod;
        FuncDecl nested;
        nested.id = "fn:nested_caller";
        nested.name = "nested_caller";
        nested.export_c = true;
        nested.visibility = Visibility::Public;
        nested.visibility_explicit = true;
        nested.params.push_back(ParamDecl{"a", TelosType{TypeKind::I32}});
        nested.ret_type = TelosType{TypeKind::I32};
        nested.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add,
                              Expr::make_call("fn:double_plus", {Expr::make_var("a")}),
                              Expr::make_i32(1))});
        nm.functions.push_back(nested);

        InlineFunctionRequest req{"inl_mod", "fn:double_plus", "fn:nested_caller", std::nullopt, false};
        const auto r = TelosRefactorEngine::inline_function({nm}, req);
        if (!r.ok) dump_diags(r.diagnostics, "inline_nested");
        CHECK(r.ok);
        const auto patched = apply_workspace_patch_in_memory({nm}, r.patch);
        const auto v = TelosVerifier::verify_workspace(patched, default_ws_opts());
        if (!v.ok) dump_diags(v.diagnostics, "verify_after_inline_nested");
        CHECK(v.ok);
    }
}

// ============================================================================
// Test 5: dead_code_elimination (scoped & workspace-wide pruning preserving roots)
// ============================================================================

void test_dead_code_elimination() {
    using namespace telos;

    TelosModule lib;
    lib.ir_version = 5;
    lib.module_name = "lib";

    FuncDecl live_priv;
    live_priv.id = "fn:live_priv_lib";
    live_priv.name = "live_priv_lib";
    live_priv.visibility = Visibility::Private;
    live_priv.ret_type = TelosType{TypeKind::I32};
    live_priv.body.push_back(Stmt::Return{Expr::make_i32(42)});
    lib.functions.push_back(live_priv);

    FuncDecl used_pub;
    used_pub.id = "fn:used_pub";
    used_pub.name = "used_pub";
    used_pub.visibility = Visibility::Public;
    used_pub.visibility_explicit = true;
    used_pub.ret_type = TelosType{TypeKind::I32};
    used_pub.body.push_back(Stmt::Return{Expr::make_call("fn:live_priv_lib", {})});
    lib.functions.push_back(used_pub);

    FuncDecl unused_pub;
    unused_pub.id = "fn:unused_pub";
    unused_pub.name = "unused_pub";
    unused_pub.visibility = Visibility::Public;
    unused_pub.visibility_explicit = true;
    unused_pub.ret_type = TelosType{TypeKind::I32};
    unused_pub.body.push_back(Stmt::Return{Expr::make_i32(99)});
    lib.functions.push_back(unused_pub);

    FuncDecl dead_priv;
    dead_priv.id = "fn:dead_priv_lib";
    dead_priv.name = "dead_priv_lib";
    dead_priv.visibility = Visibility::Private;
    dead_priv.ret_type = TelosType{TypeKind::I32};
    dead_priv.body.push_back(Stmt::Return{Expr::make_i32(0)});
    lib.functions.push_back(dead_priv);

    TelosModule unused_mod;
    unused_mod.ir_version = 5;
    unused_mod.module_name = "unused_mod";
    FuncDecl ufn;
    ufn.id = "fn:noop";
    ufn.name = "noop";
    ufn.visibility = Visibility::Public;
    ufn.visibility_explicit = true;
    ufn.ret_type = TelosType{TypeKind::I32};
    ufn.body.push_back(Stmt::Return{Expr::make_i32(0)});
    unused_mod.functions.push_back(ufn);

    TelosModule app;
    app.ir_version = 5;
    app.module_name = "app";
    app.imports.push_back(ImportDecl{"lib", "lib", {"fn:used_pub", "fn:unused_pub"}});
    app.imports.push_back(ImportDecl{"unused_mod", "um", {}});

    StructDecl live_s;
    live_s.name = "LiveS";
    live_s.visibility = Visibility::Private;
    live_s.fields.push_back(FieldDecl{"v", TelosType{TypeKind::I32}});
    app.structs.push_back(live_s);

    StructDecl dead_s;
    dead_s.name = "DeadS";
    dead_s.visibility = Visibility::Private;
    dead_s.fields.push_back(FieldDecl{"v", TelosType{TypeKind::I32}});
    app.structs.push_back(dead_s);

    EnumDecl dead_e;
    dead_e.name = "DeadE";
    dead_e.visibility = Visibility::Private;
    dead_e.variants.push_back(VariantDecl{"Only", std::nullopt});
    app.enums.push_back(dead_e);

    GlobalDecl dead_g;
    dead_g.id = "g:dead_g";
    dead_g.name = "dead_g";
    dead_g.type = TelosType::make_atomic(TelosType{TypeKind::I64});
    dead_g.init = Expr::make_i64(0);
    dead_g.visibility = Visibility::Private;
    app.globals.push_back(dead_g);

    FuncDecl tested_priv;
    tested_priv.id = "fn:tested_priv";
    tested_priv.name = "tested_priv";
    tested_priv.visibility = Visibility::Private;
    tested_priv.ret_type = TelosType{TypeKind::I32};
    tested_priv.body.push_back(Stmt::Return{Expr::make_i32(11)});
    app.functions.push_back(tested_priv);

    FuncDecl dead_fn;
    dead_fn.id = "fn:dead_app";
    dead_fn.name = "dead_app";
    dead_fn.visibility = Visibility::Private;
    dead_fn.ret_type = TelosType{TypeKind::I32};
    dead_fn.body.push_back(Stmt::Return{Expr::make_i32(123)});
    app.functions.push_back(dead_fn);

    FuncDecl main_fn;
    main_fn.id = "fn:main";
    main_fn.name = "main";
    main_fn.export_c = true;
    main_fn.visibility = Visibility::Public;
    main_fn.visibility_explicit = true;
    main_fn.ret_type = TelosType{TypeKind::I32};
    main_fn.body.push_back(Stmt::Let{
        "ls", TelosType::make_struct("LiveS"),
        Expr::make_struct_init("LiveS", {Expr::make_call("lib::fn:used_pub", {})})});
    main_fn.body.push_back(Stmt::Return{Expr::make_field_get(Expr::make_var("ls"), "v")});
    app.functions.push_back(main_fn);

    TestDecl td;
    td.id = "test:keep_priv";
    td.target_fn_id = "fn:tested_priv";
    td.expected_ret = Expr::make_i32(11);
    app.tests.push_back(td);

    std::vector<TelosModule> ws = {lib, unused_mod, app};
    CHECK(TelosVerifier::verify_workspace(ws, default_ws_opts()).ok);

    // 5a. Scoped DCE on `app` only leaves `lib` untouched
    {
        const auto r_app = TelosRefactorEngine::dead_code_elimination(ws, DeadCodeElimRequest{"app"});
        CHECK(r_app.ok);
        const auto patched_app = apply_workspace_patch_in_memory(ws, r_app.patch);
        CHECK(find_fn(*find_mod(patched_app, "lib"), "fn:dead_priv_lib") != nullptr);
        CHECK(find_fn(*find_mod(patched_app, "app"), "fn:dead_app") == nullptr);
    }

    // 5b. Whole-workspace DCE prunes dead symbols across ALL modules & passes strict_dead_code!
    const auto r = TelosRefactorEngine::dead_code_elimination(ws, DeadCodeElimRequest{});
    if (!r.ok) dump_diags(r.diagnostics, "dce");
    CHECK(r.ok);
    const auto patched = apply_workspace_patch_in_memory(ws, r.patch);

    auto strict_opts = default_ws_opts();
    strict_opts.strict_dead_code = true;
    const auto v = TelosVerifier::verify_workspace(patched, strict_opts);
    if (!v.ok) dump_diags(v.diagnostics, "verify_after_dce");
    CHECK(v.ok);

    const auto* p_lib = find_mod(patched, "lib");
    const auto* p_app = find_mod(patched, "app");
    CHECK(find_fn(*p_lib, "fn:dead_priv_lib") == nullptr);
    CHECK(find_fn(*p_lib, "fn:live_priv_lib") != nullptr);  // transitively live via used_pub!
    CHECK(find_fn(*p_lib, "fn:used_pub") != nullptr);
    CHECK(find_fn(*p_lib, "fn:unused_pub") != nullptr);     // Public kept!

    CHECK(find_fn(*p_app, "fn:dead_app") == nullptr);
    CHECK(find_fn(*p_app, "fn:tested_priv") != nullptr);    // TestDecl root preserved!
    CHECK(find_fn(*p_app, "fn:main") != nullptr);           // export_c/main root preserved!
    CHECK(find_struct(*p_app, "LiveS") != nullptr);
    CHECK(find_struct(*p_app, "DeadS") == nullptr);
    CHECK(find_enum(*p_app, "DeadE") == nullptr);
    CHECK(find_global(*p_app, "g:dead_g") == nullptr);

    CHECK(p_app->imports.size() == 1);
    if (p_app->imports.size() == 1) {
        CHECK(p_app->imports[0].module_name == "lib");
        CHECK(p_app->imports[0].symbols.size() == 1);
        CHECK(p_app->imports[0].symbols[0] == "fn:used_pub");
    }
}

// ============================================================================
// Test 6: modref_cluster on multi-concern module + cross-module shared global
// ============================================================================

void test_modref_cluster() {
    using namespace telos;

    TelosModule mono;
    mono.ir_version = 5;
    mono.module_name = "monolith";

    // Concern A: g:alpha_state accessed by fn:alpha_read & fn:alpha_inc
    GlobalDecl g_a;
    g_a.id = "g:alpha_state";
    g_a.name = "g_alpha_state";
    g_a.type = TelosType::make_atomic(TelosType{TypeKind::I64});
    g_a.init = Expr::make_i64(0);
    g_a.visibility = Visibility::Public;
    mono.globals.push_back(g_a);

    FuncDecl a1;
    a1.id = "fn:alpha_read";
    a1.name = "alpha_read";
    a1.export_c = true;
    a1.visibility = Visibility::Public;
    a1.visibility_explicit = true;
    a1.effects = EffectBits::Lock;
    a1.ret_type = TelosType{TypeKind::I64};
    a1.body.push_back(Stmt::Return{
        Expr::make_atomic_load(Expr::make_var("g_alpha_state"), MemoryOrder::Acquire)});
    mono.functions.push_back(a1);

    FuncDecl a2;
    a2.id = "fn:alpha_inc";
    a2.name = "alpha_inc";
    a2.export_c = true;
    a2.visibility = Visibility::Public;
    a2.visibility_explicit = true;
    a2.effects = EffectBits::Lock;
    a2.ret_type = TelosType{TypeKind::I64};
    a2.body.push_back(Stmt::Return{
        Expr::make_atomic_fetch_add(Expr::make_var("g_alpha_state"), Expr::make_i64(1),
                                    MemoryOrder::AcqRel)});
    mono.functions.push_back(a2);

    // Concern B: g:beta_state accessed by fn:beta_read & fn:beta_inc
    GlobalDecl g_b;
    g_b.id = "g:beta_state";
    g_b.name = "g_beta_state";
    g_b.type = TelosType::make_atomic(TelosType{TypeKind::I64});
    g_b.init = Expr::make_i64(0);
    g_b.visibility = Visibility::Private;
    mono.globals.push_back(g_b);

    FuncDecl b1;
    b1.id = "fn:beta_read";
    b1.name = "beta_read";
    b1.export_c = true;
    b1.visibility = Visibility::Public;
    b1.visibility_explicit = true;
    b1.effects = EffectBits::Lock;
    b1.ret_type = TelosType{TypeKind::I64};
    b1.body.push_back(Stmt::Return{
        Expr::make_atomic_load(Expr::make_var("g_beta_state"), MemoryOrder::Acquire)});
    mono.functions.push_back(b1);

    FuncDecl b2;
    b2.id = "fn:beta_inc";
    b2.name = "beta_inc";
    b2.export_c = true;
    b2.visibility = Visibility::Public;
    b2.visibility_explicit = true;
    b2.effects = EffectBits::Lock;
    b2.ret_type = TelosType{TypeKind::I64};
    b2.body.push_back(Stmt::Return{
        Expr::make_atomic_fetch_add(Expr::make_var("g_beta_state"), Expr::make_i64(1),
                                    MemoryOrder::AcqRel)});
    mono.functions.push_back(b2);

    // Cross-module reader in `ext_alpha` accessing monolith::g_alpha_state
    TelosModule ext_alpha;
    ext_alpha.ir_version = 5;
    ext_alpha.module_name = "ext_alpha";
    ext_alpha.imports.push_back(ImportDecl{"monolith", "m", {}});
    FuncDecl ea;
    ea.id = "fn:ext_peek";
    ea.name = "ext_peek";
    ea.export_c = true;
    ea.visibility = Visibility::Public;
    ea.visibility_explicit = true;
    ea.effects = EffectBits::Lock;
    ea.ret_type = TelosType{TypeKind::I64};
    ea.body.push_back(Stmt::Return{
        Expr::make_atomic_load(Expr::make_var("m::g_alpha_state"), MemoryOrder::Acquire)});
    ext_alpha.functions.push_back(ea);

    const auto verified = TelosVerifier::verify_workspace({mono, ext_alpha}, default_ws_opts());
    if (!verified.ok) dump_diags(verified.diagnostics, "modref_verify");
    CHECK(verified.ok);
    CHECK(verified.verified.has_value());

    const auto r = TelosRefactorEngine::modref_cluster(*verified.verified, 2);
    CHECK(r.ok);
    CHECK(r.clusters.size() == 2);

    bool found_alpha = false;
    bool found_beta = false;
    for (const auto& c : r.clusters) {
        CHECK(!c.suggested_name.empty());
        if (contains_str(c.member_globals_or_types, "monolith::g:alpha_state")) {
            found_alpha = true;
            CHECK(contains_str(c.member_functions, "monolith::fn:alpha_read"));
            CHECK(contains_str(c.member_functions, "monolith::fn:alpha_inc"));
            CHECK(contains_str(c.member_functions, "ext_alpha::fn:ext_peek"));
            CHECK(!contains_str(c.member_functions, "monolith::fn:beta_read"));
        }
        if (contains_str(c.member_globals_or_types, "monolith::g:beta_state")) {
            found_beta = true;
            CHECK(contains_str(c.member_functions, "monolith::fn:beta_read"));
            CHECK(contains_str(c.member_functions, "monolith::fn:beta_inc"));
            CHECK(!contains_str(c.member_functions, "monolith::fn:alpha_read"));
        }
    }
    CHECK(found_alpha);
    CHECK(found_beta);

    const auto r_high = TelosRefactorEngine::modref_cluster(*verified.verified, 10);
    CHECK(r_high.ok);
    CHECK(r_high.clusters.empty());
}

// ============================================================================
// Test 7: apply_workspace_patch_in_memory add_modules / remove_modules
// ============================================================================

void test_apply_workspace_patch_add_remove_modules() {
    using namespace telos;

    TelosModule m1;
    m1.ir_version = 5;
    m1.module_name = "m1";

    TelosModule m2;
    m2.ir_version = 5;
    m2.module_name = "m2";

    WorkspacePatch p;
    p.remove_modules.push_back("m1");
    p.add_modules.push_back(m2);

    const auto out = apply_workspace_patch_in_memory({m1}, p);
    CHECK(out.size() == 1);
    CHECK(out[0].module_name == "m2");
}

}  // namespace

int main() {
    test_rename_symbol_cross_module_and_guards();
    test_move_symbol_and_cycle_guard();
    test_extract_function();
    test_inline_function();
    test_dead_code_elimination();
    test_modref_cluster();
    test_apply_workspace_patch_add_remove_modules();

    std::cout << "test_telos_refactor: " << g_passed << " passed, " << g_failed << " failed\n";
    return g_failed == 0 ? 0 : 1;
}
