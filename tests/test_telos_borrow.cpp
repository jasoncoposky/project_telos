#include "telos/borrow_check.hpp"
#include "telos/codec.hpp"
#include "telos/ir.hpp"
#include "telos/module_index.hpp"
#include "telos/typecheck.hpp"
#include "telos/verifier.hpp"

#include <cstdlib>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

using namespace telos;

namespace {

int g_pass = 0;
int g_fail = 0;

void check_impl(bool cond, std::string_view expr, const char* file, int line) {
    if (cond) {
        ++g_pass;
    } else {
        ++g_fail;
        std::cerr << "[FAIL] " << file << ":" << line << ": " << expr << "\n";
    }
}

#define CHECK(cond) check_impl(static_cast<bool>(cond), #cond, __FILE__, __LINE__)

bool has_diag_code(const std::vector<dendron::synth::RepairDiagnostic>& diags,
                   std::string_view code) {
    for (const auto& d : diags) {
        if (d.code == code) {
            return true;
        }
    }
    return false;
}

StructDecl make_point_struct() {
    return StructDecl{
        "Point",
        {
            FieldDecl{"x", TelosType{TypeKind::I32}},
            FieldDecl{"y", TelosType{TypeKind::I32}},
        },
    };
}

// 1. Valid Copy struct reuse + local FieldSet + multiple shared borrows in same call
void test_valid_copy_struct_and_shared_borrows() {
    TelosModule mod;
    mod.ir_version = 3;
    mod.module_name = "copy_and_shared_borrows";
    mod.structs.push_back(make_point_struct());

    FuncDecl sum_refs;
    sum_refs.id = "fn:sum_refs";
    sum_refs.name = "sum_refs";
    sum_refs.params = {
        ParamDecl{"a", TelosType::make_ref(TelosType::make_struct("Point"))},
        ParamDecl{"b", TelosType::make_ref(TelosType::make_struct("Point"))},
    };
    sum_refs.ret_type = TelosType{TypeKind::I32};
    sum_refs.effects = EffectBits::Pure;
    sum_refs.body.push_back(Stmt::Return{
        Expr::make_binary(
            BinaryOp::Add,
            Expr::make_field_get(Expr::make_var("a"), "x"),
            Expr::make_field_get(Expr::make_var("b"), "y")),
    });
    mod.functions.push_back(std::move(sum_refs));

    FuncDecl caller;
    caller.id = "fn:caller";
    caller.name = "caller";
    caller.export_c = true;
    caller.ret_type = TelosType{TypeKind::I32};
    caller.effects = EffectBits::Pure;
    caller.body.push_back(Stmt::Let{
        "p",
        TelosType::make_struct("Point"),
        Expr::make_struct_init("Point", {Expr::make_i32(3), Expr::make_i32(4)}),
    });
    // Local FieldSet does NOT require WriteMem
    caller.body.push_back(Stmt::make_field_set("p", "x", Expr::make_i32(10)));
    // Copy struct can be reused across expressions and shared-borrowed twice in the same call
    caller.body.push_back(Stmt::Let{
        "q",
        TelosType::make_struct("Point"),
        Expr::make_var("p"),
    });
    caller.body.push_back(Stmt::Let{
        "s1",
        TelosType{TypeKind::I32},
        Expr::make_call("fn:sum_refs", {Expr::make_borrow("p"), Expr::make_borrow("p")}),
    });
    caller.body.push_back(Stmt::Return{
        Expr::make_binary(
            BinaryOp::Add,
            Expr::make_var("s1"),
            Expr::make_field_get(Expr::make_var("q"), "y")),
    });
    mod.functions.push_back(std::move(caller));

    CHECK(is_copy_type(TelosType::make_struct("Point"), mod));
    CHECK(is_copy_type(TelosType::make_ref(TelosType::make_struct("Point")), mod));
    CHECK(is_copy_type(TelosType::make_slice(TelosType{TypeKind::I32}), mod));
    CHECK(!is_copy_type(TelosType::make_own(TelosType::make_struct("Point")), mod));
    CHECK(!is_copy_type(TelosType::make_mut_ref(TelosType::make_struct("Point")), mod));
    CHECK(!is_copy_type(TelosType::make_handle("File"), mod));

    const auto tc = TelosTypeChecker{}.check(mod);
    CHECK(tc.ok);
    CHECK(tc.diagnostics.empty());

    const auto bc = TelosBorrowChecker{}.check(mod);
    CHECK(bc.ok);
    CHECK(bc.diagnostics.empty());
}

// 2. UseAfterMove for own<T>, handle<Tag>, and struct containing own<T>
void test_use_after_move() {
    // 2a. own<Point> moved into callee then used again
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "uam_own";
        mod.structs.push_back(make_point_struct());

        ExternFuncDecl consume;
        consume.id = "extern:consume";
        consume.c_name = "consume_pt";
        consume.params = {ParamDecl{"p", TelosType::make_own(TelosType::make_struct("Point"))}};
        consume.ret_type = TelosType{TypeKind::Void};
        consume.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(consume));

        FuncDecl fn;
        fn.id = "fn:bad";
        fn.name = "bad";
        fn.params = {ParamDecl{"p", TelosType::make_own(TelosType::make_struct("Point"))}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Ffi;
        fn.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:consume", {Expr::make_var("p")})});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:consume", {Expr::make_var("p")})});
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UseAfterMove"));

        // Also rejected by TelosVerifier Stage 1b
        const auto ver = TelosVerifier::verify(mod);
        CHECK(!ver.ok);
        CHECK(has_diag_code(ver.diagnostics, "UseAfterMove"));
    }

    // 2b. handle<File> moved into Let then borrowed
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "uam_handle";

        ExternFuncDecl use_f;
        use_f.id = "extern:use_f";
        use_f.c_name = "use_f";
        use_f.params = {ParamDecl{"f", TelosType::make_ref(TelosType::make_handle("File"))}};
        use_f.ret_type = TelosType{TypeKind::Void};
        use_f.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(use_f));

        FuncDecl fn;
        fn.id = "fn:bad_h";
        fn.name = "bad_h";
        fn.params = {ParamDecl{"f", TelosType::make_handle("File")}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Ffi;
        fn.body.push_back(Stmt::Let{"f2", TelosType::make_handle("File"), Expr::make_var("f")});
        fn.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:use_f", {Expr::make_borrow("f")})});
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UseAfterMove"));
    }

    // 2c. Struct containing own<i32> is affine -> UseAfterMove
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "uam_affine_struct";
        mod.structs.push_back(StructDecl{
            "OwnedBox",
            {FieldDecl{"val", TelosType::make_own(TelosType{TypeKind::I32})}},
        });

        CHECK(!is_copy_type(TelosType::make_struct("OwnedBox"), mod));

        FuncDecl fn;
        fn.id = "fn:bad_box";
        fn.name = "bad_box";
        fn.params = {ParamDecl{"b", TelosType::make_struct("OwnedBox")}};
        fn.ret_type = TelosType::make_struct("OwnedBox");
        fn.body.push_back(Stmt::Let{"b2", TelosType::make_struct("OwnedBox"), Expr::make_var("b")});
        fn.body.push_back(Stmt::Return{Expr::make_var("b")});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UseAfterMove"));
    }
}

// 3. UseAfterMoveInLoop: moving outer own<Point> inside While without re-init
void test_use_after_move_in_loop() {
    TelosModule mod;
    mod.ir_version = 3;
    mod.module_name = "uam_loop";
    mod.structs.push_back(make_point_struct());

    ExternFuncDecl consume;
    consume.id = "extern:consume";
    consume.c_name = "consume_pt";
    consume.params = {ParamDecl{"p", TelosType::make_own(TelosType::make_struct("Point"))}};
    consume.ret_type = TelosType{TypeKind::Void};
    consume.effects = EffectBits::Ffi;
    mod.externs.push_back(std::move(consume));

    FuncDecl fn;
    fn.id = "fn:loop_move";
    fn.name = "loop_move";
    fn.params = {
        ParamDecl{"p", TelosType::make_own(TelosType::make_struct("Point"))},
        ParamDecl{"n", TelosType{TypeKind::I32}},
    };
    fn.ret_type = TelosType{TypeKind::Void};
    fn.effects = EffectBits::Ffi;
    fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
    fn.body.push_back(Stmt::make_while(
        Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
        {},
        std::nullopt,
        {
            Stmt::ExprStmt{Expr::make_call("extern:consume", {Expr::make_var("p")})},
            Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1))},
        }));
    fn.body.push_back(Stmt::Return{std::nullopt});
    mod.functions.push_back(std::move(fn));

    CHECK(TelosTypeChecker{}.check(mod).ok);
    const auto bc = TelosBorrowChecker{}.check(mod);
    CHECK(!bc.ok);
    CHECK(has_diag_code(bc.diagnostics, "UseAfterMoveInLoop"));
}

// 4. BorrowConflict: double borrow_mut, borrow_mut + borrow, and borrow_mut + direct var use
void test_borrow_conflicts() {
    auto make_base = []() {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "borrow_conflict";
        mod.structs.push_back(make_point_struct());

        ExternFuncDecl two_mut;
        two_mut.id = "extern:two_mut";
        two_mut.c_name = "two_mut";
        two_mut.params = {
            ParamDecl{"a", TelosType::make_mut_ref(TelosType::make_struct("Point"))},
            ParamDecl{"b", TelosType::make_mut_ref(TelosType::make_struct("Point"))},
        };
        two_mut.ret_type = TelosType{TypeKind::Void};
        two_mut.effects = EffectBits::Ffi | EffectBits::WriteMem;
        mod.externs.push_back(std::move(two_mut));

        ExternFuncDecl mut_and_ref;
        mut_and_ref.id = "extern:mut_and_ref";
        mut_and_ref.c_name = "mut_and_ref";
        mut_and_ref.params = {
            ParamDecl{"a", TelosType::make_mut_ref(TelosType::make_struct("Point"))},
            ParamDecl{"b", TelosType::make_ref(TelosType::make_struct("Point"))},
        };
        mut_and_ref.ret_type = TelosType{TypeKind::Void};
        mut_and_ref.effects = EffectBits::Ffi | EffectBits::WriteMem;
        mod.externs.push_back(std::move(mut_and_ref));

        ExternFuncDecl mut_and_val;
        mut_and_val.id = "extern:mut_and_val";
        mut_and_val.c_name = "mut_and_val";
        mut_and_val.params = {
            ParamDecl{"a", TelosType::make_mut_ref(TelosType::make_struct("Point"))},
            ParamDecl{"b", TelosType::make_struct("Point")},
        };
        mut_and_val.ret_type = TelosType{TypeKind::Void};
        mut_and_val.effects = EffectBits::Ffi | EffectBits::WriteMem;
        mod.externs.push_back(std::move(mut_and_val));

        return mod;
    };

    // 4a. Double borrow_mut
    {
        TelosModule mod = make_base();
        FuncDecl fn;
        fn.id = "fn:c1";
        fn.name = "c1";
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Ffi | EffectBits::WriteMem;
        fn.body.push_back(Stmt::Let{
            "p",
            TelosType::make_struct("Point"),
            Expr::make_struct_init("Point", {Expr::make_i32(1), Expr::make_i32(2)}),
        });
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("extern:two_mut", {Expr::make_borrow_mut("p"), Expr::make_borrow_mut("p")}),
        });
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "BorrowConflict"));
    }

    // 4b. borrow_mut + borrow
    {
        TelosModule mod = make_base();
        FuncDecl fn;
        fn.id = "fn:c2";
        fn.name = "c2";
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Ffi | EffectBits::WriteMem;
        fn.body.push_back(Stmt::Let{
            "p",
            TelosType::make_struct("Point"),
            Expr::make_struct_init("Point", {Expr::make_i32(1), Expr::make_i32(2)}),
        });
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("extern:mut_and_ref", {Expr::make_borrow_mut("p"), Expr::make_borrow("p")}),
        });
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "BorrowConflict"));
    }

    // 4c. borrow_mut + direct var use
    {
        TelosModule mod = make_base();
        FuncDecl fn;
        fn.id = "fn:c3";
        fn.name = "c3";
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Ffi | EffectBits::WriteMem;
        fn.body.push_back(Stmt::Let{
            "p",
            TelosType::make_struct("Point"),
            Expr::make_struct_init("Point", {Expr::make_i32(1), Expr::make_i32(2)}),
        });
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("extern:mut_and_val", {Expr::make_borrow_mut("p"), Expr::make_var("p")}),
        });
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "BorrowConflict"));
    }
}

// 5. EscapingBorrow: function returning ref<i32> or mut_ref<Point>
void test_escaping_borrow() {
    TelosModule mod;
    mod.ir_version = 3;
    mod.module_name = "escaping_borrow";
    mod.structs.push_back(make_point_struct());

    FuncDecl f1;
    f1.id = "fn:ret_ref";
    f1.name = "ret_ref";
    f1.ret_type = TelosType::make_ref(TelosType{TypeKind::I32});
    f1.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(42)});
    f1.body.push_back(Stmt::Return{Expr::make_borrow("x")});
    mod.functions.push_back(std::move(f1));

    FuncDecl f2;
    f2.id = "fn:ret_mut_ref";
    f2.name = "ret_mut_ref";
    f2.ret_type = TelosType::make_mut_ref(TelosType::make_struct("Point"));
    f2.body.push_back(Stmt::Let{
        "p",
        TelosType::make_struct("Point"),
        Expr::make_struct_init("Point", {Expr::make_i32(0), Expr::make_i32(0)}),
    });
    f2.body.push_back(Stmt::Return{Expr::make_borrow_mut("p")});
    mod.functions.push_back(std::move(f2));

    const auto tc = TelosTypeChecker{}.check(mod);
    CHECK(!tc.ok);
    CHECK(has_diag_code(tc.diagnostics, "EscapingBorrow"));

    const auto bc = TelosBorrowChecker{}.check(mod);
    CHECK(!bc.ok);
    CHECK(has_diag_code(bc.diagnostics, "EscapingBorrow"));
}

// 6. MoveOutOfBorrow: Deref of ref<own<i32>>
void test_move_out_of_borrow() {
    TelosModule mod;
    mod.ir_version = 3;
    mod.module_name = "move_out_of_borrow";

    FuncDecl fn;
    fn.id = "fn:bad_deref";
    fn.name = "bad_deref";
    fn.params = {ParamDecl{"r", TelosType::make_ref(TelosType::make_own(TelosType{TypeKind::I32}))}};
    fn.ret_type = TelosType::make_own(TelosType{TypeKind::I32});
    fn.body.push_back(Stmt::Return{Expr::make_deref(Expr::make_var("r"))});
    mod.functions.push_back(std::move(fn));

    CHECK(TelosTypeChecker{}.check(mod).ok);
    const auto bc = TelosBorrowChecker{}.check(mod);
    CHECK(!bc.ok);
    CHECK(has_diag_code(bc.diagnostics, "MoveOutOfBorrow"));
}

// 7. Valid re-initialization after move & valid FieldSet / DerefAssign with WriteMem
void test_valid_reinit_after_move_and_mut_ref_write_mem() {
    TelosModule mod;
    mod.ir_version = 3;
    mod.module_name = "reinit_and_writemem";
    mod.structs.push_back(make_point_struct());

    ExternFuncDecl make_own;
    make_own.id = "extern:make_own";
    make_own.c_name = "make_own_i32";
    make_own.ret_type = TelosType::make_own(TelosType{TypeKind::I32});
    make_own.effects = EffectBits::Ffi;
    mod.externs.push_back(std::move(make_own));

    ExternFuncDecl drop_own;
    drop_own.id = "extern:drop_own";
    drop_own.c_name = "drop_own_i32";
    drop_own.params = {ParamDecl{"x", TelosType::make_own(TelosType{TypeKind::I32})}};
    drop_own.ret_type = TelosType{TypeKind::Void};
    drop_own.effects = EffectBits::Ffi;
    mod.externs.push_back(std::move(drop_own));

    FuncDecl reinit_fn;
    reinit_fn.id = "fn:reinit";
    reinit_fn.name = "reinit";
    reinit_fn.ret_type = TelosType{TypeKind::Void};
    reinit_fn.effects = EffectBits::Ffi;
    reinit_fn.body.push_back(Stmt::Let{
        "a",
        TelosType::make_own(TelosType{TypeKind::I32}),
        Expr::make_call("extern:make_own", {}),
    });
    reinit_fn.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:drop_own", {Expr::make_var("a")})});
    reinit_fn.body.push_back(Stmt::Assign{"a", Expr::make_call("extern:make_own", {})});
    reinit_fn.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:drop_own", {Expr::make_var("a")})});
    reinit_fn.body.push_back(Stmt::Return{std::nullopt});
    mod.functions.push_back(std::move(reinit_fn));

    // Mutating through mut_ref<Point> and mut_ref<i32> requires WriteMem
    FuncDecl mut_fn;
    mut_fn.id = "fn:mutate";
    mut_fn.name = "mutate";
    mut_fn.params = {
        ParamDecl{"p", TelosType::make_mut_ref(TelosType::make_struct("Point"))},
        ParamDecl{"out", TelosType::make_mut_ref(TelosType{TypeKind::I32})},
    };
    mut_fn.ret_type = TelosType{TypeKind::Void};
    mut_fn.effects = EffectBits::Pure;  // Missing WriteMem first!
    mut_fn.body.push_back(Stmt::make_field_set("p", "x", Expr::make_i32(7)));
    mut_fn.body.push_back(Stmt::make_deref_assign(
        "out",
        Expr::make_binary(BinaryOp::Add, Expr::make_deref(Expr::make_var("out")), Expr::make_i32(1))));
    mut_fn.body.push_back(Stmt::Return{std::nullopt});
    mod.functions.push_back(std::move(mut_fn));

    // Fails typecheck without WriteMem
    const auto tc_missing = TelosTypeChecker{}.check(mod);
    CHECK(!tc_missing.ok);
    CHECK(has_diag_code(tc_missing.diagnostics, "MissingEffect"));

    // Passes both typecheck and borrow check once WriteMem is declared
    mod.functions[1].effects = EffectBits::WriteMem;
    const auto tc_ok = TelosTypeChecker{}.check(mod);
    CHECK(tc_ok.ok);
    CHECK(tc_ok.diagnostics.empty());

    const auto bc_ok = TelosBorrowChecker{}.check(mod);
    CHECK(bc_ok.ok);
    CHECK(bc_ok.diagnostics.empty());
}

// 8. Exhaustive vs NonExhaustiveMatch, RecursiveType, BorrowInAggregate, and TelosPatch struct/enum ops
void test_match_recursive_borrow_in_aggregate_and_patch() {
    // 8a. Exhaustive Match on Result<i32, i32> & custom EnumDecl
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "match_test";
        mod.enums.push_back(EnumDecl{
            "Status",
            {
                VariantDecl{"Ready", std::nullopt},
                VariantDecl{"Fail", TelosType{TypeKind::I32}},
            },
        });

        FuncDecl f_res;
        f_res.id = "fn:unwrap_res";
        f_res.name = "unwrap_res";
        f_res.params = {ParamDecl{"r", TelosType::make_result(TelosType{TypeKind::I32}, TelosType{TypeKind::I32})}};
        f_res.ret_type = TelosType{TypeKind::I32};
        f_res.body.push_back(Stmt::make_match(
            Expr::make_var("r"),
            {
                MatchArm{"Ok", "v", {Stmt::Return{Expr::make_var("v")}}},
                MatchArm{"Err", "e", {Stmt::Return{Expr::make_var("e")}}},
            }));
        mod.functions.push_back(std::move(f_res));

        FuncDecl f_enum;
        f_enum.id = "fn:status_code";
        f_enum.name = "status_code";
        f_enum.params = {ParamDecl{"s", TelosType::make_enum("Status")}};
        f_enum.ret_type = TelosType{TypeKind::I32};
        f_enum.body.push_back(Stmt::make_match(
            Expr::make_var("s"),
            {
                MatchArm{"Ready", std::nullopt, {Stmt::Return{Expr::make_i32(0)}}},
                MatchArm{"Fail", "code", {Stmt::Return{Expr::make_var("code")}}},
            }));
        mod.functions.push_back(std::move(f_enum));

        const auto tc_ok = TelosTypeChecker{}.check(mod);
        CHECK(tc_ok.ok);
        CHECK(tc_ok.diagnostics.empty());
        CHECK(TelosBorrowChecker{}.check(mod).ok);

        // Remove Err arm -> NonExhaustiveMatch
        auto& match_res = std::get<Stmt::Match>(mod.functions[0].body[0].node);
        match_res.arms.pop_back();
        const auto tc_nonex = TelosTypeChecker{}.check(mod);
        CHECK(!tc_nonex.ok);
        CHECK(has_diag_code(tc_nonex.diagnostics, "NonExhaustiveMatch"));
    }

    // 8b. RecursiveType (direct and mutual struct cycle)
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "recursive_type";
        mod.structs.push_back(StructDecl{
            "NodeA",
            {FieldDecl{"b", TelosType::make_struct("NodeB")}},
        });
        mod.structs.push_back(StructDecl{
            "NodeB",
            {FieldDecl{"a", TelosType::make_struct("NodeA")}},
        });

        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "RecursiveType"));
    }

    // 8c. BorrowInAggregate (Ref inside struct field and MutRef inside enum payload)
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "borrow_in_agg";
        mod.structs.push_back(StructDecl{
            "BadRefStruct",
            {FieldDecl{"r", TelosType::make_ref(TelosType{TypeKind::I32})}},
        });
        mod.enums.push_back(EnumDecl{
            "BadRefEnum",
            {VariantDecl{"Hold", TelosType::make_mut_ref(TelosType{TypeKind::I32})}},
        });

        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "BorrowInAggregate"));
    }

    // 8d. TelosPatch struct & enum upsert/remove via TelosVerifier::apply_and_verify_patch
    {
        TelosModule base;
        base.ir_version = 3;
        base.module_name = "patch_types";
        base.structs.push_back(StructDecl{"OldStruct", {FieldDecl{"a", TelosType{TypeKind::I32}}}});
        base.enums.push_back(EnumDecl{"OldEnum", {VariantDecl{"A", std::nullopt}}});

        TelosPatch patch;
        patch.remove_struct_names = {"OldStruct"};
        patch.remove_enum_names = {"OldEnum"};
        patch.upsert_structs.push_back(make_point_struct());
        patch.upsert_enums.push_back(EnumDecl{
            "Flag",
            {VariantDecl{"Off", std::nullopt}, VariantDecl{"On", TelosType{TypeKind::I32}}},
        });

        // Also round-trip TelosPatch JSON with struct/enum fields
        const std::string pjson = encode_patch_json(patch);
        const auto pdec = decode_patch_json(pjson);
        CHECK(pdec.ok);
        CHECK(pdec.value == patch);

        const auto patched = TelosVerifier::apply_and_verify_patch(base, patch);
        CHECK(patched.ok);
        CHECK(patched.verified.has_value());
        if (patched.verified.has_value()) {
            CHECK(patched.verified->module().structs.size() == 1);
            CHECK(patched.verified->module().structs[0].name == "Point");
            CHECK(patched.verified->module().enums.size() == 1);
            CHECK(patched.verified->module().enums[0].name == "Flag");
        }
    }
}

// 9. Second-class scoped borrows: local let ref/mut_ref, extern ret ref/mut_ref, nested borrows
void test_second_class_scoped_borrows() {
    // 9a. Local `let r: ref<i32>` & `let m: mut_ref<i32>` rejected
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "local_borrow_bad";
        FuncDecl fn;
        fn.id = "fn:bad_local_ref";
        fn.name = "bad_local_ref";
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(1)});
        fn.body.push_back(Stmt::Let{
            "r", TelosType::make_ref(TelosType{TypeKind::I32}), Expr::make_borrow("x")});
        fn.body.push_back(Stmt::Let{
            "m", TelosType::make_mut_ref(TelosType{TypeKind::I32}), Expr::make_borrow_mut("x")});
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "EscapingBorrow"));

        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "EscapingBorrow"));
    }

    // 9b. ExternFuncDecl returning ref/mut_ref rejected
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "extern_ret_borrow_bad";
        ExternFuncDecl ext;
        ext.id = "extern:bad_ret";
        ext.c_name = "bad_ret";
        ext.ret_type = TelosType::make_mut_ref(TelosType{TypeKind::I32});
        ext.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(ext));

        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "EscapingBorrow"));

        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "EscapingBorrow"));
    }

    // 9c. Nested borrow param type `ref<mut_ref<i32>>` AND `borrow(r)` on a ref param rejected
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "nested_borrow_bad";

        FuncDecl f1;
        f1.id = "fn:nested_param";
        f1.name = "nested_param";
        f1.params = {ParamDecl{"p", TelosType::make_ref(TelosType::make_mut_ref(TelosType{TypeKind::I32}))}};
        f1.ret_type = TelosType{TypeKind::Void};
        f1.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(f1));

        ExternFuncDecl sink;
        sink.id = "extern:sink";
        sink.c_name = "sink";
        sink.params = {ParamDecl{"a", TelosType::make_ref(TelosType{TypeKind::I32})}};
        sink.ret_type = TelosType{TypeKind::Void};
        sink.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(sink));

        FuncDecl f2;
        f2.id = "fn:reborrow_param";
        f2.name = "reborrow_param";
        f2.params = {ParamDecl{"r", TelosType::make_ref(TelosType{TypeKind::I32})}};
        f2.ret_type = TelosType{TypeKind::Void};
        f2.effects = EffectBits::Ffi;
        f2.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:sink", {Expr::make_borrow("r")})});
        f2.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(f2));

        const auto tc = TelosTypeChecker{}.check(mod);
        CHECK(!tc.ok);
        CHECK(has_diag_code(tc.diagnostics, "NestedBorrow"));

        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "NestedBorrow"));
    }

    // 9d. Rebinding `ref<i32>` or `mut_ref<i32>` parameter via Stmt::Assign rejected as EscapingBorrow
    {
        for (const bool is_mut : {false, true}) {
            TelosModule mod;
            mod.ir_version = 3;
            mod.module_name = is_mut ? "rebind_mut_ref_bad" : "rebind_ref_bad";

            FuncDecl fn;
            fn.id = "fn:rebind";
            fn.name = "rebind";
            fn.params = {ParamDecl{
                "r",
                is_mut ? TelosType::make_mut_ref(TelosType{TypeKind::I32})
                       : TelosType::make_ref(TelosType{TypeKind::I32}),
            }};
            fn.ret_type = TelosType{TypeKind::Void};
            fn.body.push_back(Stmt::Let{"local_x", TelosType{TypeKind::I32}, Expr::make_i32(7)});
            fn.body.push_back(Stmt::Assign{
                "r",
                is_mut ? Expr::make_borrow_mut("local_x") : Expr::make_borrow("local_x"),
            });
            fn.body.push_back(Stmt::Return{std::nullopt});
            mod.functions.push_back(std::move(fn));

            const auto tc = TelosTypeChecker{}.check(mod);
            CHECK(!tc.ok);
            CHECK(has_diag_code(tc.diagnostics, "EscapingBorrow"));

            const auto bc = TelosBorrowChecker{}.check(mod);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "EscapingBorrow"));
        }
    }
}

// 10. Simultaneous borrow(p) + moving var(p) on affine p -> BorrowConflict; borrow(p) + Copy field passes
void test_shared_borrow_plus_affine_move_conflict() {
    TelosModule mod;
    mod.ir_version = 3;
    mod.module_name = "shared_plus_move";
    mod.structs.push_back(make_point_struct());

    ExternFuncDecl take_both;
    take_both.id = "extern:take_both";
    take_both.c_name = "take_both";
    take_both.params = {
        ParamDecl{"r", TelosType::make_ref(TelosType::make_own(TelosType::make_struct("Point")))},
        ParamDecl{"v", TelosType::make_own(TelosType::make_struct("Point"))},
    };
    take_both.ret_type = TelosType{TypeKind::Void};
    take_both.effects = EffectBits::Ffi;
    mod.externs.push_back(std::move(take_both));

    ExternFuncDecl take_ref_and_i32;
    take_ref_and_i32.id = "extern:take_ref_and_i32";
    take_ref_and_i32.c_name = "take_ref_and_i32";
    take_ref_and_i32.params = {
        ParamDecl{"r", TelosType::make_ref(TelosType::make_own(TelosType::make_struct("Point")))},
        ParamDecl{"x", TelosType{TypeKind::I32}},
    };
    take_ref_and_i32.ret_type = TelosType{TypeKind::Void};
    take_ref_and_i32.effects = EffectBits::Ffi;
    mod.externs.push_back(std::move(take_ref_and_i32));

    // Valid: shared borrow(p) + Copy field read p.x
    {
        TelosModule ok_mod = mod;
        FuncDecl fn;
        fn.id = "fn:ok_read";
        fn.name = "ok_read";
        fn.params = {ParamDecl{"p", TelosType::make_own(TelosType::make_struct("Point"))}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Ffi;
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("extern:take_ref_and_i32",
                            {Expr::make_borrow("p"), Expr::make_field_get(Expr::make_var("p"), "x")}),
        });
        fn.body.push_back(Stmt::Return{std::nullopt});
        ok_mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(ok_mod).ok);
        CHECK(TelosBorrowChecker{}.check(ok_mod).ok);
    }

    // Invalid: shared borrow(p) + moving var(p) -> BorrowConflict
    {
        TelosModule bad_mod = mod;
        FuncDecl fn;
        fn.id = "fn:bad_move";
        fn.name = "bad_move";
        fn.params = {ParamDecl{"p", TelosType::make_own(TelosType::make_struct("Point"))}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Ffi;
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("extern:take_both", {Expr::make_borrow("p"), Expr::make_var("p")}),
        });
        fn.body.push_back(Stmt::Return{std::nullopt});
        bad_mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(bad_mod).ok);
        const auto bc = TelosBorrowChecker{}.check(bad_mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "BorrowConflict"));
    }
}

// 11. Nested FieldGet: double-move o.inner.h -> UseAfterMove, valid Copy leaf r.box.x, invalid r.inner.h -> MoveOutOfBorrow
void test_nested_field_get_moves_and_copy_leaf_through_borrow() {
    // 11a. Double-move through nested field projection o.inner.h
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "nested_field_double_move";
        mod.structs.push_back(StructDecl{
            "Inner", {FieldDecl{"h", TelosType::make_handle("File")}}});
        mod.structs.push_back(StructDecl{
            "Outer", {FieldDecl{"inner", TelosType::make_struct("Inner")}}});

        FuncDecl fn;
        fn.id = "fn:double_move";
        fn.name = "double_move";
        fn.params = {ParamDecl{"o", TelosType::make_struct("Outer")}};
        fn.ret_type = TelosType::make_handle("File");
        fn.body.push_back(Stmt::Let{
            "h1",
            TelosType::make_handle("File"),
            Expr::make_field_get(Expr::make_field_get(Expr::make_var("o"), "inner"), "h"),
        });
        fn.body.push_back(Stmt::Let{
            "h2",
            TelosType::make_handle("File"),
            Expr::make_field_get(Expr::make_field_get(Expr::make_var("o"), "inner"), "h"),
        });
        fn.body.push_back(Stmt::Return{Expr::make_var("h2")});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UseAfterMove"));
    }

    // 11b. Valid Copy leaf through ref<Outer> where Outer { box: own<Point> }, Point { x: i32 }
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "copy_leaf_through_borrow";
        mod.structs.push_back(make_point_struct());
        mod.structs.push_back(StructDecl{
            "Outer", {FieldDecl{"box", TelosType::make_own(TelosType::make_struct("Point"))}}});

        FuncDecl fn;
        fn.id = "fn:read_x";
        fn.name = "read_x";
        fn.params = {ParamDecl{"r", TelosType::make_ref(TelosType::make_struct("Outer"))}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{
            Expr::make_field_get(Expr::make_field_get(Expr::make_var("r"), "box"), "x"),
        });
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(bc.ok);
        CHECK(bc.diagnostics.empty());
    }

    // 11c. Non-Copy nested leaf through ref<Outer> -> MoveOutOfBorrow
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "nested_move_out_of_borrow";
        mod.structs.push_back(StructDecl{
            "Inner", {FieldDecl{"h", TelosType::make_handle("File")}}});
        mod.structs.push_back(StructDecl{
            "Outer", {FieldDecl{"inner", TelosType::make_struct("Inner")}}});

        FuncDecl fn;
        fn.id = "fn:steal";
        fn.name = "steal";
        fn.params = {ParamDecl{"r", TelosType::make_ref(TelosType::make_struct("Outer"))}};
        fn.ret_type = TelosType::make_handle("File");
        fn.body.push_back(Stmt::Return{
            Expr::make_field_get(Expr::make_field_get(Expr::make_var("r"), "inner"), "h"),
        });
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "MoveOutOfBorrow"));
    }
}

// 12. FieldSet/DerefAssign RHS moving receiver, If/Match MaybeMoved vs early-return, While re-init,
//     SliceIndex MoveOutOfBorrow, and shadowed scopes
void test_rhs_move_branch_joins_while_reinit_slice_and_shadowing() {
    // 12a. FieldSet moving receiver in RHS -> UseAfterMove
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "fieldset_rhs_move";
        mod.structs.push_back(StructDecl{
            "Holder",
            {
                FieldDecl{"x", TelosType{TypeKind::I32}},
                FieldDecl{"h", TelosType::make_handle("File")},
            },
        });
        ExternFuncDecl eat;
        eat.id = "extern:eat";
        eat.c_name = "eat";
        eat.params = {ParamDecl{"v", TelosType::make_struct("Holder")}};
        eat.ret_type = TelosType{TypeKind::I32};
        eat.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(eat));

        FuncDecl fn;
        fn.id = "fn:bad_fs";
        fn.name = "bad_fs";
        fn.params = {ParamDecl{"p", TelosType::make_struct("Holder")}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Ffi;
        fn.body.push_back(Stmt::make_field_set(
            "p", "x", Expr::make_call("extern:eat", {Expr::make_var("p")})));
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UseAfterMove"));
    }

    // 12b. DerefAssign moving mut_ref receiver in RHS -> UseAfterMove
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "derefassign_rhs_move";
        ExternFuncDecl eat_ref;
        eat_ref.id = "extern:eat_ref";
        eat_ref.c_name = "eat_ref";
        eat_ref.params = {ParamDecl{"r", TelosType::make_mut_ref(TelosType{TypeKind::I32})}};
        eat_ref.ret_type = TelosType{TypeKind::I32};
        eat_ref.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(eat_ref));

        FuncDecl fn;
        fn.id = "fn:bad_da";
        fn.name = "bad_da";
        fn.params = {ParamDecl{"r", TelosType::make_mut_ref(TelosType{TypeKind::I32})}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Ffi | EffectBits::WriteMem;
        fn.body.push_back(Stmt::make_deref_assign(
            "r", Expr::make_call("extern:eat_ref", {Expr::make_var("r")})));
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UseAfterMove"));
    }

    // 12c. Conditional move in If -> MaybeMoved -> UseAfterMove, vs early-return arm -> OK
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "cond_move_join";
        ExternFuncDecl drop_h;
        drop_h.id = "extern:drop_h";
        drop_h.c_name = "drop_h";
        drop_h.params = {ParamDecl{"h", TelosType::make_handle("File")}};
        drop_h.ret_type = TelosType{TypeKind::Void};
        drop_h.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(drop_h));

        FuncDecl fn_bad;
        fn_bad.id = "fn:maybe_moved";
        fn_bad.name = "maybe_moved";
        fn_bad.params = {
            ParamDecl{"cond", TelosType{TypeKind::Bool}},
            ParamDecl{"h", TelosType::make_handle("File")},
        };
        fn_bad.ret_type = TelosType{TypeKind::Void};
        fn_bad.effects = EffectBits::Ffi;
        fn_bad.body.push_back(Stmt::If{
            Expr::make_var("cond"),
            {Stmt::ExprStmt{Expr::make_call("extern:drop_h", {Expr::make_var("h")})}},
            {},
        });
        fn_bad.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:drop_h", {Expr::make_var("h")})});
        fn_bad.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn_bad));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc_bad = TelosBorrowChecker{}.check(mod);
        CHECK(!bc_bad.ok);
        CHECK(has_diag_code(bc_bad.diagnostics, "UseAfterMove"));

        // Add early Return in then_body -> else fallthrough keeps h Owned -> OK!
        auto& if_s = std::get<Stmt::If>(mod.functions[0].body[0].node);
        if_s.then_body.push_back(Stmt::Return{std::nullopt});
        const auto bc_ok = TelosBorrowChecker{}.check(mod);
        CHECK(bc_ok.ok);
        CHECK(bc_ok.diagnostics.empty());
    }

    // 12c-ii. Conditional move in Match -> MaybeMoved -> UseAfterMove, vs early-return arm -> OK
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "match_cond_move_join";
        mod.enums.push_back(EnumDecl{
            "Flag",
            {
                VariantDecl{"Yes", std::nullopt},
                VariantDecl{"No", std::nullopt},
            },
        });
        ExternFuncDecl drop_h;
        drop_h.id = "extern:drop_h";
        drop_h.c_name = "drop_h";
        drop_h.params = {ParamDecl{"h", TelosType::make_handle("File")}};
        drop_h.ret_type = TelosType{TypeKind::Void};
        drop_h.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(drop_h));

        FuncDecl fn;
        fn.id = "fn:match_maybe_moved";
        fn.name = "match_maybe_moved";
        fn.params = {
            ParamDecl{"f", TelosType::make_enum("Flag")},
            ParamDecl{"h", TelosType::make_handle("File")},
        };
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Ffi;
        fn.body.push_back(Stmt::make_match(
            Expr::make_var("f"),
            {
                MatchArm{"Yes", std::nullopt,
                         {Stmt::ExprStmt{Expr::make_call("extern:drop_h", {Expr::make_var("h")})}}},
                MatchArm{"No", std::nullopt, {}},
            }));
        fn.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:drop_h", {Expr::make_var("h")})});
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc_bad = TelosBorrowChecker{}.check(mod);
        CHECK(!bc_bad.ok);
        CHECK(has_diag_code(bc_bad.diagnostics, "UseAfterMove"));

        // Early Return in Yes arm leaves only No arm falling through -> h stays Owned -> OK!
        auto& ms = std::get<Stmt::Match>(mod.functions[0].body[0].node);
        ms.arms[0].body.push_back(Stmt::Return{std::nullopt});
        const auto bc_ok = TelosBorrowChecker{}.check(mod);
        CHECK(bc_ok.ok);
        CHECK(bc_ok.diagnostics.empty());
    }

    // 12g. Fail-closed depth limits: is_copy_type returns false > kMaxTypeDepth, borrow check emits DepthLimitExceeded > kMaxIrDepth
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "depth_fail_closed";

        TelosType deep_res{TypeKind::I32};
        for (uint32_t i = 0; i <= kMaxTypeDepth + 1; ++i) {
            deep_res = TelosType::make_result(std::move(deep_res), TelosType{TypeKind::I32});
        }
        CHECK(!is_copy_type(deep_res, mod));

        Expr deep_expr = Expr::make_i32(1);
        for (uint32_t i = 0; i <= kMaxIrDepth + 2; ++i) {
            deep_expr = Expr::make_unary(UnaryOp::Neg, std::move(deep_expr));
        }
        FuncDecl fn;
        fn.id = "fn:deep_e";
        fn.name = "deep_e";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Return{std::move(deep_expr)});
        mod.functions.push_back(std::move(fn));

        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "DepthLimitExceeded"));
    }

    // 12d. Valid re-initialization inside While loop
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "while_reinit_ok";
        ExternFuncDecl mk;
        mk.id = "extern:mk";
        mk.c_name = "mk";
        mk.ret_type = TelosType::make_handle("File");
        mk.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(mk));
        ExternFuncDecl drop_h;
        drop_h.id = "extern:drop_h";
        drop_h.c_name = "drop_h";
        drop_h.params = {ParamDecl{"h", TelosType::make_handle("File")}};
        drop_h.ret_type = TelosType{TypeKind::Void};
        drop_h.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(drop_h));

        FuncDecl fn;
        fn.id = "fn:reinit_loop";
        fn.name = "reinit_loop";
        fn.params = {ParamDecl{"n", TelosType{TypeKind::I32}}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Ffi;
        fn.body.push_back(Stmt::Let{"h", TelosType::make_handle("File"), Expr::make_call("extern:mk", {})});
        fn.body.push_back(Stmt::Let{"i", TelosType{TypeKind::I32}, Expr::make_i32(0)});
        fn.body.push_back(Stmt::make_while(
            Expr::make_binary(BinaryOp::Lt, Expr::make_var("i"), Expr::make_var("n")),
            {},
            std::nullopt,
            {
                Stmt::ExprStmt{Expr::make_call("extern:drop_h", {Expr::make_var("h")})},
                Stmt::Assign{"h", Expr::make_call("extern:mk", {})},
                Stmt::Assign{"i", Expr::make_binary(BinaryOp::Add, Expr::make_var("i"), Expr::make_i32(1))},
            }));
        fn.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:drop_h", {Expr::make_var("h")})});
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(bc.ok);
        CHECK(bc.diagnostics.empty());
    }

    // 12e. SliceIndex on slice<own<i32>> -> MoveOutOfBorrow
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "slice_move_out";
        FuncDecl fn;
        fn.id = "fn:bad_slice_idx";
        fn.name = "bad_slice_idx";
        fn.params = {ParamDecl{"s", TelosType::make_slice(TelosType::make_own(TelosType{TypeKind::I32}))}};
        fn.ret_type = TelosType::make_own(TelosType{TypeKind::I32});
        fn.body.push_back(Stmt::Return{Expr::make_slice_index(Expr::make_var("s"), Expr::make_i64(0))});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "MoveOutOfBorrow"));
    }

    // 12f. Shadowed variables across nested scopes: moving inner `h` leaves outer `h` Owned
    {
        TelosModule mod;
        mod.ir_version = 3;
        mod.module_name = "shadowed_affine";
        ExternFuncDecl mk;
        mk.id = "extern:mk";
        mk.c_name = "mk";
        mk.ret_type = TelosType::make_handle("File");
        mk.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(mk));
        ExternFuncDecl drop_h;
        drop_h.id = "extern:drop_h";
        drop_h.c_name = "drop_h";
        drop_h.params = {ParamDecl{"h", TelosType::make_handle("File")}};
        drop_h.ret_type = TelosType{TypeKind::Void};
        drop_h.effects = EffectBits::Ffi;
        mod.externs.push_back(std::move(drop_h));

        FuncDecl fn;
        fn.id = "fn:shadow_ok";
        fn.name = "shadow_ok";
        fn.params = {ParamDecl{"cond", TelosType{TypeKind::Bool}}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Ffi;
        fn.body.push_back(Stmt::Let{"h", TelosType::make_handle("File"), Expr::make_call("extern:mk", {})});
        fn.body.push_back(Stmt::If{
            Expr::make_var("cond"),
            {
                Stmt::Let{"h", TelosType::make_handle("File"), Expr::make_call("extern:mk", {})},
                Stmt::ExprStmt{Expr::make_call("extern:drop_h", {Expr::make_var("h")})},
            },
            {},
        });
        fn.body.push_back(Stmt::ExprStmt{Expr::make_call("extern:drop_h", {Expr::make_var("h")})});
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(bc.ok);
        CHECK(bc.diagnostics.empty());
    }
}

void test_v4_must_join_pinned_borrows_mut_slice_and_globals() {
    // 13a. Copy classification for v4 types
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "v4_copy_kinds";
        CHECK(is_copy_type(TelosType{TypeKind::U32}, mod));
        CHECK(is_copy_type(TelosType{TypeKind::U64}, mod));
        CHECK(is_copy_type(TelosType{TypeKind::F32}, mod));
        CHECK(is_copy_type(TelosType{TypeKind::F64}, mod));
        CHECK(!is_copy_type(TelosType::make_mut_slice(TelosType{TypeKind::I32}), mod));
        CHECK(!is_copy_type(TelosType::make_box(TelosType{TypeKind::I32}), mod));
        CHECK(!is_copy_type(TelosType::make_buf(TelosType{TypeKind::I32}), mod));
        CHECK(!is_copy_type(TelosType::make_mutex(TelosType{TypeKind::I64}), mod));
        CHECK(!is_copy_type(TelosType::make_atomic(TelosType{TypeKind::I64}), mod));
        CHECK(!is_copy_type(TelosType::make_thread_handle(TelosType{TypeKind::I32}), mod));
    }

    auto make_noop_worker = []() {
        FuncDecl w;
        w.id = "fn:worker";
        w.name = "worker";
        w.ret_type = TelosType{TypeKind::I32};
        w.body.push_back(Stmt::Return{Expr::make_i32(1)});
        return w;
    };

    // 13b. UnjoinedThread: return without join
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "unjoined_ret";
        mod.functions.push_back(make_noop_worker());

        FuncDecl fn;
        fn.id = "fn:bad";
        fn.name = "bad";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Thread;
        fn.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
            Expr::make_spawn("fn:worker", {}),
        });
        fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UnjoinedThread"));
    }

    // 13c. UnjoinedThread: joined only in then branch of If (MaybeJoined)
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "unjoined_branch";
        mod.functions.push_back(make_noop_worker());

        FuncDecl fn;
        fn.id = "fn:bad";
        fn.name = "bad";
        fn.params = {ParamDecl{"flag", TelosType{TypeKind::Bool}}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Thread;
        fn.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
            Expr::make_spawn("fn:worker", {}),
        });
        fn.body.push_back(Stmt::If{
            Expr::make_var("flag"),
            {Stmt::ExprStmt{Expr::make_join("t")}},
            {},
        });
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UnjoinedThread"));
    }

    // 13d. UnjoinedThread: overwrite handle before joining AND spawn in While without joining
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "unjoined_overwrite";
        mod.functions.push_back(make_noop_worker());

        FuncDecl fn;
        fn.id = "fn:bad_overwrite";
        fn.name = "bad_overwrite";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Thread;
        fn.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
            Expr::make_spawn("fn:worker", {}),
        });
        fn.body.push_back(Stmt::Assign{"t", Expr::make_spawn("fn:worker", {})});
        fn.body.push_back(Stmt::Return{Expr::make_join("t")});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UnjoinedThread"));
    }
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "unjoined_while";
        mod.functions.push_back(make_noop_worker());

        FuncDecl fn;
        fn.id = "fn:bad_while";
        fn.name = "bad_while";
        fn.params = {ParamDecl{"cond", TelosType{TypeKind::Bool}}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Thread;
        fn.body.push_back(Stmt::make_while(
            Expr::make_var("cond"), {}, std::nullopt,
            {
                Stmt::Let{
                    "t", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
                    Expr::make_spawn("fn:worker", {}),
                },
            }));
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UnjoinedThread"));
    }

    // 13e. SpawnedBorrowConflict before join, and valid mutation AFTER join
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "pinned_borrow_conflict";

        FuncDecl reader;
        reader.id = "fn:reader";
        reader.name = "reader";
        reader.params = {
            ParamDecl{"rx", TelosType::make_ref(TelosType{TypeKind::I32})},
            ParamDecl{"rs", TelosType::make_slice(TelosType{TypeKind::I32})},
        };
        reader.ret_type = TelosType{TypeKind::I32};
        reader.body.push_back(Stmt::Return{Expr::make_deref(Expr::make_var("rx"))});
        mod.functions.push_back(std::move(reader));

        FuncDecl bad_fn;
        bad_fn.id = "fn:bad";
        bad_fn.name = "bad";
        bad_fn.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::I32})}};
        bad_fn.ret_type = TelosType{TypeKind::I32};
        bad_fn.effects = EffectBits::Thread;
        bad_fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(10)});
        bad_fn.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
            Expr::make_spawn("fn:reader", {Expr::make_borrow("x"), Expr::make_buf_as_slice("b")}),
        });
        bad_fn.body.push_back(Stmt::Assign{"x", Expr::make_i32(20)});
        bad_fn.body.push_back(Stmt::make_slice_set("b", Expr::make_i64(0), Expr::make_i32(5)));
        bad_fn.body.push_back(Stmt::Return{Expr::make_join("t")});
        mod.functions.push_back(std::move(bad_fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        size_t pin_conflicts = 0;
        for (const auto& d : bc.diagnostics) {
            if (d.code == "SpawnedBorrowConflict") ++pin_conflicts;
        }
        CHECK(pin_conflicts == 2);

        // Now move mutations AFTER join(t) -> must PASS cleanly!
        auto& body = mod.functions[1].body;
        body.clear();
        body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(10)});
        body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
            Expr::make_spawn("fn:reader", {Expr::make_borrow("x"), Expr::make_buf_as_slice("b")}),
        });
        body.push_back(Stmt::Let{"r", TelosType{TypeKind::I32}, Expr::make_join("t")});
        body.push_back(Stmt::Assign{"x", Expr::make_i32(20)});
        body.push_back(Stmt::make_slice_set("b", Expr::make_i64(0), Expr::make_i32(5)));
        body.push_back(Stmt::Return{Expr::make_binary(BinaryOp::Add, Expr::make_var("r"), Expr::make_var("x"))});

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc_ok = TelosBorrowChecker{}.check(mod);
        CHECK(bc_ok.ok);
        CHECK(bc_ok.diagnostics.empty());
    }

    // 13f. Pinned Mutex/Atomic allows WithLock & Atomic* while pinned, still forbids moving!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "pinned_sync_ok";

        FuncDecl sync_worker;
        sync_worker.id = "fn:sync_worker";
        sync_worker.name = "sync_worker";
        sync_worker.params = {
            ParamDecl{"m", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I64}))},
            ParamDecl{"a", TelosType::make_ref(TelosType::make_atomic(TelosType{TypeKind::I64}))},
        };
        sync_worker.ret_type = TelosType{TypeKind::Void};
        sync_worker.effects = EffectBits::Lock;
        sync_worker.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m"), "g", {Stmt::make_deref_assign("g", Expr::make_i64(1))}));
        sync_worker.body.push_back(Stmt::ExprStmt{
            Expr::make_atomic_fetch_add(Expr::make_var("a"), Expr::make_i64(1), MemoryOrder::SeqCst)});
        sync_worker.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(sync_worker));

        FuncDecl ok_fn;
        ok_fn.id = "fn:ok_sync";
        ok_fn.name = "ok_sync";
        ok_fn.ret_type = TelosType{TypeKind::I64};
        ok_fn.effects = EffectBits::Lock | EffectBits::Thread;
        ok_fn.body.push_back(Stmt::Let{
            "m", TelosType::make_mutex(TelosType{TypeKind::I64}),
            Expr::make_mutex_new(TelosType{TypeKind::I64}, Expr::make_i64(0)),
        });
        ok_fn.body.push_back(Stmt::Let{
            "a", TelosType::make_atomic(TelosType{TypeKind::I64}),
            Expr::make_atomic_new(TelosType{TypeKind::I64}, Expr::make_i64(0)),
        });
        ok_fn.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:sync_worker", {Expr::make_borrow("m"), Expr::make_borrow("a")}),
        });
        ok_fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("m"), "g", {Stmt::make_deref_assign("g", Expr::make_i64(2))}));
        ok_fn.body.push_back(Stmt::Let{
            "v", TelosType{TypeKind::I64},
            Expr::make_atomic_fetch_add(Expr::make_var("a"), Expr::make_i64(1), MemoryOrder::SeqCst),
        });
        ok_fn.body.push_back(Stmt::ExprStmt{Expr::make_join("t")});
        ok_fn.body.push_back(Stmt::Return{Expr::make_var("v")});
        mod.functions.push_back(std::move(ok_fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(bc.ok);
        CHECK(bc.diagnostics.empty());
    }

    // 13g. MutSlice BorrowConflict & CannotMoveGlobal
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "mut_slice_and_global_move";
        mod.globals.push_back(GlobalDecl{
            "global:g", "g_m", TelosType::make_mutex(TelosType{TypeKind::I64}), Expr::make_i64(0)});

        FuncDecl take_two;
        take_two.id = "fn:take_two";
        take_two.name = "take_two";
        take_two.params = {
            ParamDecl{"ms", TelosType::make_mut_slice(TelosType{TypeKind::I32})},
            ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})},
        };
        take_two.ret_type = TelosType{TypeKind::Void};
        take_two.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(take_two));

        FuncDecl take_mtx;
        take_mtx.id = "fn:take_mtx";
        take_mtx.name = "take_mtx";
        take_mtx.params = {ParamDecl{"m", TelosType::make_mutex(TelosType{TypeKind::I64})}};
        take_mtx.ret_type = TelosType{TypeKind::Void};
        take_mtx.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(take_mtx));

        FuncDecl caller;
        caller.id = "fn:caller";
        caller.name = "caller";
        caller.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::I32})}};
        caller.ret_type = TelosType{TypeKind::Void};
        caller.body.push_back(Stmt::ExprStmt{
            Expr::make_call("fn:take_two",
                            {Expr::make_buf_as_mut_slice("b"), Expr::make_buf_as_slice("b")}),
        });
        caller.body.push_back(Stmt::ExprStmt{
            Expr::make_call("fn:take_mtx", {Expr::make_var("g_m")}),
        });
        caller.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(caller));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "BorrowConflict"));
        CHECK(has_diag_code(bc.diagnostics, "CannotMoveGlobal"));
    }
}

void test_v4_soundness_review_regressions() {
    // 1. BufAsSlice escape in Let, Return, StructInit -> EscapingBorrow in BorrowChecker
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "buf_as_slice_escape_bc";
        mod.structs.push_back(StructDecl{
            "Wrap", {FieldDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}}});

        FuncDecl fn_let;
        fn_let.id = "fn:esc_let";
        fn_let.name = "esc_let";
        fn_let.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::I32})}};
        fn_let.ret_type = TelosType{TypeKind::Void};
        fn_let.body.push_back(Stmt::Let{
            "s", TelosType::make_slice(TelosType{TypeKind::I32}), Expr::make_buf_as_slice("b")});
        fn_let.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn_let));

        FuncDecl fn_ret;
        fn_ret.id = "fn:esc_ret";
        fn_ret.name = "esc_ret";
        fn_ret.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::I32})}};
        fn_ret.ret_type = TelosType::make_slice(TelosType{TypeKind::I32});
        fn_ret.body.push_back(Stmt::Return{Expr::make_buf_as_slice("b")});
        mod.functions.push_back(std::move(fn_ret));

        FuncDecl fn_struct;
        fn_struct.id = "fn:esc_struct";
        fn_struct.name = "esc_struct";
        fn_struct.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::I32})}};
        fn_struct.ret_type = TelosType::make_struct("Wrap");
        fn_struct.body.push_back(Stmt::Return{
            Expr::make_struct_init("Wrap", {Expr::make_buf_as_slice("b")})});
        mod.functions.push_back(std::move(fn_struct));

        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        size_t esc = 0;
        for (const auto& d : bc.diagnostics) {
            if (d.code == "EscapingBorrow") ++esc;
        }
        CHECK(esc >= 3);
    }

    // 2. While back-edge pin growth exploit:
    //    let t = spawn(reader, borrow(x));
    //    while (cond) { y = 99; join(t); t = spawn(reader, borrow(y)); }
    //    join(t);  -> MUST emit SpawnedBorrowConflict!
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "while_backedge_pin_exploit";
        FuncDecl reader;
        reader.id = "fn:reader";
        reader.name = "reader";
        reader.params = {ParamDecl{"p", TelosType::make_ref(TelosType{TypeKind::I32})}};
        reader.ret_type = TelosType{TypeKind::I32};
        reader.body.push_back(Stmt::Return{Expr::make_deref(Expr::make_var("p"))});
        mod.functions.push_back(std::move(reader));

        FuncDecl main_fn;
        main_fn.id = "fn:exploit";
        main_fn.name = "exploit";
        main_fn.params = {ParamDecl{"cond", TelosType{TypeKind::Bool}}};
        main_fn.ret_type = TelosType{TypeKind::I32};
        main_fn.effects = EffectBits::Thread;
        main_fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(1)});
        main_fn.body.push_back(Stmt::Let{"y", TelosType{TypeKind::I32}, Expr::make_i32(2)});
        main_fn.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
            Expr::make_spawn("fn:reader", {Expr::make_borrow("x")})});
        main_fn.body.push_back(Stmt::make_while(
            Expr::make_var("cond"),
            {},
            std::nullopt,
            {
                Stmt::Assign{"y", Expr::make_i32(99)},
                Stmt::ExprStmt{Expr::make_join("t")},
                Stmt::Assign{"t", Expr::make_spawn("fn:reader", {Expr::make_borrow("y")})},
            }));
        main_fn.body.push_back(Stmt::Return{Expr::make_join("t")});
        mod.functions.push_back(std::move(main_fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "SpawnedBorrowConflict"));
    }

    // 3. Expr::Deref move-vs-borrow conflict in Call & Spawn for b: box<own<i32>>
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "box_deref_aliasing_conflict";
        FuncDecl take_both;
        take_both.id = "fn:take_both";
        take_both.name = "take_both";
        take_both.params = {
            ParamDecl{"r", TelosType::make_ref(TelosType::make_box(TelosType::make_own(TelosType{TypeKind::I32})))},
            ParamDecl{"v", TelosType::make_own(TelosType{TypeKind::I32})},
        };
        take_both.ret_type = TelosType{TypeKind::Void};
        take_both.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(take_both));

        FuncDecl bad_call;
        bad_call.id = "fn:bad_call";
        bad_call.name = "bad_call";
        bad_call.params = {ParamDecl{"b", TelosType::make_box(TelosType::make_own(TelosType{TypeKind::I32}))}};
        bad_call.ret_type = TelosType{TypeKind::Void};
        bad_call.body.push_back(Stmt::ExprStmt{
            Expr::make_call("fn:take_both", {Expr::make_borrow("b"), Expr::make_deref(Expr::make_var("b"))})});
        bad_call.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(bad_call));

        FuncDecl bad_spawn;
        bad_spawn.id = "fn:bad_spawn";
        bad_spawn.name = "bad_spawn";
        bad_spawn.params = {ParamDecl{"b", TelosType::make_box(TelosType::make_own(TelosType{TypeKind::I32}))}};
        bad_spawn.ret_type = TelosType{TypeKind::Void};
        bad_spawn.effects = EffectBits::Thread;
        bad_spawn.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::Void}),
            Expr::make_spawn("fn:take_both", {Expr::make_borrow("b"), Expr::make_deref(Expr::make_var("b"))})});
        bad_spawn.body.push_back(Stmt::ExprStmt{Expr::make_join("t")});
        bad_spawn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(bad_spawn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        size_t conflicts = 0;
        for (const auto& d : bc.diagnostics) {
            if (d.code == "BorrowConflict") ++conflicts;
        }
        CHECK(conflicts >= 2);
    }

    // 4. Stmt::WithLock re-entrancy (local & global) and root-mutex protection (borrow(m), s.mtx, borrow(m) inside lock)
    {
        auto check_conflict = [](const TelosModule& mod) {
            CHECK(TelosTypeChecker{}.check(mod).ok);
            const auto bc = TelosBorrowChecker{}.check(mod);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "BorrowConflict"));
        };

        // 4a. Nested local with_lock(m, g1, { with_lock(m, g2, ...) })
        {
            TelosModule mod;
            mod.ir_version = 4;
            mod.module_name = "reentrant_local_lock";
            FuncDecl fn;
            fn.id = "fn:f";
            fn.name = "f";
            fn.ret_type = TelosType{TypeKind::Void};
            fn.effects = EffectBits::Lock;
            fn.body.push_back(Stmt::Let{
                "m", TelosType::make_mutex(TelosType{TypeKind::I32}),
                Expr::make_mutex_new(TelosType{TypeKind::I32}, Expr::make_i32(0))});
            fn.body.push_back(Stmt::make_with_lock(
                Expr::make_var("m"), "g1",
                {Stmt::make_with_lock(Expr::make_var("m"), "g2",
                                      {Stmt::make_deref_assign("g2", Expr::make_i32(1))})}));
            fn.body.push_back(Stmt::Return{std::nullopt});
            mod.functions.push_back(std::move(fn));
            check_conflict(mod);
        }

        // 4b. Nested global with_lock(g_m, g1, { with_lock(g_m, g2, ...) })
        {
            TelosModule mod;
            mod.ir_version = 4;
            mod.module_name = "reentrant_global_lock";
            mod.globals.push_back(GlobalDecl{
                "global:gm", "g_m", TelosType::make_mutex(TelosType{TypeKind::I32}), Expr::make_i32(0)});
            FuncDecl fn;
            fn.id = "fn:f";
            fn.name = "f";
            fn.ret_type = TelosType{TypeKind::Void};
            fn.effects = EffectBits::Lock;
            fn.body.push_back(Stmt::make_with_lock(
                Expr::make_var("g_m"), "g1",
                {Stmt::make_with_lock(Expr::make_var("g_m"), "g2",
                                      {Stmt::make_deref_assign("g2", Expr::make_i32(1))})}));
            fn.body.push_back(Stmt::Return{std::nullopt});
            mod.functions.push_back(std::move(fn));
            check_conflict(mod);
        }

        // 4c. with_lock(borrow(m), g, { move(m) })
        {
            TelosModule mod;
            mod.ir_version = 4;
            mod.module_name = "move_borrowed_locked_mutex";
            FuncDecl consume;
            consume.id = "fn:consume";
            consume.name = "consume";
            consume.params = {ParamDecl{"m", TelosType::make_mutex(TelosType{TypeKind::I32})}};
            consume.ret_type = TelosType{TypeKind::Void};
            consume.body.push_back(Stmt::Return{std::nullopt});
            mod.functions.push_back(std::move(consume));

            FuncDecl fn;
            fn.id = "fn:f";
            fn.name = "f";
            fn.ret_type = TelosType{TypeKind::Void};
            fn.effects = EffectBits::Lock;
            fn.body.push_back(Stmt::Let{
                "m", TelosType::make_mutex(TelosType{TypeKind::I32}),
                Expr::make_mutex_new(TelosType{TypeKind::I32}, Expr::make_i32(0))});
            fn.body.push_back(Stmt::make_with_lock(
                Expr::make_borrow("m"), "g",
                {Stmt::ExprStmt{Expr::make_call("fn:consume", {Expr::make_var("m")})}}));
            fn.body.push_back(Stmt::Return{std::nullopt});
            mod.functions.push_back(std::move(fn));
            check_conflict(mod);
        }

        // 4d. with_lock(s.mtx, g, { move(s) })
        {
            TelosModule mod;
            mod.ir_version = 4;
            mod.module_name = "move_struct_holding_locked_mutex";
            mod.structs.push_back(StructDecl{
                "BoxedLock", {FieldDecl{"mtx", TelosType::make_mutex(TelosType{TypeKind::I32})}}});
            FuncDecl consume;
            consume.id = "fn:consume_s";
            consume.name = "consume_s";
            consume.params = {ParamDecl{"s", TelosType::make_struct("BoxedLock")}};
            consume.ret_type = TelosType{TypeKind::Void};
            consume.body.push_back(Stmt::Return{std::nullopt});
            mod.functions.push_back(std::move(consume));

            FuncDecl fn;
            fn.id = "fn:f";
            fn.name = "f";
            fn.ret_type = TelosType{TypeKind::Void};
            fn.effects = EffectBits::Lock;
            fn.body.push_back(Stmt::Let{
                "s", TelosType::make_struct("BoxedLock"),
                Expr::make_struct_init("BoxedLock", {Expr::make_mutex_new(TelosType{TypeKind::I32}, Expr::make_i32(0))})});
            fn.body.push_back(Stmt::make_with_lock(
                Expr::make_field_get(Expr::make_var("s"), "mtx"), "g",
                {Stmt::ExprStmt{Expr::make_call("fn:consume_s", {Expr::make_var("s")})}}));
            fn.body.push_back(Stmt::Return{std::nullopt});
            mod.functions.push_back(std::move(fn));
            check_conflict(mod);
        }

        // 4e. with_lock(m, g, { call(f, g, borrow(m)) })
        {
            TelosModule mod;
            mod.ir_version = 4;
            mod.module_name = "reborrow_locked_mutex_in_call";
            FuncDecl helper;
            helper.id = "fn:helper";
            helper.name = "helper";
            helper.params = {
                ParamDecl{"g", TelosType::make_mut_ref(TelosType{TypeKind::I32})},
                ParamDecl{"m", TelosType::make_ref(TelosType::make_mutex(TelosType{TypeKind::I32}))},
            };
            helper.ret_type = TelosType{TypeKind::Void};
            helper.body.push_back(Stmt::Return{std::nullopt});
            mod.functions.push_back(std::move(helper));

            FuncDecl fn;
            fn.id = "fn:f";
            fn.name = "f";
            fn.ret_type = TelosType{TypeKind::Void};
            fn.effects = EffectBits::Lock;
            fn.body.push_back(Stmt::Let{
                "m", TelosType::make_mutex(TelosType{TypeKind::I32}),
                Expr::make_mutex_new(TelosType{TypeKind::I32}, Expr::make_i32(0))});
            fn.body.push_back(Stmt::make_with_lock(
                Expr::make_var("m"), "g",
                {Stmt::ExprStmt{Expr::make_call("fn:helper", {Expr::make_var("g"), Expr::make_borrow("m")})}}));
            fn.body.push_back(Stmt::Return{std::nullopt});
            mod.functions.push_back(std::move(fn));
            check_conflict(mod);
        }
    }

    // 5. Standalone BorrowChecker rejects discarded ExprStmt{Spawn} & nested Spawn in Call -> UnjoinedThread
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "unbound_spawn_standalone";
        FuncDecl worker;
        worker.id = "fn:w";
        worker.name = "w";
        worker.ret_type = TelosType{TypeKind::I32};
        worker.body.push_back(Stmt::Return{Expr::make_i32(1)});
        mod.functions.push_back(std::move(worker));

        FuncDecl fn;
        fn.id = "fn:f";
        fn.name = "f";
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Thread;
        fn.body.push_back(Stmt::ExprStmt{Expr::make_spawn("fn:w", {})});
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("fn:unknown", {Expr::make_spawn("fn:unknown_worker", {})})});
        fn.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(fn));

        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        size_t unjoined = 0;
        for (const auto& d : bc.diagnostics) {
            if (d.code == "UnjoinedThread") ++unjoined;
        }
        CHECK(unjoined == 2);
    }

    // 6. Double join(t) -> UseAfterMove, and BorrowMut on pinned var -> SpawnedBorrowConflict
    {
        TelosModule mod;
        mod.ir_version = 4;
        mod.module_name = "double_join_and_pinned_mut_borrow";
        FuncDecl reader;
        reader.id = "fn:reader";
        reader.name = "reader";
        reader.params = {ParamDecl{"p", TelosType::make_ref(TelosType{TypeKind::I32})}};
        reader.ret_type = TelosType{TypeKind::I32};
        reader.body.push_back(Stmt::Return{Expr::make_deref(Expr::make_var("p"))});
        mod.functions.push_back(std::move(reader));

        FuncDecl writer;
        writer.id = "fn:writer";
        writer.name = "writer";
        writer.params = {ParamDecl{"p", TelosType::make_mut_ref(TelosType{TypeKind::I32})}};
        writer.ret_type = TelosType{TypeKind::Void};
        writer.effects = EffectBits::WriteMem;
        writer.body.push_back(Stmt::make_deref_assign("p", Expr::make_i32(7)));
        writer.body.push_back(Stmt::Return{std::nullopt});
        mod.functions.push_back(std::move(writer));

        FuncDecl fn;
        fn.id = "fn:f";
        fn.name = "f";
        fn.ret_type = TelosType{TypeKind::I32};
        fn.effects = EffectBits::Thread | EffectBits::WriteMem;
        fn.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(1)});
        fn.body.push_back(Stmt::Let{
            "t", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
            Expr::make_spawn("fn:reader", {Expr::make_borrow("x")})});
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("fn:writer", {Expr::make_borrow_mut("x")})});
        fn.body.push_back(Stmt::Let{"r1", TelosType{TypeKind::I32}, Expr::make_join("t")});
        fn.body.push_back(Stmt::Let{"r2", TelosType{TypeKind::I32}, Expr::make_join("t")});
        fn.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("r1"), Expr::make_var("r2"))});
        mod.functions.push_back(std::move(fn));

        CHECK(TelosTypeChecker{}.check(mod).ok);
        const auto bc = TelosBorrowChecker{}.check(mod);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "SpawnedBorrowConflict"));
        CHECK(has_diag_code(bc.diagnostics, "UseAfterMove"));
    }

    // 7. Indirect Slice<T> callee-smuggling escape channels:
    //    (a) return smuggling: fn leak(s: slice<i32>) -> slice<i32>
    //    (b) global-mutex smuggling: global mutex<result<slice<i32>, i32>>
    //    (c) out-param smuggling: fn stash(s: slice<i32>, out: mut_ref<result<slice<i32>, i32>>)
    {
        // 7a. Return smuggling (direct slice & struct-wrapped slice)
        {
            TelosModule mod;
            mod.ir_version = 4;
            mod.module_name = "slice_return_smuggle";
            mod.structs.push_back(StructDecl{
                "Holder", {FieldDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}}});

            FuncDecl leak1;
            leak1.id = "fn:leak1";
            leak1.name = "leak1";
            leak1.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
            leak1.ret_type = TelosType::make_slice(TelosType{TypeKind::I32});
            leak1.body.push_back(Stmt::Return{Expr::make_var("s")});
            mod.functions.push_back(std::move(leak1));

            FuncDecl leak2;
            leak2.id = "fn:leak2";
            leak2.name = "leak2";
            leak2.params = {ParamDecl{"h", TelosType::make_struct("Holder")}};
            leak2.ret_type = TelosType::make_struct("Holder");
            leak2.body.push_back(Stmt::Return{Expr::make_var("h")});
            mod.functions.push_back(std::move(leak2));

            const auto tc = TelosTypeChecker{}.check(mod);
            CHECK(!tc.ok);
            CHECK(has_diag_code(tc.diagnostics, "EscapingBorrow"));
            const auto bc = TelosBorrowChecker{}.check(mod);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "EscapingBorrow"));
        }

        // 7b. Global-mutex smuggling: global mutex<result<slice<i32>, i32>>
        {
            TelosModule mod;
            mod.ir_version = 4;
            mod.module_name = "slice_global_mutex_smuggle";
            const TelosType res_slice =
                TelosType::make_result(TelosType::make_slice(TelosType{TypeKind::I32}),
                                       TelosType{TypeKind::I32});
            mod.globals.push_back(GlobalDecl{
                "global:smuggle", "g_slice", TelosType::make_mutex(res_slice),
                Expr::make_err(TelosType::make_slice(TelosType{TypeKind::I32}),
                               TelosType{TypeKind::I32}, Expr::make_i32(0))});
            FuncDecl fn;
            fn.id = "fn:noop";
            fn.name = "noop";
            fn.ret_type = TelosType{TypeKind::Void};
            fn.body.push_back(Stmt::Return{std::nullopt});
            mod.functions.push_back(std::move(fn));

            const auto tc = TelosTypeChecker{}.check(mod);
            CHECK(!tc.ok);
            CHECK(has_diag_code(tc.diagnostics, "EscapingBorrow"));
            const auto bc = TelosBorrowChecker{}.check(mod);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "EscapingBorrow"));
        }

        // 7c. Out-param smuggling: mut_ref<result<slice<i32>, i32>>
        {
            TelosModule mod;
            mod.ir_version = 4;
            mod.module_name = "slice_out_param_smuggle";
            const TelosType res_slice =
                TelosType::make_result(TelosType::make_slice(TelosType{TypeKind::I32}),
                                       TelosType{TypeKind::I32});
            FuncDecl stash;
            stash.id = "fn:stash";
            stash.name = "stash";
            stash.params = {
                ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})},
                ParamDecl{"out", TelosType::make_mut_ref(res_slice)},
            };
            stash.ret_type = TelosType{TypeKind::Void};
            stash.effects = EffectBits::WriteMem;
            stash.body.push_back(Stmt::make_deref_assign(
                "out", Expr::make_ok(TelosType::make_slice(TelosType{TypeKind::I32}),
                                     TelosType{TypeKind::I32}, Expr::make_var("s"))));
            stash.body.push_back(Stmt::Return{std::nullopt});
            mod.functions.push_back(std::move(stash));

            const auto tc = TelosTypeChecker{}.check(mod);
            CHECK(!tc.ok);
            CHECK(has_diag_code(tc.diagnostics, "EscapingBorrow"));
            const auto bc = TelosBorrowChecker{}.check(mod);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "EscapingBorrow"));
        }
    }
}

void test_v5_cross_module_borrow_checks() {
    TelosModule lib;
    lib.ir_version = 5;
    lib.module_name = "lib";

    StructDecl copy_s;
    copy_s.name = "CopyPair";
    copy_s.fields = {FieldDecl{"a", TelosType{TypeKind::I32}}, FieldDecl{"b", TelosType{TypeKind::I32}}};
    copy_s.visibility = Visibility::Public;
    lib.structs.push_back(copy_s);

    StructDecl affine_s;
    affine_s.name = "OwnedBox";
    affine_s.fields = {FieldDecl{"ptr", TelosType::make_box(TelosType{TypeKind::I32})}};
    affine_s.visibility = Visibility::Public;
    lib.structs.push_back(affine_s);

    GlobalDecl g_mtx;
    g_mtx.id = "g:mtx";
    g_mtx.name = "shared_mtx";
    g_mtx.type = TelosType::make_mutex(TelosType{TypeKind::I64});
    g_mtx.init = Expr::make_i64(0);
    g_mtx.visibility = Visibility::Public;
    lib.globals.push_back(g_mtx);

    FuncDecl consume_box;
    consume_box.id = "fn:consume";
    consume_box.name = "consume";
    consume_box.visibility = Visibility::Public;
    consume_box.params = {ParamDecl{"b", TelosType::make_struct("OwnedBox")}};
    consume_box.ret_type = TelosType{TypeKind::I32};
    consume_box.body.push_back(Stmt::Return{Expr::make_deref(Expr::make_field_get(Expr::make_var("b"), "ptr"))});
    lib.functions.push_back(consume_box);

    FuncDecl take_mtx;
    take_mtx.id = "fn:take_mtx";
    take_mtx.name = "take_mtx";
    take_mtx.visibility = Visibility::Public;
    take_mtx.params = {ParamDecl{"m", TelosType::make_mutex(TelosType{TypeKind::I64})}};
    take_mtx.ret_type = TelosType{TypeKind::Void};
    take_mtx.body.push_back(Stmt::Return{std::nullopt});
    lib.functions.push_back(take_mtx);

    std::unordered_map<std::string, const TelosModule*> avail = {{"lib", &lib}};

    // 1. Cross-module is_copy_type
    {
        TelosModule app;
        app.ir_version = 5;
        app.module_name = "app_copy";
        app.imports.push_back({"lib", "l", {}});
        StructDecl wrap;
        wrap.name = "Wrap";
        wrap.fields = {FieldDecl{"inner", TelosType::make_struct("l::OwnedBox")}};
        app.structs.push_back(wrap);

        const auto imp = build_imported_symbol_table(app, avail);
        CHECK(imp.ok);
        CHECK(is_copy_type(TelosType::make_struct("l::CopyPair"), app, &imp.table));
        CHECK(!is_copy_type(TelosType::make_struct("l::OwnedBox"), app, &imp.table));
        CHECK(!is_copy_type(TelosType::make_struct("Wrap"), app, &imp.table));
    }

    // 2. Moving an imported Public GlobalDecl -> CannotMoveGlobal
    {
        TelosModule app;
        app.ir_version = 5;
        app.module_name = "app_move_global";
        app.imports.push_back({"lib", "l", {}});

        FuncDecl fn;
        fn.id = "fn:bad_move";
        fn.name = "bad_move";
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::ExprStmt{
            Expr::make_call("l::fn:take_mtx", {Expr::make_var("l::shared_mtx")})});
        fn.body.push_back(Stmt::Return{std::nullopt});
        app.functions.push_back(fn);

        const auto imp = build_imported_symbol_table(app, avail);
        CHECK(imp.ok);
        CHECK(TelosTypeChecker{}.check(app, &imp.table).ok);
        const auto bc = TelosBorrowChecker{}.check(app, &imp.table);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "CannotMoveGlobal"));
    }

    // 3. Re-entrant nested WithLock on imported Public GlobalDecl mutex -> BorrowConflict
    {
        TelosModule app;
        app.ir_version = 5;
        app.module_name = "app_reentrant_lock";
        app.imports.push_back({"lib", "l", {}});

        FuncDecl fn;
        fn.id = "fn:reentrant";
        fn.name = "reentrant";
        fn.ret_type = TelosType{TypeKind::Void};
        fn.effects = EffectBits::Lock;
        fn.body.push_back(Stmt::make_with_lock(
            Expr::make_var("l::shared_mtx"), "g1",
            {Stmt::make_with_lock(
                Expr::make_var("l::g:mtx"), "g2",
                {Stmt::make_deref_assign("g2", Expr::make_i64(1))})}));
        fn.body.push_back(Stmt::Return{std::nullopt});
        app.functions.push_back(fn);

        const auto imp = build_imported_symbol_table(app, avail);
        CHECK(imp.ok);
        CHECK(TelosTypeChecker{}.check(app, &imp.table).ok);
        const auto bc = TelosBorrowChecker{}.check(app, &imp.table);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "BorrowConflict"));
    }

    // 4. Moving an affine imported struct twice -> UseAfterMove
    {
        TelosModule app;
        app.ir_version = 5;
        app.module_name = "app_uam";
        app.imports.push_back({"lib", "l", {}});

        FuncDecl fn;
        fn.id = "fn:double_move";
        fn.name = "double_move";
        fn.params = {ParamDecl{"b", TelosType::make_struct("l::OwnedBox")}};
        fn.ret_type = TelosType{TypeKind::I32};
        fn.body.push_back(Stmt::Let{
            "r1", TelosType{TypeKind::I32},
            Expr::make_call("l::fn:consume", {Expr::make_var("b")})});
        fn.body.push_back(Stmt::Let{
            "r2", TelosType{TypeKind::I32},
            Expr::make_call("l::fn:consume", {Expr::make_var("b")})});
        fn.body.push_back(Stmt::Return{Expr::make_binary(BinaryOp::Add, Expr::make_var("r1"), Expr::make_var("r2"))});
        app.functions.push_back(fn);

        const auto imp = build_imported_symbol_table(app, avail);
        CHECK(imp.ok);
        CHECK(TelosTypeChecker{}.check(app, &imp.table).ok);
        const auto bc = TelosBorrowChecker{}.check(app, &imp.table);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UseAfterMove"));
    }

    // 5. Cross-module Spawn pinned borrow conflict + dual-alias reentrant WithLock conflict
    {
        FuncDecl read_ref;
        read_ref.id = "fn:read_ref";
        read_ref.name = "read_ref";
        read_ref.visibility = Visibility::Public;
        read_ref.params = {ParamDecl{"r", TelosType::make_ref(TelosType{TypeKind::I32})}};
        read_ref.ret_type = TelosType{TypeKind::I32};
        read_ref.body.push_back(Stmt::Return{Expr::make_deref(Expr::make_var("r"))});
        lib.functions.push_back(read_ref);

        TelosModule app;
        app.ir_version = 5;
        app.module_name = "app_spawn_and_dual_alias";
        app.imports.push_back({"lib", "a", {}});
        app.imports.push_back({"lib", "b", {}});

        FuncDecl fn_pin;
        fn_pin.id = "fn:bad_pin";
        fn_pin.name = "bad_pin";
        fn_pin.ret_type = TelosType{TypeKind::I32};
        fn_pin.effects = EffectBits::Thread;
        fn_pin.body.push_back(Stmt::Let{"x", TelosType{TypeKind::I32}, Expr::make_i32(1)});
        fn_pin.body.push_back(Stmt::Let{
            "th", TelosType::make_thread_handle(TelosType{TypeKind::I32}),
            Expr::make_spawn("a::fn:read_ref", {Expr::make_borrow("x")})});
        fn_pin.body.push_back(Stmt::Assign{"x", Expr::make_i32(2)});
        fn_pin.body.push_back(Stmt::Return{Expr::make_join("th")});
        app.functions.push_back(fn_pin);

        FuncDecl fn_dual;
        fn_dual.id = "fn:dual_lock";
        fn_dual.name = "dual_lock";
        fn_dual.ret_type = TelosType{TypeKind::Void};
        fn_dual.effects = EffectBits::Lock;
        fn_dual.body.push_back(Stmt::make_with_lock(
            Expr::make_var("a::shared_mtx"), "g1",
            {Stmt::make_with_lock(
                Expr::make_var("b::shared_mtx"), "g2",
                {Stmt::make_deref_assign("g2", Expr::make_i64(5))})}));
        fn_dual.body.push_back(Stmt::Return{std::nullopt});
        app.functions.push_back(fn_dual);

        const auto imp = build_imported_symbol_table(app, avail);
        CHECK(imp.ok);
        CHECK(TelosTypeChecker{}.check(app, &imp.table).ok);
        const auto bc = TelosBorrowChecker{}.check(app, &imp.table);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "SpawnedBorrowConflict"));
        CHECK(has_diag_code(bc.diagnostics, "BorrowConflict"));
    }
}

void test_v5_stage2_canonical_and_fail_closed_borrow() {
    // 1. 3-module transitive DAG (core -> mid -> app) without app importing core:
    //    - Transitive affine struct (m::Holder -> core::CoreBox) double-move -> UseAfterMove
    //    - Transitive slice-bearing struct (m::ViewWrap -> core::CoreView) escape -> EscapingBorrow
    {
        TelosModule core;
        core.ir_version = 5;
        core.module_name = "core";

        StructDecl cbox;
        cbox.name = "CoreBox";
        cbox.fields = {FieldDecl{"b", TelosType::make_box(TelosType{TypeKind::I32})}};
        cbox.visibility = Visibility::Public;
        core.structs.push_back(cbox);

        StructDecl cview;
        cview.name = "CoreView";
        cview.fields = {FieldDecl{"s", TelosType::make_slice(TelosType{TypeKind::I32})}};
        cview.visibility = Visibility::Public;
        core.structs.push_back(cview);

        TelosModule mid;
        mid.ir_version = 5;
        mid.module_name = "mid";
        mid.imports.push_back({"core", "c", {}});

        StructDecl holder;
        holder.name = "Holder";
        holder.fields = {FieldDecl{"box_f", TelosType::make_struct("c::CoreBox")}};
        holder.visibility = Visibility::Public;
        mid.structs.push_back(holder);

        StructDecl vwrap;
        vwrap.name = "ViewWrap";
        vwrap.fields = {FieldDecl{"v", TelosType::make_struct("c::CoreView")}};
        vwrap.visibility = Visibility::Public;
        mid.structs.push_back(vwrap);

        FuncDecl drop_h;
        drop_h.id = "fn:drop_holder";
        drop_h.name = "drop_holder";
        drop_h.visibility = Visibility::Public;
        drop_h.params = {ParamDecl{"h", TelosType::make_struct("Holder")}};
        drop_h.ret_type = TelosType{TypeKind::I32};
        drop_h.body.push_back(Stmt::Return{Expr::make_i32(1)});
        mid.functions.push_back(drop_h);

        std::unordered_map<std::string, const TelosModule*> avail = {
            {"core", &core},
            {"mid", &mid},
        };

        // 1a. Double-move of transitive affine struct m::Holder -> UseAfterMove
        {
            TelosModule app;
            app.ir_version = 5;
            app.module_name = "app_trans_affine";
            app.imports.push_back({"mid", "m", {}});

            FuncDecl f;
            f.id = "fn:double_move";
            f.name = "double_move";
            f.params = {ParamDecl{"h", TelosType::make_struct("m::Holder")}};
            f.ret_type = TelosType{TypeKind::I32};
            f.body.push_back(Stmt::Let{
                "r1", TelosType{TypeKind::I32},
                Expr::make_call("m::fn:drop_holder", {Expr::make_var("h")})});
            f.body.push_back(Stmt::Let{
                "r2", TelosType{TypeKind::I32},
                Expr::make_call("m::fn:drop_holder", {Expr::make_var("h")})});
            f.body.push_back(Stmt::Return{
                Expr::make_binary(BinaryOp::Add, Expr::make_var("r1"), Expr::make_var("r2"))});
            app.functions.push_back(f);

            const auto imp = build_imported_symbol_table(app, avail);
            CHECK(imp.ok);
            CHECK(!is_copy_type(TelosType::make_struct("m::Holder"), app, &imp.table));
            CHECK(TelosTypeChecker{}.check(app, &imp.table).ok);
            const auto bc = TelosBorrowChecker{}.check(app, &imp.table);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "UseAfterMove"));
        }

        // 1b. Transitive slice-bearing struct m::ViewWrap escaped via let/return -> EscapingBorrow
        {
            TelosModule app;
            app.ir_version = 5;
            app.module_name = "app_trans_slice_bc";
            app.imports.push_back({"mid", "m", {}});

            FuncDecl f;
            f.id = "fn:escape_slice";
            f.name = "escape_slice";
            f.params = {ParamDecl{"w", TelosType::make_struct("m::ViewWrap")}};
            f.ret_type = TelosType::make_struct("m::ViewWrap");
            f.body.push_back(Stmt::Let{"local_w", TelosType::make_struct("m::ViewWrap"), Expr::make_var("w")});
            f.body.push_back(Stmt::Return{Expr::make_var("local_w")});
            app.functions.push_back(f);

            const auto imp = build_imported_symbol_table(app, avail);
            CHECK(imp.ok);
            const auto bc = TelosBorrowChecker{}.check(app, &imp.table);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "EscapingBorrow"));
        }
    }

    // 2. Selective import pulling same-module affine helper type into canonical registry
    {
        TelosModule lib;
        lib.ir_version = 5;
        lib.module_name = "sel_affine_lib";

        StructDecl inner;
        inner.name = "Inner";
        inner.fields = {FieldDecl{"b", TelosType::make_box(TelosType{TypeKind::I32})}};
        inner.visibility = Visibility::Public;
        lib.structs.push_back(inner);

        StructDecl outer;
        outer.name = "Outer";
        outer.fields = {FieldDecl{"inner", TelosType::make_struct("Inner")}};
        outer.visibility = Visibility::Public;
        lib.structs.push_back(outer);

        FuncDecl consume;
        consume.id = "fn:consume_outer";
        consume.name = "consume_outer";
        consume.visibility = Visibility::Public;
        consume.params = {ParamDecl{"o", TelosType::make_struct("Outer")}};
        consume.ret_type = TelosType{TypeKind::I32};
        consume.body.push_back(Stmt::Return{Expr::make_i32(0)});
        lib.functions.push_back(consume);

        std::unordered_map<std::string, const TelosModule*> avail = {{"sel_affine_lib", &lib}};

        TelosModule app;
        app.ir_version = 5;
        app.module_name = "sel_affine_app";
        app.imports.push_back({"sel_affine_lib", "l", {"struct:Outer", "fn:consume_outer"}});

        FuncDecl f;
        f.id = "fn:bad_double";
        f.name = "bad_double";
        f.params = {ParamDecl{"o", TelosType::make_struct("l::Outer")}};
        f.ret_type = TelosType{TypeKind::I32};
        f.body.push_back(Stmt::Let{
            "a", TelosType{TypeKind::I32},
            Expr::make_call("l::fn:consume_outer", {Expr::make_var("o")})});
        f.body.push_back(Stmt::Let{
            "b", TelosType{TypeKind::I32},
            Expr::make_call("l::fn:consume_outer", {Expr::make_var("o")})});
        f.body.push_back(Stmt::Return{
            Expr::make_binary(BinaryOp::Add, Expr::make_var("a"), Expr::make_var("b"))});
        app.functions.push_back(f);

        const auto imp = build_imported_symbol_table(app, avail);
        CHECK(imp.ok);
        CHECK(!is_copy_type(TelosType::make_struct("l::Outer"), app, &imp.table));
        CHECK(TelosTypeChecker{}.check(app, &imp.table).ok);
        const auto bc = TelosBorrowChecker{}.check(app, &imp.table);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "UseAfterMove"));
    }

    // 3. Fail-closed predicates on unknown/unresolved structs and enums
    {
        TelosModule empty_mod;
        empty_mod.ir_version = 5;
        empty_mod.module_name = "fail_closed_mod";

        CHECK(!is_copy_type(TelosType::make_struct("UnknownStruct"), empty_mod, nullptr));
        CHECK(!is_copy_type(TelosType::make_enum("UnknownEnum"), empty_mod, nullptr));

        // Returning an unresolved struct must fail closed as EscapingBorrow in BorrowChecker
        FuncDecl f;
        f.id = "fn:ghost";
        f.name = "ghost";
        f.params = {ParamDecl{"g", TelosType::make_struct("Ghost")}};
        f.ret_type = TelosType::make_struct("Ghost");
        f.body.push_back(Stmt::Return{Expr::make_var("g")});
        empty_mod.functions.push_back(f);

        const auto bc = TelosBorrowChecker{}.check(empty_mod, nullptr);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "EscapingBorrow"));
    }
}

void test_v5_byte_primitives_borrow_and_aliasing() {
    // 1. subslice(buf_as_slice(b), ...) escaping in Let, Return, StructInit -> EscapingBorrow
    {
        TelosModule mod;
        mod.ir_version = 5;
        mod.module_name = "subslice_escape";
        mod.structs.push_back(StructDecl{
            "Wrap", {FieldDecl{"s", TelosType::make_slice(TelosType{TypeKind::U8})}}});

        auto make_sub = []() {
            return Expr::make_subslice(
                Expr::make_buf_as_slice("b"), Expr::make_i64(0), Expr::make_i64(4));
        };

        // 1a. Let
        {
            TelosModule m = mod;
            FuncDecl fn;
            fn.id = "fn:esc_let";
            fn.name = "esc_let";
            fn.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::U8})}};
            fn.ret_type = TelosType{TypeKind::Void};
            fn.body.push_back(
                Stmt::Let{"s", TelosType::make_slice(TelosType{TypeKind::U8}), make_sub()});
            fn.body.push_back(Stmt::Return{std::nullopt});
            m.functions.push_back(std::move(fn));
            const auto bc = TelosBorrowChecker{}.check(m);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "EscapingBorrow"));
        }
        // 1b. Return
        {
            TelosModule m = mod;
            FuncDecl fn;
            fn.id = "fn:esc_ret";
            fn.name = "esc_ret";
            fn.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::U8})}};
            fn.ret_type = TelosType::make_slice(TelosType{TypeKind::U8});
            fn.body.push_back(Stmt::Return{make_sub()});
            m.functions.push_back(std::move(fn));
            const auto bc = TelosBorrowChecker{}.check(m);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "EscapingBorrow"));
        }
        // 1c. StructInit
        {
            TelosModule m = mod;
            FuncDecl fn;
            fn.id = "fn:esc_struct";
            fn.name = "esc_struct";
            fn.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::U8})}};
            fn.ret_type = TelosType{TypeKind::Void};
            fn.body.push_back(Stmt::ExprStmt{Expr::make_struct_init("Wrap", {make_sub()})});
            fn.body.push_back(Stmt::Return{std::nullopt});
            m.functions.push_back(std::move(fn));
            const auto bc = TelosBorrowChecker{}.check(m);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "EscapingBorrow"));
        }
    }

    // 2. Dual-subslice call aliasing:
    //    2a. subslice(buf_as_mut_slice(b), ...) + subslice(buf_as_mut_slice(b), ...) -> BorrowConflict
    //    2b. subslice(buf_as_mut_slice(b), ...) + subslice(buf_as_slice(b), ...) -> BorrowConflict
    //    2c. subslice(ms, ...) + subslice(ms, ...) on mut_slice<u8> param -> UseAfterMove
    {
        TelosModule base;
        base.ir_version = 5;
        base.module_name = "subslice_call_alias";

        FuncDecl take_mm;
        take_mm.id = "fn:take_mm";
        take_mm.name = "take_mm";
        take_mm.params = {
            ParamDecl{"a", TelosType::make_mut_slice(TelosType{TypeKind::U8})},
            ParamDecl{"b", TelosType::make_mut_slice(TelosType{TypeKind::U8})},
        };
        take_mm.ret_type = TelosType{TypeKind::Void};
        take_mm.body.push_back(Stmt::Return{std::nullopt});
        base.functions.push_back(std::move(take_mm));

        FuncDecl take_ms;
        take_ms.id = "fn:take_ms";
        take_ms.name = "take_ms";
        take_ms.params = {
            ParamDecl{"a", TelosType::make_mut_slice(TelosType{TypeKind::U8})},
            ParamDecl{"b", TelosType::make_slice(TelosType{TypeKind::U8})},
        };
        take_ms.ret_type = TelosType{TypeKind::Void};
        take_ms.body.push_back(Stmt::Return{std::nullopt});
        base.functions.push_back(std::move(take_ms));

        // 2a
        {
            TelosModule m = base;
            FuncDecl c;
            c.id = "fn:c1";
            c.name = "c1";
            c.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::U8})}};
            c.ret_type = TelosType{TypeKind::Void};
            c.body.push_back(Stmt::ExprStmt{Expr::make_call(
                "fn:take_mm",
                {
                    Expr::make_subslice(Expr::make_buf_as_mut_slice("b"), Expr::make_i64(0), Expr::make_i64(4)),
                    Expr::make_subslice(Expr::make_buf_as_mut_slice("b"), Expr::make_i64(4), Expr::make_i64(4)),
                })});
            c.body.push_back(Stmt::Return{std::nullopt});
            m.functions.push_back(std::move(c));
            CHECK(TelosTypeChecker{}.check(m).ok);
            const auto bc = TelosBorrowChecker{}.check(m);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "BorrowConflict"));
        }
        // 2b
        {
            TelosModule m = base;
            FuncDecl c;
            c.id = "fn:c2";
            c.name = "c2";
            c.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::U8})}};
            c.ret_type = TelosType{TypeKind::Void};
            c.body.push_back(Stmt::ExprStmt{Expr::make_call(
                "fn:take_ms",
                {
                    Expr::make_subslice(Expr::make_buf_as_mut_slice("b"), Expr::make_i64(0), Expr::make_i64(4)),
                    Expr::make_subslice(Expr::make_buf_as_slice("b"), Expr::make_i64(4), Expr::make_i64(4)),
                })});
            c.body.push_back(Stmt::Return{std::nullopt});
            m.functions.push_back(std::move(c));
            CHECK(TelosTypeChecker{}.check(m).ok);
            const auto bc = TelosBorrowChecker{}.check(m);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "BorrowConflict"));
        }
        // 2c
        {
            TelosModule m = base;
            FuncDecl c;
            c.id = "fn:c3";
            c.name = "c3";
            c.params = {ParamDecl{"ms", TelosType::make_mut_slice(TelosType{TypeKind::U8})}};
            c.ret_type = TelosType{TypeKind::Void};
            c.body.push_back(Stmt::ExprStmt{Expr::make_call(
                "fn:take_mm",
                {
                    Expr::make_subslice(Expr::make_var("ms"), Expr::make_i64(0), Expr::make_i64(4)),
                    Expr::make_subslice(Expr::make_var("ms"), Expr::make_i64(4), Expr::make_i64(4)),
                })});
            c.body.push_back(Stmt::Return{std::nullopt});
            m.functions.push_back(std::move(c));
            CHECK(TelosTypeChecker{}.check(m).ok);
            const auto bc = TelosBorrowChecker{}.check(m);
            CHECK(!bc.ok);
            CHECK(has_diag_code(bc.diagnostics, "UseAfterMove"));
        }
    }

    // 3. slice_copy aliasing with subslice(buf_as_slice(b), ...) -> BorrowConflict
    //    vs valid intra-buffer mut_slice self-copy -> OK
    {
        TelosModule m_bad;
        m_bad.ir_version = 5;
        m_bad.module_name = "subslice_copy_alias";
        FuncDecl fn;
        fn.id = "fn:f";
        fn.name = "f";
        fn.effects = EffectBits::ReadMem | EffectBits::WriteMem;
        fn.params = {ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::U8})}};
        fn.ret_type = TelosType{TypeKind::Void};
        fn.body.push_back(Stmt::make_slice_copy(
            Expr::make_subslice(Expr::make_buf_as_mut_slice("b"), Expr::make_i64(0), Expr::make_i64(8)),
            Expr::make_i64(0),
            Expr::make_subslice(Expr::make_buf_as_slice("b"), Expr::make_i64(4), Expr::make_i64(4)),
            Expr::make_i64(0),
            Expr::make_i64(4)));
        fn.body.push_back(Stmt::Return{std::nullopt});
        m_bad.functions.push_back(std::move(fn));
        CHECK(TelosTypeChecker{}.check(m_bad).ok);
        const auto bc_bad = TelosBorrowChecker{}.check(m_bad);
        CHECK(!bc_bad.ok);
        CHECK(has_diag_code(bc_bad.diagnostics, "BorrowConflict"));

        // Valid mut_slice self-copy via subslice (lowers to memmove)
        TelosModule m_ok = m_bad;
        std::get<Stmt::SliceCopy>(m_ok.functions[0].body[0].node).src =
            Expr::make_subslice(Expr::make_buf_as_mut_slice("b"), Expr::make_i64(4), Expr::make_i64(4));
        CHECK(TelosTypeChecker{}.check(m_ok).ok);
        CHECK(TelosBorrowChecker{}.check(m_ok).ok);
    }

    // 4. spawn-pinned subslice(buf_as_slice(b), ...) + slice_copy into b -> BorrowConflict!
    {
        TelosModule m;
        m.ir_version = 5;
        m.module_name = "spawn_pinned_subslice_copy";

        FuncDecl worker;
        worker.id = "fn:reader";
        worker.name = "reader";
        worker.params = {ParamDecl{"s", TelosType::make_slice(TelosType{TypeKind::U8})}};
        worker.ret_type = TelosType{TypeKind::I64};
        worker.body.push_back(Stmt::Return{Expr::make_slice_len(Expr::make_var("s"))});
        m.functions.push_back(std::move(worker));

        FuncDecl caller;
        caller.id = "fn:caller";
        caller.name = "caller";
        caller.effects = EffectBits::Thread | EffectBits::ReadMem | EffectBits::WriteMem;
        caller.params = {
            ParamDecl{"b", TelosType::make_buf(TelosType{TypeKind::U8})},
            ParamDecl{"src", TelosType::make_slice(TelosType{TypeKind::U8})},
        };
        caller.ret_type = TelosType{TypeKind::I64};
        caller.body.push_back(Stmt::Let{
            "h", TelosType::make_thread_handle(TelosType{TypeKind::I64}),
            Expr::make_spawn("fn:reader",
                             {Expr::make_subslice(Expr::make_buf_as_slice("b"),
                                                  Expr::make_i64(0), Expr::make_i64(4))})});
        caller.body.push_back(Stmt::make_slice_copy(
            Expr::make_buf_as_mut_slice("b"), Expr::make_i64(0),
            Expr::make_var("src"), Expr::make_i64(0), Expr::make_i64(4)));
        caller.body.push_back(Stmt::Return{Expr::make_join("h")});
        m.functions.push_back(std::move(caller));

        CHECK(TelosTypeChecker{}.check(m).ok);
        const auto bc = TelosBorrowChecker{}.check(m);
        CHECK(!bc.ok);
        CHECK(has_diag_code(bc.diagnostics, "SpawnedBorrowConflict"));
    }
}

}  // namespace

int main() {
    test_valid_copy_struct_and_shared_borrows();
    test_use_after_move();
    test_use_after_move_in_loop();
    test_borrow_conflicts();
    test_escaping_borrow();
    test_move_out_of_borrow();
    test_valid_reinit_after_move_and_mut_ref_write_mem();
    test_match_recursive_borrow_in_aggregate_and_patch();
    test_second_class_scoped_borrows();
    test_shared_borrow_plus_affine_move_conflict();
    test_nested_field_get_moves_and_copy_leaf_through_borrow();
    test_rhs_move_branch_joins_while_reinit_slice_and_shadowing();
    test_v4_must_join_pinned_borrows_mut_slice_and_globals();
    test_v4_soundness_review_regressions();
    test_v5_cross_module_borrow_checks();
    test_v5_stage2_canonical_and_fail_closed_borrow();
    test_v5_byte_primitives_borrow_and_aliasing();

    std::cout << "test_telos_borrow: " << g_pass << " passed, " << g_fail << " failed\n";
    return g_fail == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
