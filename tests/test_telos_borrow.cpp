#include "telos/borrow_check.hpp"
#include "telos/codec.hpp"
#include "telos/ir.hpp"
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

    std::cout << "test_telos_borrow: " << g_pass << " passed, " << g_fail << " failed\n";
    return g_fail == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
