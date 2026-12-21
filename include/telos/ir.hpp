#pragma once

#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

namespace telos {

enum class TypeKind : uint8_t {
    Void,
    Bool,
    I32,
    I64,
    U8,
    StrZ,
    Struct,
    Enum,
    Slice,
    Own,
    Ref,
    MutRef,
    Handle,
};

struct TelosType {
    TypeKind kind = TypeKind::Void;

    bool operator==(const TelosType&) const = default;
};

namespace EffectBits {
inline constexpr uint32_t Pure     = 0;
inline constexpr uint32_t ReadMem  = 1u << 0;
inline constexpr uint32_t WriteMem = 1u << 1;
inline constexpr uint32_t Alloc    = 1u << 2;
inline constexpr uint32_t Lock     = 1u << 3;
inline constexpr uint32_t Io       = 1u << 4;
inline constexpr uint32_t Ffi      = 1u << 5;
inline constexpr uint32_t AllKnown = ReadMem | WriteMem | Alloc | Lock | Io | Ffi;
}  // namespace EffectBits

struct LegacyOrigin {
    std::string repo;
    std::string usr;
    std::string legacy_symbol;

    bool operator==(const LegacyOrigin&) const = default;
};

enum class UnaryOp : uint8_t {
    Neg,
    Not,
};

enum class BinaryOp : uint8_t {
    Add,
    Sub,
    Mul,
    Div,
    Eq,
    Neq,
    Lt,
    Lte,
    Gt,
    Gte,
    And,
    Or,
};

struct Expr {
    struct LitBool {
        bool value = false;
        bool operator==(const LitBool&) const = default;
    };

    struct LitI32 {
        int32_t value = 0;
        bool operator==(const LitI32&) const = default;
    };

    struct LitI64 {
        int64_t value = 0;
        bool operator==(const LitI64&) const = default;
    };

    struct LitStrZ {
        std::string value;
        bool operator==(const LitStrZ&) const = default;
    };

    struct Var {
        std::string name;
        bool operator==(const Var&) const = default;
    };

    struct Unary {
        UnaryOp op = UnaryOp::Neg;
        std::unique_ptr<Expr> operand;

        bool operator==(const Unary& other) const;
    };

    struct Binary {
        BinaryOp op = BinaryOp::Add;
        std::unique_ptr<Expr> lhs;
        std::unique_ptr<Expr> rhs;

        bool operator==(const Binary& other) const;
    };

    struct Call {
        std::string callee_id;
        std::vector<Expr> args;

        bool operator==(const Call& other) const;
    };

    using Variant = std::variant<LitBool, LitI32, LitI64, LitStrZ, Var, Unary, Binary, Call>;

    Variant node = LitI32{0};

    Expr();
    Expr(LitBool v);
    Expr(LitI32 v);
    Expr(LitI64 v);
    Expr(LitStrZ v);
    Expr(Var v);
    Expr(Unary v);
    Expr(Binary v);
    Expr(Call v);
    explicit Expr(Variant v);

    Expr(const Expr& other);
    Expr& operator=(const Expr& other);
    Expr(Expr&& other) noexcept;
    Expr& operator=(Expr&& other) noexcept;
    ~Expr();

    [[nodiscard]] Expr clone() const;
    bool operator==(const Expr& other) const;

    static Expr make_bool(bool value);
    static Expr make_i32(int32_t value);
    static Expr make_i64(int64_t value);
    static Expr make_str_z(std::string value);
    static Expr make_var(std::string name);
    static Expr make_unary(UnaryOp op, Expr operand);
    static Expr make_binary(BinaryOp op, Expr lhs, Expr rhs);
    static Expr make_call(std::string callee_id, std::vector<Expr> args = {});
};

struct Stmt {
    struct Let {
        std::string name;
        TelosType type{};
        std::optional<Expr> init;

        bool operator==(const Let& other) const;
    };

    struct Assign {
        std::string name;
        Expr value;

        bool operator==(const Assign& other) const;
    };

    struct If {
        Expr cond;
        std::vector<Stmt> then_body;
        std::vector<Stmt> else_body;

        bool operator==(const If& other) const;
    };

    struct While {
        Expr cond;
        std::vector<Expr> invariants;
        std::optional<Expr> decreases;
        std::vector<Stmt> body;

        bool operator==(const While& other) const;
    };

    struct Return {
        std::optional<Expr> value;

        bool operator==(const Return& other) const;
    };

    struct ExprStmt {
        Expr expr;

        bool operator==(const ExprStmt& other) const;
    };

    using Variant = std::variant<Let, Assign, If, While, Return, ExprStmt>;

    Variant node = Return{std::nullopt};

    Stmt();
    Stmt(Let v);
    Stmt(Assign v);
    Stmt(If v);
    Stmt(While v);
    Stmt(Return v);
    Stmt(ExprStmt v);
    explicit Stmt(Variant v);

    Stmt(const Stmt& other);
    Stmt& operator=(const Stmt& other);
    Stmt(Stmt&& other) noexcept;
    Stmt& operator=(Stmt&& other) noexcept;
    ~Stmt();

    [[nodiscard]] Stmt clone() const;
    bool operator==(const Stmt& other) const;

    static Stmt make_while(Expr cond,
                           std::vector<Expr> invariants = {},
                           std::optional<Expr> decreases = std::nullopt,
                           std::vector<Stmt> body = {});
};

struct ParamDecl {
    std::string name;
    TelosType type{};

    bool operator==(const ParamDecl&) const = default;
};

struct ExternFuncDecl {
    std::string id;
    std::string c_name;
    std::vector<ParamDecl> params;
    TelosType ret_type{};
    uint32_t effects = EffectBits::Pure;
    std::vector<Expr> requires_exprs{};
    std::vector<Expr> ensures_exprs{};

    bool operator==(const ExternFuncDecl&) const = default;
};

struct FuncDecl {
    std::string id;
    std::string name;
    bool export_c = false;
    std::vector<ParamDecl> params;
    TelosType ret_type{};
    uint32_t effects = EffectBits::Pure;
    std::optional<LegacyOrigin> origin;
    std::vector<Expr> requires_exprs;
    std::vector<Expr> ensures_exprs;
    std::vector<Stmt> body;

    bool operator==(const FuncDecl&) const = default;
};

struct TestDecl {
    std::string id;
    std::string target_fn_id;
    std::vector<Expr> args;
    std::optional<Expr> expected_ret;
    bool synthesized = false;

    bool operator==(const TestDecl&) const = default;
};

struct TelosModule {
    uint32_t ir_version = 1;
    std::string module_name;
    std::vector<ExternFuncDecl> externs;
    std::vector<FuncDecl> functions;
    std::vector<TestDecl> tests{};

    bool operator==(const TelosModule&) const = default;
};

struct SymbolRename {
    std::string id;
    std::string new_name;

    bool operator==(const SymbolRename&) const = default;
};

struct TelosPatch {
    std::vector<ExternFuncDecl> upsert_externs;
    std::vector<FuncDecl> upsert_functions;
    std::vector<std::string> remove_symbol_ids;
    std::vector<SymbolRename> rename_symbols;
    std::vector<TestDecl> upsert_tests{};
    std::vector<std::string> remove_test_ids{};

    bool operator==(const TelosPatch&) const = default;
};

// Conversion helpers
[[nodiscard]] std::string_view type_to_string(TelosType t) noexcept;
[[nodiscard]] std::optional<TelosType> string_to_type(std::string_view s) noexcept;

[[nodiscard]] std::vector<std::string> effects_to_names(uint32_t effects);
[[nodiscard]] std::optional<uint32_t> name_to_effect_bit(std::string_view name) noexcept;
[[nodiscard]] std::optional<uint32_t> names_to_effects(std::span<const std::string_view> names) noexcept;

[[nodiscard]] std::string_view unary_op_to_string(UnaryOp op) noexcept;
[[nodiscard]] std::optional<UnaryOp> string_to_unary_op(std::string_view s) noexcept;

[[nodiscard]] std::string_view binary_op_to_string(BinaryOp op) noexcept;
[[nodiscard]] std::optional<BinaryOp> string_to_binary_op(std::string_view s) noexcept;

[[nodiscard]] bool uses_v2_features(const TelosModule& mod) noexcept;

[[nodiscard]] TelosModule make_hello_world_module();

}  // namespace telos
