#include "telos/typecheck.hpp"

#include "telos/codec.hpp"

#include <algorithm>
#include <cstdint>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace telos {

namespace {

using dendron::ErrorCode;
using dendron::synth::RepairDiagnostic;
using dendron::synth::SynthStage;

constexpr bool is_signed_int(TypeKind k) noexcept {
    return k == TypeKind::I32 || k == TypeKind::I64;
}

constexpr bool is_eq_scalar(TypeKind k) noexcept {
    return k == TypeKind::Bool || k == TypeKind::I32 || k == TypeKind::I64 || k == TypeKind::U8;
}

constexpr bool is_ident_start(char c) noexcept {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
}

constexpr bool is_ident_continue(char c) noexcept {
    return is_ident_start(c) || (c >= '0' && c <= '9');
}

constexpr bool is_valid_identifier(std::string_view s) noexcept {
    if (s.empty() || !is_ident_start(s[0])) {
        return false;
    }
    for (size_t i = 1; i < s.size(); ++i) {
        if (!is_ident_continue(s[i])) {
            return false;
        }
    }
    return true;
}

std::string format_effects(uint32_t mask) {
    if (mask == EffectBits::Pure) {
        return "pure";
    }
    const auto names = effects_to_names(mask);
    std::string out;
    for (size_t i = 0; i < names.size(); ++i) {
        if (i > 0) {
            out += ", ";
        }
        out += names[i];
    }
    return out;
}

std::string format_hex(uint32_t value) {
    std::ostringstream oss;
    oss << "0x" << std::hex << value;
    return oss.str();
}

RepairDiagnostic make_diag(ErrorCode err_code,
                           std::string code,
                           std::string path,
                           std::string message,
                           std::string expected = {},
                           std::string actual = {},
                           std::vector<std::string> candidates = {}) {
    RepairDiagnostic d;
    d.stage = SynthStage::Validate;
    d.error_code = err_code;
    d.code = std::move(code);
    d.json_path = std::move(path);
    d.message = std::move(message);
    d.expected = std::move(expected);
    d.actual = std::move(actual);
    d.candidates = std::move(candidates);
    return d;
}

bool stmt_definitely_returns(const Stmt& stmt, uint32_t depth);

bool block_definitely_returns(const std::vector<Stmt>& stmts, uint32_t depth) {
    if (depth > kMaxIrDepth) {
        return false;
    }
    for (const auto& s : stmts) {
        if (stmt_definitely_returns(s, depth)) {
            return true;
        }
    }
    return false;
}

bool stmt_definitely_returns(const Stmt& stmt, uint32_t depth) {
    if (depth > kMaxIrDepth) {
        return false;
    }
    if (std::holds_alternative<Stmt::Return>(stmt.node)) {
        return true;
    }
    if (const auto* if_s = std::get_if<Stmt::If>(&stmt.node)) {
        return block_definitely_returns(if_s->then_body, depth + 1) &&
               block_definitely_returns(if_s->else_body, depth + 1);
    }
    if (const auto* match_s = std::get_if<Stmt::Match>(&stmt.node)) {
        if (match_s->arms.empty()) {
            return false;
        }
        for (const auto& arm : match_s->arms) {
            if (!block_definitely_returns(arm.body, depth + 1)) {
                return false;
            }
        }
        return true;
    }
    // Stmt::While may execute 0 times, so it conservatively does not definitely return.
    return false;
}

bool is_test_literal(const Expr& expr) noexcept {
    if (std::holds_alternative<Expr::LitBool>(expr.node) ||
        std::holds_alternative<Expr::LitI32>(expr.node) ||
        std::holds_alternative<Expr::LitI64>(expr.node) ||
        std::holds_alternative<Expr::LitStrZ>(expr.node)) {
        return true;
    }
    if (const auto* unary = std::get_if<Expr::Unary>(&expr.node)) {
        if (unary->op == UnaryOp::Neg && unary->operand != nullptr) {
            return std::holds_alternative<Expr::LitI32>(unary->operand->node) ||
                   std::holds_alternative<Expr::LitI64>(unary->operand->node);
        }
    }
    return false;
}

struct SymbolInfo {
    std::string id;
    std::vector<ParamDecl> params;
    TelosType ret_type{};
    uint32_t effects = EffectBits::Pure;
    bool is_extern = false;
};

class TypeCheckerImpl {
public:
    explicit TypeCheckerImpl(const TelosModule& mod) : mod_(mod) {}

    TypeCheckResult run() {
        validate_module_and_build_symbols();
        check_extern_contracts();
        check_functions();
        check_tests();

        TypeCheckResult res;
        res.ok = diags_.empty();
        res.diagnostics = std::move(diags_);
        return res;
    }

private:
    void validate_effects_field(uint32_t effects, const std::string& base_path) {
        const uint32_t unknown = effects & ~EffectBits::AllKnown;
        if (unknown != 0) {
            diags_.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "InvalidEffectBits",
                base_path + ".effects",
                "Effect bitmask contains unknown bits outside EffectBits::AllKnown",
                "subset of [alloc, ffi, io, lock, read_mem, write_mem]",
                format_hex(unknown)));
        }
    }

    bool is_type_well_formed(const TelosType& t, bool allow_void, uint32_t depth = 0) const {
        if (depth > kMaxTypeDepth) {
            return false;
        }
        switch (t.kind) {
            case TypeKind::Void:
                return allow_void;
            case TypeKind::Bool:
            case TypeKind::I32:
            case TypeKind::I64:
            case TypeKind::U8:
            case TypeKind::StrZ:
                return true;
            case TypeKind::Struct:
                return !t.name.empty() && structs_.contains(t.name);
            case TypeKind::Enum:
                return !t.name.empty() && enums_.contains(t.name);
            case TypeKind::Handle:
                return !t.name.empty() && is_valid_identifier(t.name);
            case TypeKind::Result:
                return t.elem && t.err_type &&
                       is_type_well_formed(*t.elem, false, depth + 1) &&
                       is_type_well_formed(*t.err_type, false, depth + 1);
            case TypeKind::Slice:
            case TypeKind::Own:
            case TypeKind::Ref:
            case TypeKind::MutRef:
                return t.elem && is_type_well_formed(*t.elem, false, depth + 1);
        }
        return false;
    }

    bool is_valid_value_type(const TelosType& t) const {
        return t.kind != TypeKind::Void && is_type_well_formed(t, false);
    }

    bool validate_type(const TelosType& t,
                       const std::string& path,
                       bool allow_void,
                       bool forbid_borrow,
                       uint32_t depth = 0,
                       const char* borrow_err_code = "BorrowInAggregate") {
        if (depth > kMaxTypeDepth) {
            diags_.push_back(make_diag(
                ErrorCode::DepthLimitExceeded,
                "DepthLimitExceeded",
                path,
                "Type nesting depth exceeds kMaxTypeDepth (" + std::to_string(kMaxTypeDepth) + ")",
                "<= " + std::to_string(kMaxTypeDepth),
                std::to_string(depth)));
            return false;
        }
        switch (t.kind) {
            case TypeKind::Void:
                if (!allow_void) {
                    diags_.push_back(make_diag(
                        ErrorCode::TypeMismatch,
                        "TypeMismatch",
                        path,
                        "Value type cannot be 'void'",
                        "non-void type",
                        "void"));
                    return false;
                }
                return true;
            case TypeKind::Bool:
            case TypeKind::I32:
            case TypeKind::I64:
            case TypeKind::U8:
            case TypeKind::StrZ:
                return true;
            case TypeKind::Struct:
                if (t.name.empty() || !structs_.contains(t.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::UnknownOp,
                        "UnknownType",
                        path,
                        "Reference to undeclared struct type '" + t.name + "'",
                        "declared struct name",
                        t.name,
                        dendron::synth::rank_candidates(t.name, struct_name_vocab_, 5)));
                    return false;
                }
                return true;
            case TypeKind::Enum:
                if (t.name.empty() || !enums_.contains(t.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::UnknownOp,
                        "UnknownType",
                        path,
                        "Reference to undeclared enum type '" + t.name + "'",
                        "declared enum name",
                        t.name,
                        dendron::synth::rank_candidates(t.name, enum_name_vocab_, 5)));
                    return false;
                }
                return true;
            case TypeKind::Handle:
                if (t.name.empty() || !is_valid_identifier(t.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "InvalidType",
                        path,
                        "Handle tag '" + t.name + "' must be a valid identifier",
                        "[A-Za-z_][A-Za-z0-9_]*",
                        t.name));
                    return false;
                }
                return true;
            case TypeKind::Result: {
                bool ok = true;
                if (!t.elem) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".ok",
                        "Result type missing ok type", "non-void TelosType", "null"));
                    ok = false;
                } else {
                    ok = validate_type(*t.elem, path + ".ok", false, true, depth + 1, "BorrowInAggregate") && ok;
                }
                if (!t.err_type) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".err",
                        "Result type missing err type", "non-void TelosType", "null"));
                    ok = false;
                } else {
                    ok = validate_type(*t.err_type, path + ".err", false, true, depth + 1, "BorrowInAggregate") && ok;
                }
                return ok;
            }
            case TypeKind::Slice:
                if (!t.elem) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".elem",
                        "Slice type missing element type", "non-void TelosType", "null"));
                    return false;
                }
                return validate_type(*t.elem, path + ".elem", false, true, depth + 1, "BorrowInAggregate");
            case TypeKind::Own:
                if (!t.elem) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".elem",
                        "Own type missing inner type", "non-void TelosType", "null"));
                    return false;
                }
                return validate_type(*t.elem, path + ".elem", false, true, depth + 1, "BorrowInAggregate");
            case TypeKind::Ref:
            case TypeKind::MutRef:
                if (forbid_borrow) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        borrow_err_code,
                        path,
                        "Borrow type '" + type_to_string(t) +
                            "' is not permitted here (borrows are second-class: parameters and call arguments only)",
                        "non-borrow value type",
                        type_to_string(t)));
                    return false;
                }
                if (!t.elem) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".elem",
                        "Borrow type missing target type", "non-void TelosType", "null"));
                    return false;
                }
                return validate_type(*t.elem, path + ".elem", false, true, depth + 1, "NestedBorrow");
        }
        return false;
    }

    void collect_value_type_deps(const TelosType& t,
                                 std::vector<std::string>& deps,
                                 uint32_t depth = 0) const {
        if (depth > kMaxTypeDepth) {
            return;
        }
        switch (t.kind) {
            case TypeKind::Struct:
                if (structs_.contains(t.name)) {
                    deps.push_back(t.name);
                }
                break;
            case TypeKind::Enum:
                if (enums_.contains(t.name)) {
                    deps.push_back(t.name);
                }
                break;
            case TypeKind::Result:
                if (t.elem) collect_value_type_deps(*t.elem, deps, depth + 1);
                if (t.err_type) collect_value_type_deps(*t.err_type, deps, depth + 1);
                break;
            case TypeKind::Own:
                if (t.elem) collect_value_type_deps(*t.elem, deps, depth + 1);
                break;
            case TypeKind::Slice:
            case TypeKind::Ref:
            case TypeKind::MutRef:
            case TypeKind::Handle:
            case TypeKind::Void:
            case TypeKind::Bool:
            case TypeKind::I32:
            case TypeKind::I64:
            case TypeKind::U8:
            case TypeKind::StrZ:
                // Slice/Ref/MutRef/Handle/primitives have fixed value size and do not form value cycles.
                break;
        }
    }

    void validate_type_decls() {
        std::unordered_map<std::string, std::string> all_type_paths;

        for (size_t i = 0; i < mod_.structs.size(); ++i) {
            const auto& s = mod_.structs[i];
            const std::string path = "$.structs[" + std::to_string(i) + "]";
            if (s.name.empty()) {
                diags_.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr, "EmptyStructName", path + ".name",
                    "Struct name must not be empty", "non-empty identifier", ""));
            } else {
                if (!is_valid_identifier(s.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidIdentifier", path + ".name",
                        "Struct name '" + s.name + "' is not a valid identifier",
                        "[A-Za-z_][A-Za-z0-9_]*", s.name));
                }
                if (all_type_paths.contains(s.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DuplicateDefinition, "DuplicateTypeName", path + ".name",
                        "Duplicate type name '" + s.name + "' (previously declared at " +
                            all_type_paths.at(s.name) + ")",
                        "unique type name", s.name));
                } else {
                    all_type_paths.emplace(s.name, path);
                    structs_.emplace(s.name, &s);
                    struct_name_order_.push_back(s.name);
                }
            }
        }

        for (size_t i = 0; i < mod_.enums.size(); ++i) {
            const auto& e = mod_.enums[i];
            const std::string path = "$.enums[" + std::to_string(i) + "]";
            if (e.name.empty()) {
                diags_.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr, "EmptyEnumName", path + ".name",
                    "Enum name must not be empty", "non-empty identifier", ""));
            } else {
                if (!is_valid_identifier(e.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidIdentifier", path + ".name",
                        "Enum name '" + e.name + "' is not a valid identifier",
                        "[A-Za-z_][A-Za-z0-9_]*", e.name));
                }
                if (all_type_paths.contains(e.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DuplicateDefinition, "DuplicateTypeName", path + ".name",
                        "Duplicate type name '" + e.name + "' (previously declared at " +
                            all_type_paths.at(e.name) + ")",
                        "unique type name", e.name));
                } else {
                    all_type_paths.emplace(e.name, path);
                    enums_.emplace(e.name, &e);
                    enum_name_order_.push_back(e.name);
                }
            }
        }

        std::sort(struct_name_order_.begin(), struct_name_order_.end());
        struct_name_vocab_.reserve(struct_name_order_.size());
        for (const auto& n : struct_name_order_) {
            struct_name_vocab_.emplace_back(n);
        }
        std::sort(enum_name_order_.begin(), enum_name_order_.end());
        enum_name_vocab_.reserve(enum_name_order_.size());
        for (const auto& n : enum_name_order_) {
            enum_name_vocab_.emplace_back(n);
        }

        // Validate struct fields
        for (size_t i = 0; i < mod_.structs.size(); ++i) {
            const auto& s = mod_.structs[i];
            const std::string path = "$.structs[" + std::to_string(i) + "]";
            std::unordered_set<std::string> seen_fields;
            for (size_t j = 0; j < s.fields.size(); ++j) {
                const auto& f = s.fields[j];
                const std::string fpath = path + ".fields[" + std::to_string(j) + "]";
                if (f.name.empty()) {
                    diags_.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "EmptyFieldName", fpath + ".name",
                        "Field name must not be empty", "non-empty identifier", ""));
                } else {
                    if (!is_valid_identifier(f.name)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidIdentifier", fpath + ".name",
                            "Field name '" + f.name + "' is not a valid identifier",
                            "[A-Za-z_][A-Za-z0-9_]*", f.name));
                    }
                    if (!seen_fields.insert(f.name).second) {
                        diags_.push_back(make_diag(
                            ErrorCode::DuplicateDefinition, "DuplicateField", fpath + ".name",
                            "Duplicate field '" + f.name + "' in struct '" + s.name + "'",
                            "unique field name", f.name));
                    }
                }
                (void)validate_type(f.type, fpath + ".type", /*allow_void=*/false, /*forbid_borrow=*/true);
            }
        }

        // Validate enum variants
        for (size_t i = 0; i < mod_.enums.size(); ++i) {
            const auto& e = mod_.enums[i];
            const std::string path = "$.enums[" + std::to_string(i) + "]";
            if (e.variants.empty()) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed, "EmptyEnum", path + ".variants",
                    "Enum '" + e.name + "' must declare at least one variant",
                    ">= 1 variant", "0"));
            }
            std::unordered_set<std::string> seen_variants;
            for (size_t j = 0; j < e.variants.size(); ++j) {
                const auto& v = e.variants[j];
                const std::string vpath = path + ".variants[" + std::to_string(j) + "]";
                if (v.name.empty()) {
                    diags_.push_back(make_diag(
                        ErrorCode::MissingRequiredAttr, "EmptyVariantName", vpath + ".name",
                        "Variant name must not be empty", "non-empty identifier", ""));
                } else {
                    if (!is_valid_identifier(v.name)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidIdentifier", vpath + ".name",
                            "Variant name '" + v.name + "' is not a valid identifier",
                            "[A-Za-z_][A-Za-z0-9_]*", v.name));
                    }
                    if (!seen_variants.insert(v.name).second) {
                        diags_.push_back(make_diag(
                            ErrorCode::DuplicateDefinition, "DuplicateVariant", vpath + ".name",
                            "Duplicate variant '" + v.name + "' in enum '" + e.name + "'",
                            "unique variant name", v.name));
                    }
                }
                if (v.payload.has_value()) {
                    (void)validate_type(
                        *v.payload, vpath + ".payload", /*allow_void=*/false, /*forbid_borrow=*/true);
                }
            }
        }

        // Iterative 3-color DFS cycle detection over value-containment edges
        // (0 = unvisited, 1 = on-stack, 2 = done)
        std::unordered_map<std::string, uint8_t> color;
        std::unordered_set<std::string> reported_cycle;

        struct DfsFrame {
            std::string type_name;
            std::vector<std::string> deps;
            size_t next_dep = 0;
        };

        auto collect_deps_for = [&](const std::string& type_name) -> std::vector<std::string> {
            std::vector<std::string> deps;
            if (auto sit = structs_.find(type_name); sit != structs_.end()) {
                for (const auto& f : sit->second->fields) {
                    collect_value_type_deps(f.type, deps);
                }
            } else if (auto eit = enums_.find(type_name); eit != enums_.end()) {
                for (const auto& v : eit->second->variants) {
                    if (v.payload.has_value()) {
                        collect_value_type_deps(*v.payload, deps);
                    }
                }
            }
            return deps;
        };

        auto run_dfs = [&](const std::string& root) {
            std::vector<DfsFrame> stack;
            color[root] = 1;  // On-stack
            stack.push_back(DfsFrame{root, collect_deps_for(root), 0});

            while (!stack.empty()) {
                DfsFrame& frame = stack.back();
                if (frame.next_dep >= frame.deps.size()) {
                    color[frame.type_name] = 2;  // Done
                    stack.pop_back();
                    continue;
                }
                const std::string dep = frame.deps[frame.next_dep++];
                const uint8_t c = color[dep];
                if (c == 1) {
                    if (reported_cycle.insert(frame.type_name).second) {
                        const std::string tpath = all_type_paths.contains(frame.type_name)
                                                      ? all_type_paths.at(frame.type_name)
                                                      : "$";
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "RecursiveType",
                            tpath,
                            "Recursive value type cycle detected involving '" + frame.type_name +
                                "' and '" + dep + "'",
                            "acyclic value type definition",
                            frame.type_name + " -> " + dep));
                    }
                } else if (c == 0) {
                    color[dep] = 1;  // On-stack
                    stack.push_back(DfsFrame{dep, collect_deps_for(dep), 0});
                }
            }
        };

        for (const auto& s : mod_.structs) {
            if (!s.name.empty() && structs_.contains(s.name) && color[s.name] == 0) {
                run_dfs(s.name);
            }
        }
        for (const auto& e : mod_.enums) {
            if (!e.name.empty() && enums_.contains(e.name) && color[e.name] == 0) {
                run_dfs(e.name);
            }
        }
    }

    void validate_params(const std::vector<ParamDecl>& params, const std::string& base_path) {
        std::unordered_set<std::string> seen;
        for (size_t i = 0; i < params.size(); ++i) {
            const auto& p = params[i];
            const std::string p_path = base_path + ".params[" + std::to_string(i) + "]";
            if (p.name.empty()) {
                diags_.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr,
                    "EmptyParamName",
                    p_path + ".name",
                    "Parameter name must not be empty",
                    "non-empty identifier",
                    ""));
            } else {
                if (!is_valid_identifier(p.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "InvalidIdentifier",
                        p_path + ".name",
                        "Parameter name '" + p.name + "' is not a valid identifier",
                        "[A-Za-z_][A-Za-z0-9_]*",
                        p.name));
                }
                if (!seen.insert(p.name).second) {
                    diags_.push_back(make_diag(
                        ErrorCode::DuplicateDefinition,
                        "DuplicateParam",
                        p_path + ".name",
                        "Duplicate parameter name '" + p.name + "'",
                        "unique parameter name",
                        p.name));
                }
            }

            (void)validate_type(p.type, p_path + ".type", /*allow_void=*/false, /*forbid_borrow=*/false);
        }
    }

    void validate_module_and_build_symbols() {
        if (mod_.ir_version != 1 && mod_.ir_version != 2 && mod_.ir_version != 3) {
            diags_.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "InvalidIrVersion",
                "$.ir_version",
                "Unsupported Telos IR version " + std::to_string(mod_.ir_version),
                "1 | 2 | 3",
                std::to_string(mod_.ir_version)));
        }
        if (mod_.module_name.empty()) {
            diags_.push_back(make_diag(
                ErrorCode::MissingRequiredAttr,
                "EmptyModuleName",
                "$.module_name",
                "Module name must not be empty",
                "non-empty module name",
                ""));
        }

        validate_type_decls();

        for (size_t i = 0; i < mod_.externs.size(); ++i) {
            const auto& ext = mod_.externs[i];
            const std::string path = "$.externs[" + std::to_string(i) + "]";

            if (ext.id.empty()) {
                diags_.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr,
                    "EmptySymbolId",
                    path + ".id",
                    "Extern declaration id must not be empty",
                    "non-empty symbol id",
                    ""));
            } else if (symbols_.contains(ext.id)) {
                diags_.push_back(make_diag(
                    ErrorCode::DuplicateDefinition,
                    "DuplicateSymbolId",
                    path + ".id",
                    "Duplicate symbol id '" + ext.id + "'",
                    "unique symbol id",
                    ext.id));
            } else {
                symbols_.emplace(ext.id,
                                 SymbolInfo{
                                     ext.id,
                                     ext.params,
                                     ext.ret_type,
                                     ext.effects & EffectBits::AllKnown,
                                     true,
                                 });
                symbol_id_order_.push_back(ext.id);
            }

            if (ext.c_name.empty()) {
                diags_.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr,
                    "EmptyCSymbol",
                    path + ".c_name",
                    "Extern declaration c_name must not be empty",
                    "non-empty C symbol name",
                    ""));
            } else {
                if (!is_valid_identifier(ext.c_name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "InvalidIdentifier",
                        path + ".c_name",
                        "Extern c_name '" + ext.c_name + "' is not a valid identifier",
                        "[A-Za-z_][A-Za-z0-9_]*",
                        ext.c_name));
                }
                if (c_symbols_.contains(ext.c_name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DuplicateDefinition,
                        "DuplicateCSymbol",
                        path + ".c_name",
                        "Duplicate C ABI symbol name '" + ext.c_name + "' (previously declared at " +
                            c_symbols_.at(ext.c_name) + ")",
                        "unique C ABI symbol name",
                        ext.c_name));
                } else {
                    c_symbols_.emplace(ext.c_name, path);
                }
            }

            validate_params(ext.params, path);
            if (ext.ret_type.kind == TypeKind::Ref || ext.ret_type.kind == TypeKind::MutRef) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed,
                    "EscapingBorrow",
                    path + ".ret_type",
                    "Extern function '" + ext.c_name + "' cannot return borrowed type '" +
                        type_to_string(ext.ret_type) + "'",
                    "owned or copy return type",
                    type_to_string(ext.ret_type)));
            } else {
                (void)validate_type(ext.ret_type, path + ".ret_type", /*allow_void=*/true, /*forbid_borrow=*/false);
            }
            validate_effects_field(ext.effects, path);
        }

        for (size_t i = 0; i < mod_.functions.size(); ++i) {
            const auto& fn = mod_.functions[i];
            const std::string path = "$.functions[" + std::to_string(i) + "]";

            if (fn.id.empty()) {
                diags_.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr,
                    "EmptySymbolId",
                    path + ".id",
                    "Function declaration id must not be empty",
                    "non-empty symbol id",
                    ""));
            } else if (symbols_.contains(fn.id)) {
                diags_.push_back(make_diag(
                    ErrorCode::DuplicateDefinition,
                    "DuplicateSymbolId",
                    path + ".id",
                    "Duplicate symbol id '" + fn.id + "'",
                    "unique symbol id",
                    fn.id));
            } else {
                symbols_.emplace(fn.id,
                                 SymbolInfo{
                                     fn.id,
                                     fn.params,
                                     fn.ret_type,
                                     fn.effects & EffectBits::AllKnown,
                                     false,
                                 });
                symbol_id_order_.push_back(fn.id);
                fn_index_by_id_.emplace(fn.id, i);
                fn_id_order_.push_back(fn.id);
            }

            if (fn.name.empty()) {
                diags_.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr,
                    "EmptyFuncName",
                    path + ".name",
                    "Function name must not be empty",
                    "non-empty function name",
                    ""));
            } else {
                if (!is_valid_identifier(fn.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "InvalidIdentifier",
                        path + ".name",
                        "Function name '" + fn.name + "' is not a valid identifier",
                        "[A-Za-z_][A-Za-z0-9_]*",
                        fn.name));
                }
                if (fn.export_c || fn.name == "main") {
                    if (c_symbols_.contains(fn.name)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DuplicateDefinition,
                            "DuplicateCSymbol",
                            path + ".name",
                            "Duplicate C ABI symbol name '" + fn.name +
                                "' (previously declared at " + c_symbols_.at(fn.name) + ")",
                            "unique C ABI symbol name",
                            fn.name));
                    } else {
                        c_symbols_.emplace(fn.name, path);
                    }
                }
            }

            validate_params(fn.params, path);
            if (fn.ret_type.kind == TypeKind::Ref || fn.ret_type.kind == TypeKind::MutRef) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed,
                    "EscapingBorrow",
                    path + ".ret_type",
                    "Function '" + fn.name + "' cannot return borrowed type '" +
                        type_to_string(fn.ret_type) + "'",
                    "owned or copy return type",
                    type_to_string(fn.ret_type)));
            } else {
                (void)validate_type(fn.ret_type, path + ".ret_type", /*allow_void=*/true, /*forbid_borrow=*/false);
            }
            validate_effects_field(fn.effects, path);
        }

        std::sort(symbol_id_order_.begin(), symbol_id_order_.end());
        symbol_id_vocab_.reserve(symbol_id_order_.size());
        for (const auto& id : symbol_id_order_) {
            symbol_id_vocab_.emplace_back(id);
        }

        std::sort(fn_id_order_.begin(), fn_id_order_.end());
        fn_id_vocab_.reserve(fn_id_order_.size());
        for (const auto& id : fn_id_order_) {
            fn_id_vocab_.emplace_back(id);
        }
    }

    std::optional<TelosType> lookup_var(const std::string& name) const {
        for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) {
                return found->second;
            }
        }
        return std::nullopt;
    }

    std::vector<std::string> rank_visible_var_candidates(std::string_view query) const {
        std::vector<std::string> names;
        std::unordered_set<std::string_view> seen;
        for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
            for (const auto& [var_name, _] : *it) {
                if (seen.insert(var_name).second) {
                    names.push_back(var_name);
                }
            }
        }
        std::sort(names.begin(), names.end());
        std::vector<std::string_view> vocab;
        vocab.reserve(names.size());
        for (const auto& n : names) {
            vocab.emplace_back(n);
        }
        return dendron::synth::rank_candidates(query, vocab, 5);
    }

    void check_extern_contracts() {
        for (size_t i = 0; i < mod_.externs.size(); ++i) {
            const auto& ext = mod_.externs[i];
            if (ext.requires_exprs.empty() && ext.ensures_exprs.empty()) {
                continue;
            }
            const std::string ext_path = "$.externs[" + std::to_string(i) + "]";

            scopes_.clear();
            scopes_.emplace_back();
            for (const auto& p : ext.params) {
                if (!p.name.empty() && is_valid_value_type(p.type) && !scopes_.back().contains(p.name)) {
                    scopes_.back().emplace(p.name, p.type);
                }
            }

            for (size_t k = 0; k < ext.requires_exprs.size(); ++k) {
                const std::string r_path = ext_path + ".requires[" + std::to_string(k) + "]";
                const auto ty = check_expr(ext.requires_exprs[k], r_path, 1, EffectBits::Pure);
                if (ty.has_value() && ty->kind != TypeKind::Bool) {
                    diags_.push_back(make_diag(
                        ErrorCode::TypeMismatch,
                        "TypeMismatch",
                        r_path,
                        "Precondition expression in extern 'requires' must have type 'bool'",
                        "bool",
                        std::string(type_to_string(*ty))));
                }
            }

            if (!ext.ensures_exprs.empty()) {
                bool pushed_result_scope = false;
                if (is_valid_value_type(ext.ret_type) && !scopes_.back().contains("result")) {
                    scopes_.emplace_back();
                    scopes_.back().emplace("result", ext.ret_type);
                    pushed_result_scope = true;
                }
                for (size_t k = 0; k < ext.ensures_exprs.size(); ++k) {
                    const std::string e_path = ext_path + ".ensures[" + std::to_string(k) + "]";
                    const auto ty = check_expr(ext.ensures_exprs[k], e_path, 1, EffectBits::Pure);
                    if (ty.has_value() && ty->kind != TypeKind::Bool) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch,
                            "TypeMismatch",
                            e_path,
                            "Postcondition expression in extern 'ensures' must have type 'bool'",
                            "bool",
                            std::string(type_to_string(*ty))));
                    }
                }
                if (pushed_result_scope) {
                    scopes_.pop_back();
                }
            }

            scopes_.clear();
        }
    }

    void check_tests() {
        std::unordered_set<std::string> seen_test_ids;
        for (size_t i = 0; i < mod_.tests.size(); ++i) {
            const auto& test = mod_.tests[i];
            const std::string t_path = "$.tests[" + std::to_string(i) + "]";

            if (test.id.empty()) {
                diags_.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr,
                    "EmptyTestId",
                    t_path + ".id",
                    "Test declaration id must not be empty",
                    "non-empty test id",
                    ""));
            } else if (!seen_test_ids.insert(test.id).second) {
                diags_.push_back(make_diag(
                    ErrorCode::DuplicateDefinition,
                    "DuplicateTestId",
                    t_path + ".id",
                    "Duplicate test id '" + test.id + "'",
                    "unique test id",
                    test.id));
            }

            const auto fn_it = fn_index_by_id_.find(test.target_fn_id);
            if (fn_it == fn_index_by_id_.end()) {
                diags_.push_back(make_diag(
                    ErrorCode::UnknownOp,
                    "UnknownTestTarget",
                    t_path + ".target_fn_id",
                    "Test '" + test.id + "' targets unknown function symbol '" + test.target_fn_id + "'",
                    "declared function symbol id",
                    test.target_fn_id,
                    dendron::synth::rank_candidates(test.target_fn_id, fn_id_vocab_, 5)));
                continue;
            }

            const FuncDecl& target = mod_.functions[fn_it->second];
            scopes_.clear();

            if (test.args.size() != target.params.size()) {
                diags_.push_back(make_diag(
                    ErrorCode::ArityMismatch,
                    "ArgCountMismatch",
                    t_path + ".args",
                    "Test '" + test.id + "' for '" + target.id + "' expects " +
                        std::to_string(target.params.size()) + " argument(s), got " +
                        std::to_string(test.args.size()),
                    std::to_string(target.params.size()),
                    std::to_string(test.args.size())));
            }

            auto check_test_literal_type = [&](const Expr& lit_expr,
                                               TelosType expected_type,
                                               const std::string& lit_path,
                                               const std::string& mismatch_msg) {
                if (expected_type.kind == TypeKind::U8) {
                    if (const auto* lit_i32 = std::get_if<Expr::LitI32>(&lit_expr.node)) {
                        if (lit_i32->value < 0 || lit_i32->value > 255) {
                            diags_.push_back(make_diag(
                                ErrorCode::DomainValidationFailed,
                                "OutOfRange",
                                lit_path,
                                mismatch_msg + " (u8 literal must be in range [0, 255])",
                                "u8 literal in [0, 255]",
                                std::to_string(lit_i32->value)));
                        }
                        return;
                    }
                    const auto actual_ty = check_expr(lit_expr, lit_path, 1, EffectBits::Pure);
                    diags_.push_back(make_diag(
                        ErrorCode::TypeMismatch,
                        "TypeMismatch",
                        lit_path,
                        mismatch_msg,
                        "u8",
                        actual_ty.has_value() ? std::string(type_to_string(*actual_ty))
                                              : std::string("expression")));
                    return;
                }
                const auto actual_ty = check_expr(lit_expr, lit_path, 1, EffectBits::Pure);
                if (actual_ty.has_value() && *actual_ty != expected_type) {
                    diags_.push_back(make_diag(
                        ErrorCode::TypeMismatch,
                        "TypeMismatch",
                        lit_path,
                        mismatch_msg,
                        std::string(type_to_string(expected_type)),
                        std::string(type_to_string(*actual_ty))));
                }
            };

            for (size_t k = 0; k < test.args.size(); ++k) {
                const std::string arg_path = t_path + ".args[" + std::to_string(k) + "]";
                if (!is_test_literal(test.args[k])) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "NonLiteralTestArg",
                        arg_path,
                        "Test argument " + std::to_string(k) + " in test '" + test.id +
                            "' must be a literal expression",
                        "literal (bool, i32, i64, str_z, or negated int literal)"));
                    continue;
                }
                if (k < target.params.size() && is_valid_value_type(target.params[k].type)) {
                    check_test_literal_type(
                        test.args[k],
                        target.params[k].type,
                        arg_path,
                        "Test argument " + std::to_string(k) + " ('" + target.params[k].name +
                            "') does not match parameter type");
                } else {
                    (void)check_expr(test.args[k], arg_path, 1, EffectBits::Pure);
                }
            }

            if (target.ret_type.kind == TypeKind::Void) {
                if (test.expected_ret.has_value()) {
                    std::string actual_desc = "expression";
                    if (is_test_literal(*test.expected_ret)) {
                        const auto ret_ty =
                            check_expr(*test.expected_ret, t_path + ".expected_ret", 1, EffectBits::Pure);
                        if (ret_ty.has_value()) {
                            actual_desc = std::string(type_to_string(*ret_ty));
                        }
                    }
                    diags_.push_back(make_diag(
                        ErrorCode::TypeMismatch,
                        "TypeMismatch",
                        t_path + ".expected_ret",
                        "Test '" + test.id + "' targeting void function '" + target.name +
                            "' must not specify expected_ret",
                        "no expected_ret for void function",
                        actual_desc));
                }
            } else if (is_valid_value_type(target.ret_type)) {
                if (!test.expected_ret.has_value()) {
                    diags_.push_back(make_diag(
                        ErrorCode::TypeMismatch,
                        "TypeMismatch",
                        t_path + ".expected_ret",
                        "Test '" + test.id + "' targeting non-void function '" + target.name +
                            "' must specify expected_ret",
                        std::string(type_to_string(target.ret_type)),
                        "missing"));
                } else if (!is_test_literal(*test.expected_ret)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "NonLiteralTestExpected",
                        t_path + ".expected_ret",
                        "Test expected_ret in test '" + test.id + "' must be a literal expression",
                        "literal (bool, i32, i64, str_z, or negated int literal)"));
                } else {
                    check_test_literal_type(
                        *test.expected_ret,
                        target.ret_type,
                        t_path + ".expected_ret",
                        "Test expected_ret type does not match function '" + target.name +
                            "' return type");
                }
            }
        }
    }

    void check_functions() {
        for (size_t i = 0; i < mod_.functions.size(); ++i) {
            const auto& fn = mod_.functions[i];
            const std::string fn_path = "$.functions[" + std::to_string(i) + "]";

            scopes_.clear();
            scopes_.emplace_back();
            for (const auto& p : fn.params) {
                if (!p.name.empty() && is_valid_value_type(p.type) && !scopes_.back().contains(p.name)) {
                    scopes_.back().emplace(p.name, p.type);
                }
            }

            // Validate requires contracts (pure, bool, parameter scope)
            for (size_t k = 0; k < fn.requires_exprs.size(); ++k) {
                const std::string r_path = fn_path + ".requires[" + std::to_string(k) + "]";
                const auto ty = check_expr(fn.requires_exprs[k], r_path, 1, EffectBits::Pure);
                if (ty.has_value() && ty->kind != TypeKind::Bool) {
                    diags_.push_back(make_diag(
                        ErrorCode::TypeMismatch,
                        "TypeMismatch",
                        r_path,
                        "Precondition expression in 'requires' must have type 'bool'",
                        "bool",
                        std::string(type_to_string(*ty))));
                }
            }

            // Validate ensures contracts (pure, bool, parameter scope + optional 'result')
            if (!fn.ensures_exprs.empty()) {
                bool pushed_result_scope = false;
                if (is_valid_value_type(fn.ret_type) && !scopes_.back().contains("result")) {
                    scopes_.emplace_back();
                    scopes_.back().emplace("result", fn.ret_type);
                    pushed_result_scope = true;
                }
                for (size_t k = 0; k < fn.ensures_exprs.size(); ++k) {
                    const std::string e_path = fn_path + ".ensures[" + std::to_string(k) + "]";
                    const auto ty = check_expr(fn.ensures_exprs[k], e_path, 1, EffectBits::Pure);
                    if (ty.has_value() && ty->kind != TypeKind::Bool) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch,
                            "TypeMismatch",
                            e_path,
                            "Postcondition expression in 'ensures' must have type 'bool'",
                            "bool",
                            std::string(type_to_string(*ty))));
                    }
                }
                if (pushed_result_scope) {
                    scopes_.pop_back();
                }
            }

            // Validate body statements
            const uint32_t allowed_effects = fn.effects & EffectBits::AllKnown;
            for (size_t k = 0; k < fn.body.size(); ++k) {
                check_stmt(fn.body[k],
                           fn_path + ".body[" + std::to_string(k) + "]",
                           1,
                           fn,
                           allowed_effects);
            }

            // Definite return analysis for non-void functions
            if (is_valid_value_type(fn.ret_type) && !block_definitely_returns(fn.body, 1)) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed,
                    "MissingReturn",
                    fn_path + ".body",
                    "Not all control-flow paths return a value in function '" + fn.name + "'",
                    "return " + std::string(type_to_string(fn.ret_type)),
                    "missing return on at least one path"));
            }

            scopes_.clear();
        }
    }

    void check_stmt(const Stmt& stmt,
                    const std::string& path,
                    uint32_t depth,
                    const FuncDecl& fn,
                    uint32_t allowed_effects) {
        if (depth > kMaxIrDepth) {
            diags_.push_back(make_diag(
                ErrorCode::DepthLimitExceeded,
                "DepthLimitExceeded",
                path,
                "Statement nesting depth exceeds kMaxIrDepth (" + std::to_string(kMaxIrDepth) + ")",
                "<= " + std::to_string(kMaxIrDepth),
                std::to_string(depth)));
            return;
        }

        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    const bool valid_var_type =
                        validate_type(node.type, path + ".type", /*allow_void=*/false,
                                      /*forbid_borrow=*/true, 0, "EscapingBorrow");

                    // Type-check init BEFORE binding `name` so `let x = x` cannot self-resolve.
                    if (node.init.has_value()) {
                        const auto init_ty =
                            check_expr(*node.init, path + ".init", depth + 1, allowed_effects);
                        if (init_ty.has_value() && valid_var_type && *init_ty != node.type) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch,
                                "TypeMismatch",
                                path + ".init",
                                "Initializer type mismatch for variable '" + node.name + "'",
                                std::string(type_to_string(node.type)),
                                std::string(type_to_string(*init_ty))));
                        }
                    }

                    if (node.name.empty()) {
                        diags_.push_back(make_diag(
                            ErrorCode::MissingRequiredAttr,
                            "EmptyVariableName",
                            path + ".name",
                            "Variable name in 'let' statement must not be empty",
                            "non-empty variable name",
                            ""));
                    } else {
                        if (!is_valid_identifier(node.name)) {
                            diags_.push_back(make_diag(
                                ErrorCode::DomainValidationFailed,
                                "InvalidIdentifier",
                                path + ".name",
                                "Variable name '" + node.name + "' is not a valid identifier",
                                "[A-Za-z_][A-Za-z0-9_]*",
                                node.name));
                        }
                        if (scopes_.back().contains(node.name)) {
                            diags_.push_back(make_diag(
                                ErrorCode::DuplicateDefinition,
                                "DuplicateVariable",
                                path + ".name",
                                "Variable '" + node.name + "' is already declared in the current scope",
                                "unique variable name in scope",
                                node.name));
                        } else if (valid_var_type) {
                            scopes_.back().emplace(node.name, node.type);
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    const auto val_ty =
                        check_expr(node.value, path + ".value", depth + 1, allowed_effects);
                    const auto var_ty = lookup_var(node.name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable,
                            "UnknownVariable",
                            path + ".name",
                            "Assignment to undeclared variable '" + node.name + "'",
                            "declared variable",
                            node.name,
                            rank_visible_var_candidates(node.name)));
                    } else if (var_ty->kind == TypeKind::Ref || var_ty->kind == TypeKind::MutRef) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "EscapingBorrow",
                            path + ".name",
                            "Cannot rebind scoped borrow parameter '" + node.name +
                                "' via assignment; mutate through mut_ref via field_set or deref_assign",
                            "non-borrow assignable variable",
                            std::string(type_to_string(*var_ty))));
                    } else if (val_ty.has_value() && *val_ty != *var_ty) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch,
                            "TypeMismatch",
                            path + ".value",
                            "Assigned value type does not match variable '" + node.name + "'",
                            std::string(type_to_string(*var_ty)),
                            std::string(type_to_string(*val_ty))));
                    }
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    const auto cond_ty =
                        check_expr(node.cond, path + ".cond", depth + 1, allowed_effects);
                    if (cond_ty.has_value() && cond_ty->kind != TypeKind::Bool) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch,
                            "TypeMismatch",
                            path + ".cond",
                            "Condition of 'if' statement must have type 'bool'",
                            "bool",
                            std::string(type_to_string(*cond_ty))));
                    }

                    scopes_.emplace_back();
                    for (size_t i = 0; i < node.then_body.size(); ++i) {
                        check_stmt(node.then_body[i],
                                   path + ".then_body[" + std::to_string(i) + "]",
                                   depth + 1,
                                   fn,
                                   allowed_effects);
                    }
                    scopes_.pop_back();

                    scopes_.emplace_back();
                    for (size_t i = 0; i < node.else_body.size(); ++i) {
                        check_stmt(node.else_body[i],
                                   path + ".else_body[" + std::to_string(i) + "]",
                                   depth + 1,
                                   fn,
                                   allowed_effects);
                    }
                    scopes_.pop_back();
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    const auto cond_ty =
                        check_expr(node.cond, path + ".cond", depth + 1, allowed_effects);
                    if (cond_ty.has_value() && cond_ty->kind != TypeKind::Bool) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch,
                            "TypeMismatch",
                            path + ".cond",
                            "Condition of 'while' statement must have type 'bool'",
                            "bool",
                            std::string(type_to_string(*cond_ty))));
                    }

                    for (size_t k = 0; k < node.invariants.size(); ++k) {
                        const std::string inv_path =
                            path + ".invariants[" + std::to_string(k) + "]";
                        const auto inv_ty =
                            check_expr(node.invariants[k], inv_path, depth + 1, EffectBits::Pure);
                        if (inv_ty.has_value() && inv_ty->kind != TypeKind::Bool) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch,
                                "TypeMismatch",
                                inv_path,
                                "Loop invariant expression must have type 'bool'",
                                "bool",
                                std::string(type_to_string(*inv_ty))));
                        }
                    }

                    if (node.decreases.has_value()) {
                        const std::string dec_path = path + ".decreases";
                        const auto dec_ty =
                            check_expr(*node.decreases, dec_path, depth + 1, EffectBits::Pure);
                        if (dec_ty.has_value() && !is_signed_int(dec_ty->kind)) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch,
                                "TypeMismatch",
                                dec_path,
                                "Loop 'decreases' measure must have type 'i32' or 'i64'",
                                "i32 | i64",
                                std::string(type_to_string(*dec_ty))));
                        }
                    }

                    scopes_.emplace_back();
                    for (size_t j = 0; j < node.body.size(); ++j) {
                        check_stmt(node.body[j],
                                   path + ".body[" + std::to_string(j) + "]",
                                   depth + 1,
                                   fn,
                                   allowed_effects);
                    }
                    scopes_.pop_back();
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (fn.ret_type.kind == TypeKind::Void) {
                        if (node.value.has_value()) {
                            const auto val_ty =
                                check_expr(*node.value, path + ".value", depth + 1, allowed_effects);
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch,
                                "TypeMismatch",
                                path + ".value",
                                "Void function '" + fn.name + "' must not return a value",
                                "no return value",
                                val_ty.has_value() ? std::string(type_to_string(*val_ty))
                                                   : std::string("expression")));
                        }
                    } else if (is_valid_value_type(fn.ret_type)) {
                        if (!node.value.has_value()) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch,
                                "TypeMismatch",
                                path,
                                "Non-void function '" + fn.name + "' must return a value of type '" +
                                    std::string(type_to_string(fn.ret_type)) + "'",
                                std::string(type_to_string(fn.ret_type)),
                                "void"));
                        } else {
                            const auto val_ty =
                                check_expr(*node.value, path + ".value", depth + 1, allowed_effects);
                            if (val_ty.has_value() && *val_ty != fn.ret_type) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".value",
                                    "Return value type does not match function '" + fn.name +
                                        "' return type",
                                    std::string(type_to_string(fn.ret_type)),
                                    std::string(type_to_string(*val_ty))));
                            }
                        }
                    } else if (node.value.has_value()) {
                        (void)check_expr(*node.value, path + ".value", depth + 1, allowed_effects);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    (void)check_expr(node.expr, path + ".expr", depth + 1, allowed_effects);
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                    const auto val_ty =
                        check_expr(node.value, path + ".value", depth + 1, allowed_effects);
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable, "UnknownVariable", path + ".var_name",
                            "Field assignment on undeclared variable '" + node.var_name + "'",
                            "declared variable", node.var_name,
                            rank_visible_var_candidates(node.var_name)));
                    } else {
                        bool is_mut_borrow = false;
                        const TelosType* struct_ty = &(*var_ty);
                        if (struct_ty->kind == TypeKind::MutRef && struct_ty->elem) {
                            is_mut_borrow = true;
                            struct_ty = struct_ty->elem.get();
                        }
                        if (struct_ty->kind == TypeKind::Own && struct_ty->elem) {
                            struct_ty = struct_ty->elem.get();
                        }
                        if (struct_ty->kind != TypeKind::Struct) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                                "Cannot mutate field '" + node.field_name + "' on variable '" +
                                    node.var_name + "' of type '" + type_to_string(*var_ty) + "'",
                                "struct | own<struct> | mut_ref<struct>",
                                type_to_string(*var_ty)));
                        } else {
                            if (is_mut_borrow && (allowed_effects & EffectBits::WriteMem) == 0) {
                                diags_.push_back(make_diag(
                                    ErrorCode::DomainValidationFailed, "MissingEffect", path,
                                    "Mutating field '" + node.field_name + "' through mut_ref '" +
                                        node.var_name + "' requires effect 'write_mem'",
                                    "write_mem", format_effects(allowed_effects)));
                            }
                            const auto sit = structs_.find(struct_ty->name);
                            if (sit != structs_.end()) {
                                const FieldDecl* found_field = nullptr;
                                std::vector<std::string_view> field_vocab;
                                field_vocab.reserve(sit->second->fields.size());
                                for (const auto& f : sit->second->fields) {
                                    field_vocab.emplace_back(f.name);
                                    if (f.name == node.field_name) {
                                        found_field = &f;
                                    }
                                }
                                if (found_field == nullptr) {
                                    diags_.push_back(make_diag(
                                        ErrorCode::UnknownAttr, "UnknownField", path + ".field_name",
                                        "Struct '" + struct_ty->name + "' has no field '" +
                                            node.field_name + "'",
                                        "declared field of " + struct_ty->name,
                                        node.field_name,
                                        dendron::synth::rank_candidates(node.field_name, field_vocab, 5)));
                                } else if (val_ty.has_value() && *val_ty != found_field->type) {
                                    diags_.push_back(make_diag(
                                        ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                        "Field assignment value type does not match field '" +
                                            node.field_name + "'",
                                        type_to_string(found_field->type),
                                        type_to_string(*val_ty)));
                                }
                            }
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                    const auto val_ty =
                        check_expr(node.value, path + ".value", depth + 1, allowed_effects);
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable, "UnknownVariable", path + ".var_name",
                            "Deref assignment on undeclared variable '" + node.var_name + "'",
                            "declared variable", node.var_name,
                            rank_visible_var_candidates(node.var_name)));
                    } else if (var_ty->kind != TypeKind::MutRef || !var_ty->elem) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                            "Deref assignment requires 'mut_ref<T>' variable",
                            "mut_ref<T>", type_to_string(*var_ty)));
                    } else {
                        if ((allowed_effects & EffectBits::WriteMem) == 0) {
                            diags_.push_back(make_diag(
                                ErrorCode::DomainValidationFailed, "MissingEffect", path,
                                "Deref assignment through mut_ref '" + node.var_name +
                                    "' requires effect 'write_mem'",
                                "write_mem", format_effects(allowed_effects)));
                        }
                        if (val_ty.has_value() && *val_ty != *var_ty->elem) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "Deref assignment value type does not match target of '" +
                                    node.var_name + "'",
                                type_to_string(*var_ty->elem),
                                type_to_string(*val_ty)));
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    const auto sc_ty =
                        check_expr(node.scrutinee, path + ".scrutinee", depth + 1, allowed_effects);
                    std::unordered_map<std::string, std::optional<TelosType>> expected_variants;
                    std::vector<std::string> variant_order;
                    std::vector<std::string_view> variant_vocab;
                    bool scrutinee_valid = false;
                    std::string scrutinee_desc;

                    if (sc_ty.has_value()) {
                        if (sc_ty->kind == TypeKind::Enum) {
                            const auto eit = enums_.find(sc_ty->name);
                            if (eit != enums_.end()) {
                                scrutinee_valid = true;
                                scrutinee_desc = "enum:" + sc_ty->name;
                                for (const auto& v : eit->second->variants) {
                                    expected_variants.emplace(v.name, v.payload);
                                    variant_order.push_back(v.name);
                                }
                            }
                        } else if (sc_ty->kind == TypeKind::Result && sc_ty->elem && sc_ty->err_type) {
                            scrutinee_valid = true;
                            scrutinee_desc = type_to_string(*sc_ty);
                            expected_variants.emplace("Ok", *sc_ty->elem);
                            expected_variants.emplace("Err", *sc_ty->err_type);
                            variant_order = {"Ok", "Err"};
                        } else {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".scrutinee",
                                "Match scrutinee must have Enum or Result type",
                                "enum | result<T,E>", type_to_string(*sc_ty)));
                        }
                    }

                    variant_vocab.reserve(variant_order.size());
                    for (const auto& vn : variant_order) {
                        variant_vocab.emplace_back(vn);
                    }

                    std::unordered_set<std::string> seen_arms;
                    for (size_t i = 0; i < node.arms.size(); ++i) {
                        const auto& arm = node.arms[i];
                        const std::string apath = path + ".arms[" + std::to_string(i) + "]";
                        std::optional<TelosType> payload_ty;
                        bool known_variant = false;

                        if (scrutinee_valid) {
                            const auto vit = expected_variants.find(arm.variant_name);
                            if (vit == expected_variants.end()) {
                                diags_.push_back(make_diag(
                                    ErrorCode::UnknownOp, "UnknownVariant", apath + ".variant_name",
                                    "Unknown variant '" + arm.variant_name + "' for " + scrutinee_desc,
                                    "declared variant of " + scrutinee_desc,
                                    arm.variant_name,
                                    dendron::synth::rank_candidates(arm.variant_name, variant_vocab, 5)));
                            } else {
                                known_variant = true;
                                payload_ty = vit->second;
                                if (!seen_arms.insert(arm.variant_name).second) {
                                    diags_.push_back(make_diag(
                                        ErrorCode::DuplicateDefinition, "DuplicateMatchArm",
                                        apath + ".variant_name",
                                        "Duplicate match arm for variant '" + arm.variant_name + "'",
                                        "unique variant arm", arm.variant_name));
                                }
                            }
                        }

                        scopes_.emplace_back();
                        if (arm.bind_name.has_value()) {
                            if (arm.bind_name->empty()) {
                                diags_.push_back(make_diag(
                                    ErrorCode::MissingRequiredAttr, "EmptyVariableName",
                                    apath + ".bind_name",
                                    "Match arm bind_name must not be empty",
                                    "non-empty identifier", ""));
                            } else if (!is_valid_identifier(*arm.bind_name)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::DomainValidationFailed, "InvalidIdentifier",
                                    apath + ".bind_name",
                                    "Match arm bind_name '" + *arm.bind_name + "' is not a valid identifier",
                                    "[A-Za-z_][A-Za-z0-9_]*", *arm.bind_name));
                            }
                            if (known_variant) {
                                if (!payload_ty.has_value()) {
                                    diags_.push_back(make_diag(
                                        ErrorCode::TypeMismatch, "TypeMismatch", apath + ".bind_name",
                                        "Unit variant '" + arm.variant_name + "' has no payload to bind",
                                        "no bind_name for unit variant", *arm.bind_name));
                                } else if (!arm.bind_name->empty() && is_valid_identifier(*arm.bind_name)) {
                                    scopes_.back().emplace(*arm.bind_name, *payload_ty);
                                }
                            }
                        }

                        for (size_t k = 0; k < arm.body.size(); ++k) {
                            check_stmt(arm.body[k],
                                       apath + ".body[" + std::to_string(k) + "]",
                                       depth + 1, fn, allowed_effects);
                        }
                        scopes_.pop_back();
                    }

                    if (scrutinee_valid) {
                        std::string missing;
                        for (const auto& vn : variant_order) {
                            if (!seen_arms.contains(vn)) {
                                if (!missing.empty()) missing += ", ";
                                missing += vn;
                            }
                        }
                        if (!missing.empty()) {
                            diags_.push_back(make_diag(
                                ErrorCode::DomainValidationFailed,
                                "NonExhaustiveMatch",
                                path + ".arms",
                                "Match on " + scrutinee_desc + " is non-exhaustive; missing variant(s): " +
                                    missing,
                                "all variants covered",
                                missing));
                        }
                    }
                }
            },
            stmt.node);
    }

    std::optional<TelosType> check_expr(const Expr& expr,
                                        const std::string& path,
                                        uint32_t depth,
                                        uint32_t allowed_effects) {
        if (depth > kMaxIrDepth) {
            diags_.push_back(make_diag(
                ErrorCode::DepthLimitExceeded,
                "DepthLimitExceeded",
                path,
                "Expression nesting depth exceeds kMaxIrDepth (" + std::to_string(kMaxIrDepth) + ")",
                "<= " + std::to_string(kMaxIrDepth),
                std::to_string(depth)));
            return std::nullopt;
        }

        return std::visit(
            [&](const auto& node) -> std::optional<TelosType> {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool>) {
                    return TelosType{TypeKind::Bool};
                } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                    return TelosType{TypeKind::I32};
                } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                    return TelosType{TypeKind::I64};
                } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                    return TelosType{TypeKind::StrZ};
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    const auto var_ty = lookup_var(node.name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable,
                            "UnknownVariable",
                            path + ".name",
                            "Reference to undeclared variable '" + node.name + "'",
                            "declared variable",
                            node.name,
                            rank_visible_var_candidates(node.name)));
                        return std::nullopt;
                    }
                    return *var_ty;
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (!node.operand) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "NullOperand",
                            path + ".operand",
                            "Unary expression has null operand",
                            "non-null Expr",
                            "null"));
                        return std::nullopt;
                    }
                    const auto op_ty =
                        check_expr(*node.operand, path + ".operand", depth + 1, allowed_effects);
                    if (!op_ty.has_value()) {
                        return std::nullopt;
                    }
                    switch (node.op) {
                        case UnaryOp::Neg:
                            if (!is_signed_int(op_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".operand",
                                    "Unary 'neg' requires 'i32' or 'i64' operand",
                                    "i32 | i64",
                                    std::string(type_to_string(*op_ty))));
                                return std::nullopt;
                            }
                            return *op_ty;
                        case UnaryOp::Not:
                            if (op_ty->kind != TypeKind::Bool) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".operand",
                                    "Unary 'not' requires 'bool' operand",
                                    "bool",
                                    std::string(type_to_string(*op_ty))));
                                return std::nullopt;
                            }
                            return TelosType{TypeKind::Bool};
                    }
                    diags_.push_back(make_diag(
                        ErrorCode::UnknownOp,
                        "UnknownUnaryOp",
                        path + ".op",
                        "Invalid unary operator enum value",
                        "neg | not",
                        std::to_string(static_cast<uint32_t>(node.op))));
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    std::optional<TelosType> lhs_ty;
                    std::optional<TelosType> rhs_ty;
                    if (!node.lhs) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "NullOperand",
                            path + ".lhs",
                            "Binary expression has null lhs operand",
                            "non-null Expr",
                            "null"));
                    } else {
                        lhs_ty = check_expr(*node.lhs, path + ".lhs", depth + 1, allowed_effects);
                    }
                    if (!node.rhs) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "NullOperand",
                            path + ".rhs",
                            "Binary expression has null rhs operand",
                            "non-null Expr",
                            "null"));
                    } else {
                        rhs_ty = check_expr(*node.rhs, path + ".rhs", depth + 1, allowed_effects);
                    }

                    const auto check_static_div_zero = [&]() {
                        if (node.op == BinaryOp::Div && node.rhs) {
                            const auto* i32_lit = std::get_if<Expr::LitI32>(&node.rhs->node);
                            const auto* i64_lit = std::get_if<Expr::LitI64>(&node.rhs->node);
                            if ((i32_lit != nullptr && i32_lit->value == 0) ||
                                (i64_lit != nullptr && i64_lit->value == 0)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::DomainValidationFailed,
                                    "StaticDivByZero",
                                    path,
                                    "Static division by zero literal",
                                    "non-zero divisor",
                                    "0"));
                            }
                        }
                    };

                    if (!lhs_ty.has_value() || !rhs_ty.has_value()) {
                        check_static_div_zero();
                        return std::nullopt;
                    }

                    switch (node.op) {
                        case BinaryOp::Add:
                        case BinaryOp::Sub:
                        case BinaryOp::Mul:
                        case BinaryOp::Div: {
                            bool ok = true;
                            if (!is_signed_int(lhs_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".lhs",
                                    "Arithmetic operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires 'i32' or 'i64' operands",
                                    "i32 | i64",
                                    std::string(type_to_string(*lhs_ty))));
                                ok = false;
                            }
                            if (!is_signed_int(rhs_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".rhs",
                                    "Arithmetic operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires 'i32' or 'i64' operands",
                                    "i32 | i64",
                                    std::string(type_to_string(*rhs_ty))));
                                ok = false;
                            } else if (ok && *lhs_ty != *rhs_ty) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".rhs",
                                    "Arithmetic operands must have matching types",
                                    std::string(type_to_string(*lhs_ty)),
                                    std::string(type_to_string(*rhs_ty))));
                                ok = false;
                            }
                            check_static_div_zero();
                            return ok ? lhs_ty : std::nullopt;
                        }
                        case BinaryOp::Lt:
                        case BinaryOp::Lte:
                        case BinaryOp::Gt:
                        case BinaryOp::Gte: {
                            bool ok = true;
                            if (!is_signed_int(lhs_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".lhs",
                                    "Relational operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires 'i32' or 'i64' operands",
                                    "i32 | i64",
                                    std::string(type_to_string(*lhs_ty))));
                                ok = false;
                            }
                            if (!is_signed_int(rhs_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".rhs",
                                    "Relational operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires 'i32' or 'i64' operands",
                                    "i32 | i64",
                                    std::string(type_to_string(*rhs_ty))));
                                ok = false;
                            } else if (ok && *lhs_ty != *rhs_ty) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".rhs",
                                    "Relational operands must have matching types",
                                    std::string(type_to_string(*lhs_ty)),
                                    std::string(type_to_string(*rhs_ty))));
                                ok = false;
                            }
                            return ok ? std::optional<TelosType>(TelosType{TypeKind::Bool})
                                      : std::nullopt;
                        }
                        case BinaryOp::Eq:
                        case BinaryOp::Neq: {
                            bool ok = true;
                            if (!is_eq_scalar(lhs_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".lhs",
                                    "Equality operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires scalar type (bool, i32, i64, or u8)",
                                    "bool | i32 | i64 | u8",
                                    std::string(type_to_string(*lhs_ty))));
                                ok = false;
                            }
                            if (!is_eq_scalar(rhs_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".rhs",
                                    "Equality operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires scalar type (bool, i32, i64, or u8)",
                                    "bool | i32 | i64 | u8",
                                    std::string(type_to_string(*rhs_ty))));
                                ok = false;
                            } else if (ok && *lhs_ty != *rhs_ty) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".rhs",
                                    "Equality operands must have identical types",
                                    std::string(type_to_string(*lhs_ty)),
                                    std::string(type_to_string(*rhs_ty))));
                                ok = false;
                            }
                            return ok ? std::optional<TelosType>(TelosType{TypeKind::Bool})
                                      : std::nullopt;
                        }
                        case BinaryOp::And:
                        case BinaryOp::Or: {
                            bool ok = true;
                            if (lhs_ty->kind != TypeKind::Bool) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".lhs",
                                    "Logical operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires 'bool' operands",
                                    "bool",
                                    std::string(type_to_string(*lhs_ty))));
                                ok = false;
                            }
                            if (rhs_ty->kind != TypeKind::Bool) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".rhs",
                                    "Logical operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires 'bool' operands",
                                    "bool",
                                    std::string(type_to_string(*rhs_ty))));
                                ok = false;
                            }
                            return ok ? std::optional<TelosType>(TelosType{TypeKind::Bool})
                                      : std::nullopt;
                        }
                    }
                    diags_.push_back(make_diag(
                        ErrorCode::UnknownOp,
                        "UnknownBinaryOp",
                        path + ".op",
                        "Invalid binary operator enum value",
                        "valid BinaryOp",
                        std::to_string(static_cast<uint32_t>(node.op))));
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    std::vector<std::optional<TelosType>> arg_types;
                    arg_types.reserve(node.args.size());
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        arg_types.push_back(check_expr(
                            node.args[i],
                            path + ".args[" + std::to_string(i) + "]",
                            depth + 1,
                            allowed_effects));
                    }

                    const auto sym_it = symbols_.find(node.callee_id);
                    if (sym_it == symbols_.end()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnknownOp,
                            "UnknownCallee",
                            path + ".callee_id",
                            "Call to undeclared symbol '" + node.callee_id + "'",
                            "declared function or extern symbol id",
                            node.callee_id,
                            dendron::synth::rank_candidates(node.callee_id, symbol_id_vocab_, 5)));
                        return std::nullopt;
                    }

                    const SymbolInfo& callee = sym_it->second;
                    if (node.args.size() != callee.params.size()) {
                        diags_.push_back(make_diag(
                            ErrorCode::ArityMismatch,
                            "ArgCountMismatch",
                            path + ".args",
                            "Call to '" + node.callee_id + "' expects " +
                                std::to_string(callee.params.size()) + " argument(s), got " +
                                std::to_string(node.args.size()),
                            std::to_string(callee.params.size()),
                            std::to_string(node.args.size())));
                    }

                    const size_t check_count = std::min(node.args.size(), callee.params.size());
                    for (size_t i = 0; i < check_count; ++i) {
                        if (arg_types[i].has_value() &&
                            is_valid_value_type(callee.params[i].type) &&
                            *arg_types[i] != callee.params[i].type) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch,
                                "TypeMismatch",
                                path + ".args[" + std::to_string(i) + "]",
                                "Argument " + std::to_string(i) + " ('" + callee.params[i].name +
                                    "') of call to '" + node.callee_id + "' has wrong type",
                                std::string(type_to_string(callee.params[i].type)),
                                std::string(type_to_string(*arg_types[i]))));
                        }
                    }

                    // Transitive effect containment: callee.effects must be a subset of allowed_effects
                    const uint32_t missing_effects = callee.effects & ~allowed_effects;
                    if (missing_effects != 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "EffectViolation",
                            path,
                            "Call to '" + node.callee_id + "' requires effect(s) [" +
                                format_effects(missing_effects) +
                                "] not permitted by caller effects [" +
                                format_effects(allowed_effects) + "]",
                            "subset of [" + format_effects(allowed_effects) + "]",
                            format_effects(missing_effects)));
                    }

                    if (!is_type_well_formed(callee.ret_type, /*allow_void=*/true)) {
                        return std::nullopt;
                    }
                    return callee.ret_type;
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    std::vector<std::optional<TelosType>> val_types;
                    val_types.reserve(node.field_values.size());
                    for (size_t i = 0; i < node.field_values.size(); ++i) {
                        val_types.push_back(check_expr(
                            node.field_values[i],
                            path + ".field_values[" + std::to_string(i) + "]",
                            depth + 1, allowed_effects));
                    }
                    const auto sit = structs_.find(node.type_name);
                    if (sit == structs_.end()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnknownOp, "UnknownType", path + ".type_name",
                            "StructInit references undeclared struct '" + node.type_name + "'",
                            "declared struct name", node.type_name,
                            dendron::synth::rank_candidates(node.type_name, struct_name_vocab_, 5)));
                        return std::nullopt;
                    }
                    const StructDecl& sd = *sit->second;
                    if (node.field_values.size() != sd.fields.size()) {
                        diags_.push_back(make_diag(
                            ErrorCode::ArityMismatch, "ArgCountMismatch", path + ".field_values",
                            "Struct '" + sd.name + "' expects " + std::to_string(sd.fields.size()) +
                                " field value(s), got " + std::to_string(node.field_values.size()),
                            std::to_string(sd.fields.size()),
                            std::to_string(node.field_values.size())));
                    }
                    const size_t n = std::min(node.field_values.size(), sd.fields.size());
                    for (size_t i = 0; i < n; ++i) {
                        if (val_types[i].has_value() && is_valid_value_type(sd.fields[i].type) &&
                            *val_types[i] != sd.fields[i].type) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch",
                                path + ".field_values[" + std::to_string(i) + "]",
                                "Field '" + sd.fields[i].name + "' initializer type mismatch",
                                type_to_string(sd.fields[i].type),
                                type_to_string(*val_types[i])));
                        }
                    }
                    return TelosType::make_struct(sd.name);
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (!node.base) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".base",
                            "FieldGet expression has null base", "non-null Expr", "null"));
                        return std::nullopt;
                    }
                    const auto base_ty =
                        check_expr(*node.base, path + ".base", depth + 1, allowed_effects);
                    if (!base_ty.has_value()) {
                        return std::nullopt;
                    }
                    const TelosType* unwrapped = &(*base_ty);
                    while ((unwrapped->kind == TypeKind::Own ||
                            unwrapped->kind == TypeKind::Ref ||
                            unwrapped->kind == TypeKind::MutRef) &&
                           unwrapped->elem) {
                        unwrapped = unwrapped->elem.get();
                    }
                    if (unwrapped->kind != TypeKind::Struct) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".base",
                            "FieldGet base must be a struct (or own/ref/mut_ref to struct)",
                            "struct | own<struct> | ref<struct> | mut_ref<struct>",
                            type_to_string(*base_ty)));
                        return std::nullopt;
                    }
                    const auto sit = structs_.find(unwrapped->name);
                    if (sit == structs_.end()) {
                        return std::nullopt;
                    }
                    std::vector<std::string_view> field_vocab;
                    field_vocab.reserve(sit->second->fields.size());
                    for (const auto& f : sit->second->fields) {
                        field_vocab.emplace_back(f.name);
                        if (f.name == node.field_name) {
                            return f.type;
                        }
                    }
                    diags_.push_back(make_diag(
                        ErrorCode::UnknownAttr, "UnknownField", path + ".field_name",
                        "Struct '" + unwrapped->name + "' has no field '" + node.field_name + "'",
                        "declared field of " + unwrapped->name,
                        node.field_name,
                        dendron::synth::rank_candidates(node.field_name, field_vocab, 5)));
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    std::optional<TelosType> payload_ty;
                    if (node.payload) {
                        payload_ty =
                            check_expr(*node.payload, path + ".payload", depth + 1, allowed_effects);
                    }
                    const auto eit = enums_.find(node.enum_name);
                    if (eit == enums_.end()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnknownOp, "UnknownType", path + ".enum_name",
                            "EnumInit references undeclared enum '" + node.enum_name + "'",
                            "declared enum name", node.enum_name,
                            dendron::synth::rank_candidates(node.enum_name, enum_name_vocab_, 5)));
                        return std::nullopt;
                    }
                    const VariantDecl* found_var = nullptr;
                    std::vector<std::string_view> var_vocab;
                    var_vocab.reserve(eit->second->variants.size());
                    for (const auto& v : eit->second->variants) {
                        var_vocab.emplace_back(v.name);
                        if (v.name == node.variant_name) {
                            found_var = &v;
                        }
                    }
                    if (found_var == nullptr) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnknownOp, "UnknownVariant", path + ".variant_name",
                            "Enum '" + node.enum_name + "' has no variant '" + node.variant_name + "'",
                            "declared variant of " + node.enum_name,
                            node.variant_name,
                            dendron::synth::rank_candidates(node.variant_name, var_vocab, 5)));
                        return std::nullopt;
                    }
                    if (found_var->payload.has_value()) {
                        if (!node.payload) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".payload",
                                "Variant '" + node.variant_name + "' requires a payload of type '" +
                                    type_to_string(*found_var->payload) + "'",
                                type_to_string(*found_var->payload), "missing"));
                        } else if (payload_ty.has_value() && *payload_ty != *found_var->payload) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".payload",
                                "Payload type mismatch for variant '" + node.variant_name + "'",
                                type_to_string(*found_var->payload),
                                type_to_string(*payload_ty)));
                        }
                    } else if (node.payload) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".payload",
                            "Unit variant '" + node.variant_name + "' must not have a payload",
                            "no payload",
                            payload_ty.has_value() ? type_to_string(*payload_ty) : "expression"));
                    }
                    return TelosType::make_enum(node.enum_name);
                } else if constexpr (std::is_same_v<T, Expr::OkExpr>) {
                    const bool ok_valid =
                        validate_type(node.ok_type, path + ".ok_type", /*allow_void=*/false,
                                      /*forbid_borrow=*/true, /*depth=*/1, "BorrowInAggregate");
                    const bool err_valid =
                        validate_type(node.err_type, path + ".err_type", /*allow_void=*/false,
                                      /*forbid_borrow=*/true, /*depth=*/1, "BorrowInAggregate");
                    if (!node.value) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".value",
                            "Ok expression has null value", "non-null Expr", "null"));
                    } else {
                        const auto vty =
                            check_expr(*node.value, path + ".value", depth + 1, allowed_effects);
                        if (vty.has_value() && ok_valid && *vty != node.ok_type) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "Ok value type does not match declared ok_type",
                                type_to_string(node.ok_type), type_to_string(*vty)));
                        }
                    }
                    if (!ok_valid || !err_valid) {
                        return std::nullopt;
                    }
                    return TelosType::make_result(node.ok_type, node.err_type);
                } else if constexpr (std::is_same_v<T, Expr::ErrExpr>) {
                    const bool ok_valid =
                        validate_type(node.ok_type, path + ".ok_type", /*allow_void=*/false,
                                      /*forbid_borrow=*/true, /*depth=*/1, "BorrowInAggregate");
                    const bool err_valid =
                        validate_type(node.err_type, path + ".err_type", /*allow_void=*/false,
                                      /*forbid_borrow=*/true, /*depth=*/1, "BorrowInAggregate");
                    if (!node.value) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".value",
                            "Err expression has null value", "non-null Expr", "null"));
                    } else {
                        const auto vty =
                            check_expr(*node.value, path + ".value", depth + 1, allowed_effects);
                        if (vty.has_value() && err_valid && *vty != node.err_type) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "Err value type does not match declared err_type",
                                type_to_string(node.err_type), type_to_string(*vty)));
                        }
                    }
                    if (!ok_valid || !err_valid) {
                        return std::nullopt;
                    }
                    return TelosType::make_result(node.ok_type, node.err_type);
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (!node.slice) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".slice",
                            "SliceLen expression has null slice", "non-null Expr", "null"));
                        return std::nullopt;
                    }
                    const auto sty =
                        check_expr(*node.slice, path + ".slice", depth + 1, allowed_effects);
                    if (!sty.has_value()) {
                        return std::nullopt;
                    }
                    if (sty->kind != TypeKind::Slice) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".slice",
                            "slice_len requires a 'slice<T>' operand",
                            "slice<T>", type_to_string(*sty)));
                        return std::nullopt;
                    }
                    return TelosType{TypeKind::I64};
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    std::optional<TelosType> sty;
                    std::optional<TelosType> ity;
                    if (!node.slice) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".slice",
                            "SliceIndex expression has null slice", "non-null Expr", "null"));
                    } else {
                        sty = check_expr(*node.slice, path + ".slice", depth + 1, allowed_effects);
                    }
                    if (!node.index) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".index",
                            "SliceIndex expression has null index", "non-null Expr", "null"));
                    } else {
                        ity = check_expr(*node.index, path + ".index", depth + 1, allowed_effects);
                    }
                    bool ok = true;
                    if (sty.has_value() && (sty->kind != TypeKind::Slice || !sty->elem)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".slice",
                            "slice_index requires a 'slice<T>' operand",
                            "slice<T>", type_to_string(*sty)));
                        ok = false;
                    }
                    if (ity.has_value() && !is_signed_int(ity->kind)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".index",
                            "slice_index index must have type 'i32' or 'i64'",
                            "i32 | i64", type_to_string(*ity)));
                        ok = false;
                    }
                    if (!ok || !sty.has_value() || !sty->elem || !ity.has_value()) {
                        return std::nullopt;
                    }
                    return *sty->elem;
                } else if constexpr (std::is_same_v<T, Expr::Borrow>) {
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable, "UnknownVariable", path + ".var_name",
                            "Borrow of undeclared variable '" + node.var_name + "'",
                            "declared variable", node.var_name,
                            rank_visible_var_candidates(node.var_name)));
                        return std::nullopt;
                    }
                    if (var_ty->kind == TypeKind::Ref || var_ty->kind == TypeKind::MutRef) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NestedBorrow", path + ".var_name",
                            "Cannot borrow variable '" + node.var_name + "' of borrow type '" +
                                type_to_string(*var_ty) + "' (nested borrows are forbidden)",
                            "owned or copy variable", type_to_string(*var_ty)));
                        return std::nullopt;
                    }
                    return TelosType::make_ref(*var_ty);
                } else if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable, "UnknownVariable", path + ".var_name",
                            "Mutable borrow of undeclared variable '" + node.var_name + "'",
                            "declared variable", node.var_name,
                            rank_visible_var_candidates(node.var_name)));
                        return std::nullopt;
                    }
                    if (var_ty->kind == TypeKind::Ref || var_ty->kind == TypeKind::MutRef) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NestedBorrow", path + ".var_name",
                            "Cannot mutably borrow variable '" + node.var_name +
                                "' of borrow type '" + type_to_string(*var_ty) +
                                "' (nested borrows are forbidden)",
                            "owned variable", type_to_string(*var_ty)));
                        return std::nullopt;
                    }
                    return TelosType::make_mut_ref(*var_ty);
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (!node.operand) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".operand",
                            "Deref expression has null operand", "non-null Expr", "null"));
                        return std::nullopt;
                    }
                    const auto op_ty =
                        check_expr(*node.operand, path + ".operand", depth + 1, allowed_effects);
                    if (!op_ty.has_value()) {
                        return std::nullopt;
                    }
                    if ((op_ty->kind != TypeKind::Ref && op_ty->kind != TypeKind::MutRef) || !op_ty->elem) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".operand",
                            "deref requires 'ref<T>' or 'mut_ref<T>' operand",
                            "ref<T> | mut_ref<T>", type_to_string(*op_ty)));
                        return std::nullopt;
                    }
                    return *op_ty->elem;
                }
            },
            expr.node);
    }

    const TelosModule& mod_;
    std::vector<RepairDiagnostic> diags_;
    std::unordered_map<std::string, const StructDecl*> structs_;
    std::vector<std::string> struct_name_order_;
    std::vector<std::string_view> struct_name_vocab_;
    std::unordered_map<std::string, const EnumDecl*> enums_;
    std::vector<std::string> enum_name_order_;
    std::vector<std::string_view> enum_name_vocab_;
    std::unordered_map<std::string, SymbolInfo> symbols_;
    std::vector<std::string> symbol_id_order_;
    std::vector<std::string_view> symbol_id_vocab_;
    std::unordered_map<std::string, size_t> fn_index_by_id_;
    std::vector<std::string> fn_id_order_;
    std::vector<std::string_view> fn_id_vocab_;
    std::unordered_map<std::string, std::string> c_symbols_;
    std::vector<std::unordered_map<std::string, TelosType>> scopes_;
};

}  // namespace

TypeCheckResult TelosTypeChecker::check(const TelosModule& mod) const {
    TypeCheckerImpl impl(mod);
    return impl.run();
}

}  // namespace telos
